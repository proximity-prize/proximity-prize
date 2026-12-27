import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r2:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fg73r4:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def fg73r5:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fg73r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 51) (.k 1)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 25))
private noncomputable def fg73r9:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r10:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r11:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fg73r12:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r13:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r14:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r15:FQ.R:=.le (.v 1) (.k 51)
private noncomputable def fg73r16:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def fg73r17:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 1)
private noncomputable def fg73r18:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r19:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 1)
private noncomputable def fg73r20:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 1))
private noncomputable def fg73r21:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 1)
private noncomputable def fg73r22:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r23:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 1)
private noncomputable def fg73r24:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r25:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 1)
private noncomputable def fg73r26:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 64))
private noncomputable def fg73r27:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r28:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fg73r29:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 2))
private noncomputable def fg73r30:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r31:FQ.R:=.le (.mul (64) (.add (.neg (.k 1)) (.k 1))) (.mul (2) (.add (.sub (.v 1) (.v 0)) (.v 2)))
private noncomputable def fg73r32:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fg73r33:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 1)
private noncomputable def fg73r34:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fg73r35:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 2)) (.v 0))) (.mul (64) (.k 0))
private noncomputable def fg73r36:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r37:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def fg73r38:FQ.R:=.le (.mul (2) (.add (.sub (.v 0) (.v 2)) (.v 1))) (.mul (64) (.k 0))
private noncomputable def fg73r39:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r40:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def fg73r41:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fg73r42:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 3)) (.v 2))) (.mul (64) (.k 0))
private noncomputable def fg73r43:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def fg73r44:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r45:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 1)
private noncomputable def fg73r46:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 2)
private noncomputable def fg73r47:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r48:FQ.R:=.le (.mul (2) (.add (.sub (.v 2) (.v 3)) (.v 1))) (.mul (64) (.k 2))
private noncomputable def fg73r49:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def fg73r50:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r51:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r52:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r53:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r54:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def fg73r55:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def fg73r56:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r57:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r58:FQ.R:=.le (.v 2) (.add (.v 3) (.v 1))
private noncomputable def fg73r59:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def fg73r60:FQ.R:=.le (.mul (64) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def fg73r61:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r62:FQ.R:=.le (.v 2) (.add (.v 3) (.v 0))
private noncomputable def fg73r63:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r64:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def fg73r65:FQ.R:=.le (.v 4) (.k 4)
private noncomputable def fg73r66:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fg73r67:FQ.R:=.le (.add (.v 1) (.k 1)) (.v 2)
private noncomputable def fg73r68:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 0)) (.v 3)) (.v 1))
private noncomputable def fg73r69:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r70:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 2))
private noncomputable def fg73r71:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 1)) (.v 2))) (.mul (64) (.k 1))
private noncomputable def fg73r72:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r73:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r74:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 0))
private noncomputable def fg73r75:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (64) (.k 2))
private noncomputable def fg73r76:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 0)
private noncomputable def fg73r77:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def fg73r78:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r79:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r80:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 1))
private noncomputable def fg73r81:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 0)) (.v 1))) (.mul (64) (.k 2))
private noncomputable def fg73r82:FQ.R:=.eq (.v 2) (.mul (2) (.k 64))
private noncomputable def fg73r83:FQ.R:=.eq (.v 2) (.mul (3) (.k 64))
private noncomputable def fg73r84:FQ.R:=.le (.mul (4) (.k 64)) (.v 2)
private noncomputable def fg73r85:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r86:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r87:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fg73r88:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r89:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r90:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r91:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def fg73r92:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fg73r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 32))
private noncomputable def fg73r94:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def fg73r95:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def fg73r96:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 4))
private noncomputable def fg73r97:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 64))
private noncomputable def fg73r98:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 8))
private noncomputable def fg73r99:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r100:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r101:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r102:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r103:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r104:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r105:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fg73r106:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r107:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def fg73r108:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r109:FQ.R:=.eq (.v 5) (.mul (3) (.k 64))
private noncomputable def fg73r110:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 63))
private noncomputable def fg73r111:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def fg73r112:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def fg73r113:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r114:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def fg73r115:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r116:FQ.R:=.le (.k 64) (.v 2)
private noncomputable def fg73r117:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fg73r118:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 5)
private noncomputable def fg73r119:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r120:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 3))) (.mul (64) (.k 2))
private noncomputable def fg73r121:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def fg73r122:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r123:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def fg73r124:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def fg73r125:FQ.R:=.le (.v 3) (.k 45)
private noncomputable def fg73r126:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 1)
private noncomputable def fg73r127:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r129:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def fg73r130:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def fg73r131:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def fg73r132:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def fg73r133:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def fg73r134:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def fg73r135:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r136:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def fg73r137:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def fg73r138:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 64))
private noncomputable def fg73r139:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r140:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r142:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r143:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r144:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r145:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def fg73r146:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r147:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def fg73r148:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r149:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 2))
private noncomputable def fg73r150:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fg73r151:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def fg73r152:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r153:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def fg73r154:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 5)
private noncomputable def fg73r155:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r156:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def fg73r157:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 0)) (.mul (2) (.v 1)))
private noncomputable def fg73r158:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fg73r159:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r160:FQ.R:=.le (.v 6) (.k 43)
private noncomputable def fg73r161:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 2)))
private noncomputable def fg73r162:FQ.R:=.le (.sub (.v 3) (.v 4)) (.v 3)
private noncomputable def fg73r163:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fg73r164:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r165:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r166:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r167:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r168:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def fg73r169:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def fg73r170:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fg73r171:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def fg73r172:FQ.R:=.le (.v 6) (.k 52)
private noncomputable def fg73r173:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r174:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r175:FQ.R:=.eq (.v 4) (.mul (3) (.k 64))
private noncomputable def fg73r176:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 6)
private noncomputable def fg73r177:FQ.R:=.le (.v 3) (.k 129)
private noncomputable def fg73r178:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def fg73r179:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r180:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def fg73r181:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 64))
private noncomputable def fg73r182:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def fg73r183:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def fg73r184:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def fg73r185:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fg73r186:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 0))
private noncomputable def fg73r187:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def fg73r188:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r189:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r190:FQ.R:=.le (.v 6) (.k 44)
private noncomputable def fg73r191:FQ.R:=.le (.v 1) (.k 43)
private noncomputable def fg73r192:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r193:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 0)) (.v 4)) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 1)))
private noncomputable def fg73r194:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 5)
private noncomputable def fg73r195:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def fg73r196:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def fg73r197:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r198:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r199:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 5)) (.v 2))) (.mul (35) (.v 2))) (.k 25)) (.mul (21) (.v 1))) (.v 6)
private noncomputable def fg73r200:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fg73r201:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 5)
private noncomputable def fg73r202:FQ.R:=.le (.v 6) (.k 377)
private noncomputable def fg73r203:FQ.R:=.le (.v 4) (.k 88)
private noncomputable def fg73r204:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def fg73r205:FQ.R:=.eq (.v 1) (.mul (3) (.k 64))
private noncomputable def fg73r206:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r207:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def fg73r208:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 0)
private noncomputable def fg73r209:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r210:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r211:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def fg73r212:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r213:FQ.R:=.le (.v 3) (.k 127)
private noncomputable def fg73r214:FQ.R:=.le (.mul (64) (.add (.k 7) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 6)) (.v 4)))
private noncomputable def fg73r215:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def fg73r217:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r218:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 5)
private noncomputable def fg73r219:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r220:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fg73r221:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def fg73r222:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def fg73r223:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def fg73r224:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def fg73r225:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def fg73r226:FQ.R:=.eq (.v 3) (.sub (.v 6) (.v 4))
private noncomputable def fg73r227:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r228:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 5)
private noncomputable def fg73r229:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 6))
private noncomputable def fg73r230:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r231:FQ.R:=.eq (.v 7) (.mul (3) (.k 64))
private noncomputable def fg73r232:FQ.R:=.le (.mul (4) (.k 64)) (.v 7)
private noncomputable def fg73r233:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def fg73r234:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r235:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def fg73r236:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def fg73r237:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def fg73r238:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def fg73r239:FQ.R:=.eq (.v 7) (.mul (2) (.k 64))
private noncomputable def fg73r240:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r241:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r242:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 7)) (.v 6)) (.v 0)) (.v 3))
private noncomputable def fg73r243:FQ.R:=.le (.v 5) (.k 42)
private noncomputable def fg73r244:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 7)) (.v 6)))
private noncomputable def fg73r245:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 0))
private noncomputable def fg73r246:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 3))
private noncomputable def fg73r247:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r248:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def fg73r249:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 6)
private noncomputable def fg73r250:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def fg73r251:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 3)) (.k 1)) (.v 0)) (.v 4)) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 1)))
private noncomputable def fg73r252:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 7)
private noncomputable def fg73r253:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r254:FQ.R:=.le (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3))) (.mul (64) (.k 2))
private noncomputable def fg73r255:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 3)))
private noncomputable def fg73r256:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def fg73r257:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def fg73r258:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 5))
private noncomputable def fg73r259:FQ.R:=.eq (.v 6) (.mul (3) (.k 64))
private noncomputable def fg73r260:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 7)
private noncomputable def fg73r261:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 1))
private noncomputable def fg73r262:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fg73r263:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r264:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r265:FQ.R:=.le (.v 7) (.k 50)
private noncomputable def fg73r266:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fg73r267:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def fg73r268:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 4)
private noncomputable def fg73r269:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r270:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fg73r271:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 1)) (.v 5)))
private noncomputable def fg73r272:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def fg73r273:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r274:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def fg73r275:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 1)))
private noncomputable def fg73r276:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (35) (.v 0))) (.k 25)) (.mul (21) (.v 5))) (.v 7)
private noncomputable def fg73r277:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fg73r278:FQ.R:=.le (.v 7) (.k 377)
private noncomputable def fg73r279:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def fg73r280:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 3))) (.mul (35) (.v 3))) (.k 25)) (.mul (21) (.v 2))) (.v 7)
private noncomputable def fg73r281:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fg73r282:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 6)
private noncomputable def fg73r283:FQ.R:=.le (.v 5) (.k 88)
private noncomputable def fg73r284:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fg73r285:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r286:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def fg73r287:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def fg73r288:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def fg73r289:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def fg73r290:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def fg73r291:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def fg73r292:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (5) (.k 64))
private noncomputable def fg73r293:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fg73r294:FQ.R:=.le (.v 7) (.k 45)
private noncomputable def fg73r295:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r296:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r297:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def fg73r298:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def fg73r299:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r300:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r301:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def fg73r302:FQ.R:=.le (.v 5) (.k 85)
private noncomputable def fg73r303:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r304:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def fg73r305:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def fg73r306:FQ.R:=.le (.v 4) (.k 43)
private noncomputable def fg73r307:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r308:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fg73r309:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 6)) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 1)))
private noncomputable def fg73r310:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 4)
private noncomputable def fg73r311:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul (2) (.k 1))
private noncomputable def fg73r312:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 5)) (.v 7)))
private noncomputable def fg73r313:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fg73r314:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def fg73r315:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def fg73r316:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def fg73r317:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r318:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fg73r319:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.v 0)) (.v 6))
private noncomputable def fg73r320:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fg73r321:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5)))
private noncomputable def fg73r322:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 6))
private noncomputable def fg73r323:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 5)) (.k 1)) (.v 0)) (.v 2)) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 1)))
private noncomputable def fg73r324:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 8)
private noncomputable def fg73r325:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 3))
private noncomputable def fg73r326:FQ.R:=.le (.mul (2) (.add (.sub (.v 8) (.v 6)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r327:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fg73r328:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def fg73r329:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def fg73r330:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 2))
private noncomputable def fg73r331:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 25))
private noncomputable def fg73r332:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fg73r333:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 5))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4))))) (.mul (2) (.v 8))
private noncomputable def fg73r334:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 7)
private noncomputable def fg73r335:FQ.R:=.le (.v 8) (.k 189)
private noncomputable def fg73r336:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6)))
private noncomputable def fg73r337:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 2))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6))))) (.mul (2) (.v 8))
private noncomputable def fg73r338:FQ.R:=.le (.v 8) (.k 156)
private noncomputable def fg73r339:FQ.R:=.le (.v 4) (.k 45)
private noncomputable def fg73r340:FQ.R:=.le (.v 2) (.k 87)
private noncomputable def fg73r341:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def fg73r342:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 6)) (.v 3)))
private noncomputable def fg73r343:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 2))) (.mul (35) (.v 2))) (.k 25)) (.mul (21) (.v 1))) (.v 8)
private noncomputable def fg73r344:FQ.R:=.le (.v 8) (.k 377)
private noncomputable def fg73r345:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fg73r346:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def fg73r347:FQ.R:=.le (.v 4) (.k 127)
private noncomputable def fg73r348:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (64) (.k 7))
private noncomputable def fg73r349:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fg73r350:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def fg73r351:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def fg73r352:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def fg73r353:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r354:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def fg73r355:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def fg73r356:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def fg73r357:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def fg73r358:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r359:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def fg73r360:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r361:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fg73r362:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 64))
private noncomputable def fg73r363:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r364:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r365:FQ.R:=.le (.v 8) (.k 44)
private noncomputable def fg73r366:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def fg73r367:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 8)) (.v 6)) (.v 9))
private noncomputable def fg73r368:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 9)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r369:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 25))
private noncomputable def fg73r370:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fg73r371:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 8)
private noncomputable def fg73r372:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 5)) (.v 9))
private noncomputable def fg73r373:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fg73r374:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 9)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def fg73r375:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 9) (.v 8))
private noncomputable def fg73r376:FQ.R:=.le (.v 9) (.k 52)
private noncomputable def fg73r377:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 9)) (.v 5)) (.k 1)) (.v 0)) (.v 6)) (.sub (.add (.mul (3) (.v 0)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def fg73r378:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r379:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def fg73r380:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2)))
private noncomputable def fg73r381:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 6)) (.mul (2) (.v 8)))
private noncomputable def fg73r382:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 5)
private noncomputable def fg73r383:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 2))) (.v 0)) (.v 7))) (.mul (15) (.v 7))) (.mul (42) (.v 8))) (.k 21)) (.mul (15) (.v 0))) (.mul (20) (.sub (.add (.mul (3) (.v 7)) (.v 6)) (.mul (2) (.v 8))))) (.mul (2) (.v 9))
private noncomputable def fg73r384:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 7))
private noncomputable def fg73r385:FQ.R:=.le (.v 9) (.k 156)
private noncomputable def fg73r386:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def fg73r387:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (22415780) (.sub (.v 0) (.v 1))) (.mul (6206914) (.v 1))) (.mul (-25238053) (.v 2))) (.mul (7206393) (.v 3))) (.mul (5413234) (.sub (.v 4) (.v 5)))) (.mul (-12619027) (.v 6))) (.mul (-7198870) (.sub (.v 7) (.v 5)))) (.mul (892993) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1778479) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r388:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r389:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r390:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r391:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r392:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fg73r393:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r394:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r395:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r396:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r397:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r398:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r399:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r400:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r401:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fg73r402:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def fg73r403:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r404:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r405:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def fg73r406:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r407:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r408:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r409:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r410:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def fg73r411:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def fg73r412:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r413:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def fg73r414:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r415:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r416:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r417:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r418:FQ.R:=.le (.k 64) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r419:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r420:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r421:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (146106668) (.sub (.v 0) (.v 1))) (.mul (48041644) (.v 1))) (.mul (-94501058) (.v 2))) (.mul (28304688) (.v 3))) (.mul (18946441) (.sub (.v 4) (.v 5)))) (.mul (-21592948) (.v 6))) (.mul (-26906982) (.sub (.v 7) (.v 5)))) (.mul (-1622633) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (6563435) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r422:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r423:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r424:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r425:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (73684039) (.v 1))) (.mul (-115214938) (.v 2))) (.mul (51971588) (.v 3))) (.mul (34700569) (.sub (.v 4) (.v 5)))) (.mul (-11021748) (.v 6))) (.mul (-49342681) (.sub (.v 7) (.v 5)))) (.mul (-3122418) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (12013805) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r426:FQ.R:=.le (.v 8) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r427:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fg73r428:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (150000350) (.v 1))) (.mul (-149999900) (.v 2))) (.mul (74650387) (.v 3))) (.mul (57439716) (.sub (.v 4) (.v 5)))) (.mul (-132089502) (.v 6))) (.mul (-75349813) (.sub (.v 7) (.v 5)))) (.mul (8955224) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (17770572) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r429:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r430:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r431:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def fg73r432:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r433:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (22415780) (.sub (.v 0) (.v 1))) (.mul (6206914) (.v 1))) (.mul (-25238053) (.v 2))) (.mul (7206393) (.v 3))) (.mul (5413234) (.sub (.v 4) (.v 5)))) (.mul (-12619027) (.v 6))) (.mul (-7198870) (.sub (.v 7) (.v 5)))) (.mul (892993) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1778479) (.v 11))) (.mul (10823149) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (206) (.v 12))) (.k 0)
private noncomputable def fg73r434:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fg73r435:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r436:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fg73r437:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 0))
private noncomputable def fg73r438:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fg73r439:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 1)))
private noncomputable def fg73r440:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fg73r441:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r442:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fg73r443:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r444:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fg73r445:FQ.R:=.le (.mul (64) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r446:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r447:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fg73r448:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1))
private noncomputable def fg73r449:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r450:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fg73r451:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 2))
private noncomputable def fg73r452:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r453:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def fg73r454:FQ.R:=.le (.sub (.v 12) (.k 64)) (.v 11)
private noncomputable def fg73r455:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fg73r456:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fg73r457:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 8)) (.v 4))
private noncomputable def fg73r458:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def fg73r459:FQ.R:=.le (.v 4) (.k 51)
private noncomputable def fg73r460:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def fg73r461:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r462:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r463:FQ.R:=.eq (.v 12) (.mul (2) (.k 64))
private noncomputable def fg73r464:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fg73r465:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r466:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r467:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r468:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r469:FQ.R:=.eq (.v 12) (.mul (3) (.k 64))
private noncomputable def fg73r470:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 11))
private noncomputable def fg73r471:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r472:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fg73r473:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def fg73r474:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r475:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fg73r476:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r477:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r478:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fg73r479:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fg73r480:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r481:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r482:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def fg73r483:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r484:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fg73r485:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fg73r486:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r487:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def fg73r488:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def fg73r489:FQ.R:=.le (.v 7) (.k 257)
private noncomputable def fg73r490:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def fg73r491:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fg73r492:FQ.R:=.le (.v 7) (.k 76)
private noncomputable def fg73r493:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 7)
private noncomputable def fg73r494:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r495:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (146106668) (.sub (.v 0) (.v 1))) (.mul (48041644) (.v 1))) (.mul (-94501058) (.v 2))) (.mul (28304688) (.v 3))) (.mul (18946441) (.sub (.v 4) (.v 5)))) (.mul (-21592948) (.v 6))) (.mul (-26906982) (.sub (.v 7) (.v 5)))) (.mul (-1622633) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (6563435) (.v 11))) (.mul (15565055) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r496:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r497:FQ.R:=.le (.v 3) (.k 5)
private noncomputable def fg73r498:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 3)
private noncomputable def fg73r499:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def fg73r500:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fg73r501:FQ.R:=.le (.mul (64) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r502:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (73684039) (.v 1))) (.mul (-115214938) (.v 2))) (.mul (51971588) (.v 3))) (.mul (34700569) (.sub (.v 4) (.v 5)))) (.mul (-11021748) (.v 6))) (.mul (-49342681) (.sub (.v 7) (.v 5)))) (.mul (-3122418) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (12013805) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r503:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def fg73r504:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def fg73r505:FQ.R:=.le (.add (.k 51) (.k 1)) (.v 4)
private noncomputable def fg73r506:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def fg73r507:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def fg73r508:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fg73r509:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 7)
private noncomputable def fg73r510:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 3))
private noncomputable def fg73r511:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r512:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (150000350) (.v 1))) (.mul (-149999900) (.v 2))) (.mul (74650387) (.v 3))) (.mul (57439716) (.sub (.v 4) (.v 5)))) (.mul (-132089502) (.v 6))) (.mul (-75349813) (.sub (.v 7) (.v 5)))) (.mul (8955224) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (17770572) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (559751) (.v 12))) (.k 0)
private noncomputable def fg73r513:FQ.R:=.le (.mul (64) (.add (.neg (.k 1)) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r514:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def fg73r515:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def fg73r516:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 1))
private noncomputable def fg73r517:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def fg73r518:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 7)
private noncomputable def fg73r519:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fg73r520:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fg73r521:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def fg73r522:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fg73r523:FQ.R:=.le (.v 7) (.k 87)
private noncomputable def fg73r524:FQ.R:=.le (.v 8) (.k 4)
private noncomputable def fg73r525:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fg73r526:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 8)
private noncomputable def fg73r527:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 7))
private noncomputable def fg73r528:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r529:FQ.R:=.le (.mul (64) (.add (.k 7) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r530:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fg73r531:FQ.R:=.le (.v 7) (.k 258)
private noncomputable def fg73r532:FQ.R:=.le (.add (.k 258) (.k 1)) (.v 7)
private noncomputable def fg73r533:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 3)
private noncomputable def fg73r534:FQ.R:=.le (.v 7) (.k 259)
private noncomputable def fg73r535:FQ.R:=.le (.add (.k 259) (.k 1)) (.v 7)
private noncomputable def fg73r536:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (51536180) (.sub (.v 0) (.v 1))) (.mul (94734527) (.v 1))) (.mul (-143797368) (.v 2))) (.mul (39756202) (.v 3))) (.mul (32143083) (.sub (.v 4) (.v 5)))) (.mul (-71898684) (.v 6))) (.mul (-11779729) (.sub (.v 7) (.v 5)))) (.mul (11495864) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (5974807) (.v 10))) (.mul (2149175) (.v 11))) (.mul (1903317) (.v 12))) (.mul (995798) (.v 13))) (.k 0)
private noncomputable def fg73r537:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r538:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r539:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r540:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fg73r541:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fg73r542:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fg73r543:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fg73r544:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r545:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fg73r546:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r547:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r548:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fg73r549:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r550:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r551:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r552:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fg73r553:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r554:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r555:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fg73r556:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r557:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (51348654) (.sub (.v 0) (.v 1))) (.mul (94734527) (.v 1))) (.mul (-143797368) (.v 2))) (.mul (40017746) (.v 3))) (.mul (31881538) (.sub (.v 4) (.v 5)))) (.mul (-71898684) (.v 6))) (.mul (-11330658) (.sub (.v 7) (.v 5)))) (.mul (11162989) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (5846412) (.v 10))) (.mul (2038613) (.v 11))) (.mul (2034089) (.v 12))) (.mul (974399) (.v 13))) (.k 0)
private noncomputable def fg73r558:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8002633) (.sub (.v 0) (.v 1))) (.mul (16322330) (.v 1))) (.mul (-25704523) (.v 2))) (.mul (6426356) (.v 3))) (.mul (6426506) (.sub (.v 4) (.v 5)))) (.mul (-12852262) (.v 6))) (.mul (-1576027) (.sub (.v 7) (.v 5)))) (.mul (1375455) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3240322) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (1555351) (.v 12))) (.mul (569652) (.v 13))) (.mul (259222) (.v 14))) (.k 0)
private noncomputable def fg73r559:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r560:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fg73r561:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def fg73r562:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def fg73r563:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fg73r564:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fg73r565:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r566:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fg73r567:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r568:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def fg73r569:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def fg73r570:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r571:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r572:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fg73r573:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r574:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7844588) (.sub (.v 0) (.v 1))) (.mul (16200099) (.v 1))) (.mul (-25212982) (.v 2))) (.mul (6303470) (.v 3))) (.mul (6303620) (.sub (.v 4) (.v 5)))) (.mul (-12606491) (.v 6))) (.mul (-1540868) (.sub (.v 7) (.v 5)))) (.mul (1178919) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3195229) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (1533706) (.v 12))) (.mul (553360) (.v 13))) (.mul (255614) (.v 14))) (.k 0)
private noncomputable def fg73r575:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (94397333) (.v 1))) (.mul (-142556882) (.v 2))) (.mul (35639446) (.v 3))) (.mul (35639596) (.sub (.v 4) (.v 5)))) (.mul (-50427410) (.v 6))) (.mul (-8932888) (.sub (.v 7) (.v 5)))) (.mul (14147025) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (17324501) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (8315757) (.v 12))) (.mul (3365987) (.v 13))) (.mul (1385956) (.v 14))) (.k 0)
private noncomputable def fg73r576:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (43193467) (.sub (.v 0) (.v 1))) (.mul (94397333) (.v 1))) (.mul (-142556882) (.v 2))) (.mul (35639446) (.v 3))) (.mul (35639596) (.sub (.v 4) (.v 5)))) (.mul (-71278441) (.v 6))) (.mul (-7553772) (.sub (.v 7) (.v 5)))) (.mul (14147025) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (20905573) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (10034671) (.v 12))) (.mul (2220044) (.v 13))) (.mul (1672442) (.v 14))) (.k 0)
private noncomputable def fg73r577:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fg73r578:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fg73r579:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fg73r580:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fg73r581:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r582:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r583:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def fg73r584:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (51536180) (.sub (.v 0) (.v 1))) (.mul (94734527) (.v 1))) (.mul (-143797368) (.v 2))) (.mul (39756202) (.v 3))) (.mul (32143083) (.sub (.v 4) (.v 5)))) (.mul (-71898684) (.v 6))) (.mul (-11779729) (.sub (.v 7) (.v 5)))) (.mul (11495864) (.v 8))) (.mul (70042072) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-29243568) (.v 10))) (.mul (5974807) (.v 11))) (.mul (2149175) (.v 12))) (.mul (1903317) (.v 13))) (.mul (995798) (.v 14))) (.k 0)
private noncomputable def fg73r585:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fg73r586:FQ.R:=.le (.sub (.v 10) (.k 64)) (.v 8)
private noncomputable def fg73r587:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r588:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r589:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r590:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fg73r591:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def fg73r592:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r593:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r594:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r595:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fg73r596:FQ.R:=.le (.mul (4) (.k 64)) (.v 12)
private noncomputable def fg73r597:FQ.R:=.le (.mul (3) (.k 64)) (.v 13)
private noncomputable def fg73r598:FQ.R:=.le (.mul (15) (.k 64)) (.v 14)
private noncomputable def fg73r599:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def fg73r600:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fg73r601:FQ.R:=.le (.v 7) (.k 83)
private noncomputable def fg73r602:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 7)
private noncomputable def fg73r603:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 4)
private noncomputable def fg73r604:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r605:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r606:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r607:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (51348654) (.sub (.v 0) (.v 1))) (.mul (94734527) (.v 1))) (.mul (-143797368) (.v 2))) (.mul (40017746) (.v 3))) (.mul (31881538) (.sub (.v 4) (.v 5)))) (.mul (-71898684) (.v 6))) (.mul (-11330658) (.sub (.v 7) (.v 5)))) (.mul (11162989) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-28872650) (.v 10))) (.mul (5846412) (.v 11))) (.mul (2038613) (.v 12))) (.mul (2034089) (.v 13))) (.mul (974399) (.v 14))) (.k 0)
private noncomputable def fg73r608:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8002633) (.sub (.v 0) (.v 1))) (.mul (16322330) (.v 1))) (.mul (-25704523) (.v 2))) (.mul (6426356) (.v 3))) (.mul (6426506) (.sub (.v 4) (.v 5)))) (.mul (-12852262) (.v 6))) (.mul (-1576027) (.sub (.v 7) (.v 5)))) (.mul (1375455) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3240322) (.v 11))) (.mul (28455583) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-6166884) (.v 12))) (.mul (1555351) (.v 13))) (.mul (569652) (.v 14))) (.mul (259222) (.v 15))) (.k 0)
private noncomputable def fg73r609:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def fg73r610:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fg73r611:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r612:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r613:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r614:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fg73r615:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def fg73r616:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fg73r617:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r618:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def fg73r619:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fg73r620:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def fg73r621:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r622:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r623:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fg73r624:FQ.R:=.le (.mul (4) (.k 32)) (.v 14)
private noncomputable def fg73r625:FQ.R:=.le (.mul (15) (.k 32)) (.v 15)
private noncomputable def fg73r626:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def fg73r627:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def fg73r628:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def fg73r629:FQ.R:=.le (.mul (3) (.k 32)) (.v 15)
private noncomputable def fg73r630:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def fg73r631:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fg73r632:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fg73r633:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def fg73r634:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r635:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fg73r636:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fg73r637:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fg73r638:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fg73r639:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def fg73r640:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def fg73r641:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r642:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r643:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r644:FQ.R:=.eq (.v 12) (.mul (2) (.k 32))
private noncomputable def fg73r645:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def fg73r646:FQ.R:=.eq (.v 12) (.mul (3) (.k 32))
private noncomputable def fg73r647:FQ.R:=.le (.mul (4) (.k 32)) (.v 12)
private noncomputable def fg73r648:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def fg73r649:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7844588) (.sub (.v 0) (.v 1))) (.mul (16200099) (.v 1))) (.mul (-25212982) (.v 2))) (.mul (6303470) (.v 3))) (.mul (6303620) (.sub (.v 4) (.v 5)))) (.mul (-12606491) (.v 6))) (.mul (-1540868) (.sub (.v 7) (.v 5)))) (.mul (1178919) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3195229) (.v 11))) (.mul (27570969) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-6047606) (.v 12))) (.mul (1533706) (.v 13))) (.mul (553360) (.v 14))) (.mul (255614) (.v 15))) (.k 0)
private noncomputable def fg73r650:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (94397333) (.v 1))) (.mul (-142556882) (.v 2))) (.mul (35639446) (.v 3))) (.mul (35639596) (.sub (.v 4) (.v 5)))) (.mul (-50427410) (.v 6))) (.mul (-8932888) (.sub (.v 7) (.v 5)))) (.mul (14147025) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (17324501) (.v 11))) (.mul (150000050) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-34253239) (.v 12))) (.mul (8315757) (.v 13))) (.mul (3365987) (.v 14))) (.mul (1385956) (.v 15))) (.k 0)
private noncomputable def fg73r651:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (43193467) (.sub (.v 0) (.v 1))) (.mul (94397333) (.v 1))) (.mul (-142556882) (.v 2))) (.mul (35639446) (.v 3))) (.mul (35639596) (.sub (.v 4) (.v 5)))) (.mul (-71278441) (.v 6))) (.mul (-7553772) (.sub (.v 7) (.v 5)))) (.mul (14147025) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (20905573) (.v 11))) (.mul (127658064) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-33966754) (.v 12))) (.mul (10034671) (.v 13))) (.mul (2220044) (.v 14))) (.mul (1672442) (.v 15))) (.k 0)
private noncomputable def fg73r652:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def fg73r653:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r654:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fg73r655:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r656:FQ.R:=.le (.mul (4) (.k 64)) (.v 14)
private noncomputable def fg73r657:FQ.R:=.le (.mul (15) (.k 64)) (.v 15)
private noncomputable def fg73r658:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def fg73r659:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def fg73r660:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def fg73r661:FQ.R:=.le (.mul (3) (.k 64)) (.v 15)
private noncomputable def fg73r662:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fg73r663:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r664:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fg73r665:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fg73r666:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fg73r667:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def fg73r668:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul (2) (.k 0))
private noncomputable def fg73r669:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r670:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r671:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fg73r672:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fg73r673:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fg73r674:FQ.R:=.le (.v 15) (.mul (2) (.k 64))
private noncomputable def fg73r675:FQ.R:=.le (.mul (2) (.k 64)) (.v 12)
private noncomputable def fg73r676:FQ.R:=.le (.mul (0) (.k 64)) (.v 14)
private noncomputable def fg73r677:FQ.R:=.le (.v 15) (.mul (3) (.k 64))
private noncomputable def fg73r678:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fg73r679:FQ.R:=.le (.mul (7) (.k 64)) (.v 14)
private noncomputable def fg73r680:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 12)
private noncomputable def fg73r681:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 64))) (.v 13)
private noncomputable def fg73r682:FQ.R:=.le (.mul (2) (.k 64)) (.v 10)
private noncomputable def fg73r683:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def fg73r684:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.k 64))
private noncomputable def fg73r685:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def fg73r686:FQ.R:=.le (.mul (4) (.v 10)) (.v 15)
private noncomputable def fg73r687:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r688:FQ.R:=.eq (.v 10) (.mul (3) (.k 64))
private noncomputable def fg73r689:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r690:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def fg73r691:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def fg73r692:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def fg73r693:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fg73r694:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r695:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fg73r696:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fg73r697:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fg73r698:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fg73r699:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fg73r700:FQ.R:=.eq (.v 10) (.mul (2) (.k 64))
private noncomputable def fg73r701:FQ.R:=.le (.mul (4) (.k 64)) (.v 10)
private noncomputable def fg73r702:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fg73r703:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fg73r704:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r705:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r706:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def fg73r707:FQ.R:=.le (.mul (2) (.k 32)) (.v 14)
private noncomputable def fg73r708:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def fg73r709:FQ.R:=.le (.mul (7) (.k 32)) (.v 15)
private noncomputable def fg73r710:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 14)
private noncomputable def fg73r711:FQ.R:=.le (.mul (2) (.k 32)) (.v 12)
private noncomputable def fg73r712:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def fg73r713:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 12)) (.k 32))
private noncomputable def fg73r714:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def fg73r715:FQ.R:=.le (.mul (4) (.v 12)) (.v 16)
private noncomputable def fg73r716:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r717:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fg73r718:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def fg73r719:FQ.R:=.le (.mul (2) (.k 64)) (.v 14)
private noncomputable def fg73r720:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def fg73r721:FQ.R:=.le (.mul (7) (.k 64)) (.v 15)
private noncomputable def fg73r722:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 14)
private noncomputable def fg73r723:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def fg73r724:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 12)) (.k 64))
private noncomputable def fg73r725:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r726:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fg73r727:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 13)
private noncomputable def fg73r728:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 16))) (.v 14)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩,⟨[fg73r4,fg73r5],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r6,fg73r7,fg73r8],[1,1,1]⟩,⟨[fg73r9,fg73r1,fg73r10],[1,1,1]⟩,⟨[fg73r11,fg73r12,fg73r13],[1,1,1]⟩,⟨[fg73r14,fg73r15,fg73r16],[1,1,1]⟩,⟨[fg73r6,fg73r17,fg73r18],[1,1,1]⟩,⟨[fg73r6,fg73r19,fg73r20],[1,1,1]⟩,⟨[fg73r6,fg73r21,fg73r22],[1,1,1]⟩,⟨[fg73r6,fg73r23,fg73r24],[1,1,1]⟩,⟨[fg73r6,fg73r25,fg73r26],[1,1,1]⟩,⟨[fg73r6,fg73r27,fg73r18],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r28,fg73r29,fg73r30,fg73r31],[2,2,6,1]⟩,⟨[fg73r32,fg73r33,fg73r34,fg73r35],[2,2,2,1]⟩,⟨[fg73r36,fg73r19,fg73r37,fg73r38],[2,2,2,1]⟩,⟨[fg73r6,fg73r39,fg73r40,fg73r41],[3,1,1,2]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r6,fg73r29,fg73r42,fg73r43,fg73r44],[2,1,1,3,2]⟩,⟨[fg73r6,fg73r45,fg73r46,fg73r47,fg73r48],[2,2,2,2,1]⟩,⟨[fg73r6,fg73r49,fg73r50,fg73r51,fg73r52],[3,2,1,1,2]⟩]
private theorem fg73k3:WidePrice73.allOkay73 4 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r6,fg73r53,fg73r54,fg73r55,fg73r56],[1,2,2,1,1]⟩,⟨[fg73r14,fg73r57,fg73r58,fg73r59,fg73r60],[2,2,2,2,1]⟩,⟨[fg73r61,fg73r62,fg73r59,fg73r63,fg73r60],[2,2,2,-2,1]⟩,⟨[fg73r61,fg73r62,fg73r64,fg73r63,fg73r60],[2,2,2,-2,1]⟩,⟨[fg73r61,fg73r62,fg73r63,fg73r59,fg73r60],[2,2,-2,2,1]⟩,⟨[fg73r61,fg73r62,fg73r63,fg73r64,fg73r60],[2,2,-2,2,1]⟩,⟨[fg73r61,fg73r62,fg73r63,fg73r65,fg73r60],[2,2,-2,2,1]⟩,⟨[fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r71],[2,5,-1,-1,2,2]⟩,⟨[fg73r72,fg73r73,fg73r74,fg73r75,fg73r76,fg73r77],[2,2,1,1,5,4]⟩,⟨[fg73r78,fg73r79,fg73r69,fg73r80,fg73r81,fg73r82],[5,-1,-1,2,2,-2]⟩,⟨[fg73r78,fg73r79,fg73r69,fg73r80,fg73r81,fg73r83],[5,-1,-1,2,2,-2]⟩,⟨[fg73r78,fg73r79,fg73r69,fg73r80,fg73r81,fg73r84],[5,-1,-1,2,2,2]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r86,fg73r87,fg73r88],[7,3,1,1,1,2]⟩,⟨[fg73r14,fg73r57,fg73r58,fg73r89,fg73r60],[2,2,2,2,1]⟩,⟨[fg73r14,fg73r57,fg73r58,fg73r90,fg73r60],[2,2,2,2,1]⟩,⟨[fg73r6,fg73r91,fg73r83,fg73r92,fg73r89,fg73r26],[5,1,-4,3,3,6]⟩,⟨[fg73r93,fg73r94,fg73r69,fg73r95,fg73r96],[1,4,-4,4,4]⟩,⟨[fg73r93,fg73r94,fg73r96,fg73r69,fg73r95],[1,4,4,-4,4]⟩,⟨[fg73r97,fg73r94,fg73r69,fg73r95,fg73r98],[1,4,-4,4,4]⟩,⟨[fg73r14,fg73r99,fg73r100,fg73r101,fg73r50,fg73r102],[4,1,1,1,2,3]⟩,⟨[fg73r97,fg73r69,fg73r95,fg73r94,fg73r98],[1,-4,4,4,4]⟩,⟨[fg73r14,fg73r99,fg73r100,fg73r101,fg73r102,fg73r50],[4,1,1,1,3,2]⟩]
private theorem fg73k4:WidePrice73.allOkay73 5 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r105,fg73r106,fg73r107],[5,3,3,3,4,1,6]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r108,fg73r109,fg73r110],[5,3,3,3,1,-4,6]⟩,⟨[fg73r6,fg73r111,fg73r112,fg73r113,fg73r114,fg73r92,fg73r115],[19,8,2,3,3,6,12]⟩,⟨[fg73r6,fg73r99,fg73r116,fg73r117,fg73r118,fg73r119,fg73r120],[4,2,4,-2,2,4,1]⟩,⟨[fg73r6,fg73r111,fg73r112,fg73r113,fg73r114,fg73r121,fg73r122],[7,8,2,3,3,12,6]⟩,⟨[fg73r6,fg73r123,fg73r124,fg73r113,fg73r114,fg73r125,fg73r126],[11,2,8,5,5,8,10]⟩,⟨[fg73r14,fg73r127,fg73r128,fg73r129,fg73r130],[4,4,4,1,4]⟩,⟨[fg73r6,fg73r131,fg73r132,fg73r133,fg73r134,fg73r69,fg73r135],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r14,fg73r127,fg73r128,fg73r136,fg73r137],[4,4,4,1,4]⟩,⟨[fg73r6,fg73r111,fg73r132,fg73r138,fg73r139,fg73r69,fg73r135],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r6,fg73r99,fg73r140,fg73r141,fg73r142,fg73r143],[2,1,1,1,-3,1]⟩,⟨[fg73r6,fg73r111,fg73r132,fg73r138,fg73r69,fg73r135,fg73r139],[10,12,-6,1,-6,2,10]⟩,⟨[fg73r6,fg73r99,fg73r140,fg73r142,fg73r143,fg73r141],[2,1,1,-3,1,1]⟩,⟨[fg73r144,fg73r145,fg73r63,fg73r143,fg73r146],[1,1,-5,1,1]⟩,⟨[fg73r14,fg73r144,fg73r147,fg73r63,fg73r148,fg73r149,fg73r150],[1,1,-1,-1,1,1,3]⟩]
private theorem fg73k5:WidePrice73.allOkay73 6 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r6,fg73r91,fg73r151,fg73r152,fg73r153,fg73r154,fg73r124,fg73r155],[7,2,12,3,3,12,16,6]⟩,⟨[fg73r14,fg73r57,fg73r156,fg73r157,fg73r158,fg73r159,fg73r160,fg73r161],[4,6,2,2,8,2,10,5]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r162,fg73r163,fg73r164,fg73r165,fg73r166],[5,3,3,3,4,1,3,6]⟩,⟨[fg73r14,fg73r57,fg73r167,fg73r168,fg73r169,fg73r170,fg73r171,fg73r172],[10,4,6,2,5,8,2,10]⟩,⟨[fg73r14,fg73r57,fg73r167,fg73r173,fg73r174,fg73r175,fg73r176,fg73r177],[3,2,1,1,3,2,3,3]⟩,⟨[fg73r6,fg73r178,fg73r179,fg73r180,fg73r73,fg73r143,fg73r175,fg73r181],[3,1,-1,1,-5,-1,-2,3]⟩,⟨[fg73r14,fg73r57,fg73r167,fg73r168,fg73r169,fg73r170,fg73r182,fg73r183],[10,4,6,2,5,8,2,10]⟩,⟨[fg73r6,fg73r184,fg73r185,fg73r186,fg73r152,fg73r187,fg73r188,fg73r119],[19,6,8,2,3,3,6,12]⟩,⟨[fg73r14,fg73r57,fg73r156,fg73r157,fg73r159,fg73r158,fg73r160,fg73r161],[4,6,2,2,2,8,10,5]⟩,⟨[fg73r14,fg73r57,fg73r156,fg73r157,fg73r158,fg73r189,fg73r190,fg73r161],[4,6,2,2,8,2,10,5]⟩,⟨[fg73r6,fg73r91,fg73r151,fg73r124,fg73r152,fg73r153,fg73r191,fg73r154],[7,2,6,4,3,3,6,6]⟩,⟨[fg73r6,fg73r99,fg73r192,fg73r158,fg73r152,fg73r193,fg73r194,fg73r90],[2,2,1,2,1,1,3,2]⟩,⟨[fg73r14,fg73r184,fg73r185,fg73r195,fg73r196,fg73r197,fg73r198,fg73r190],[3,3,4,3,1,2,3,8]⟩,⟨[fg73r14,fg73r167,fg73r199,fg73r200,fg73r201,fg73r202,fg73r52,fg73r203],[40,40,1,40,5,1,19,20]⟩,⟨[fg73r72,fg73r204,fg73r205,fg73r206,fg73r152,fg73r34,fg73r207,fg73r208],[19,2,46,11,5,19,5,29]⟩,⟨[fg73r14,fg73r167,fg73r173,fg73r174,fg73r209,fg73r210],[3,3,1,2,1,2]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r86,fg73r211,fg73r212,fg73r213,fg73r214],[14,4,2,2,2,2,6,1]⟩,⟨[fg73r14,fg73r57,fg73r167,fg73r173,fg73r174,fg73r175,fg73r177,fg73r176],[3,2,1,1,3,2,3,3]⟩,⟨[fg73r6,fg73r178,fg73r179,fg73r180,fg73r175,fg73r73,fg73r143,fg73r181],[3,1,-1,1,-2,-5,-1,3]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r215,fg73r216,fg73r217,fg73r218,fg73r50],[4,8,2,2,1,4,6,6]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r185,fg73r219,fg73r220,fg73r221,fg73r222],[3,3,5,6,1,-1,1,9]⟩,⟨[fg73r6,fg73r178,fg73r185,fg73r223,fg73r224,fg73r73,fg73r143,fg73r166],[3,1,2,-1,1,-5,-1,3]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r86,fg73r225,fg73r211,fg73r226,fg73r88],[7,2,1,1,1,1,-1,3]⟩]
private theorem fg73k6:WidePrice73.allOkay73 7 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r228,fg73r229,fg73r230,fg73r231],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r228,fg73r229,fg73r230,fg73r232],[14,6,1,2,2,5,-1,2,2]⟩,⟨[fg73r14,fg73r233,fg73r234,fg73r235,fg73r236,fg73r237,fg73r238],[3,1,3,1,2,2,1]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r228,fg73r229,fg73r222,fg73r239],[14,6,1,2,2,1,-1,4,-2]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r228,fg73r229,fg73r222,fg73r231],[14,6,1,2,2,1,-1,4,-2]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r228,fg73r229,fg73r222,fg73r232],[14,6,1,2,2,1,-1,4,2]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r240,fg73r241,fg73r242,fg73r243,fg73r244],[1,7,3,1,1,1,1,4,1]⟩,⟨[fg73r6,fg73r233,fg73r245,fg73r246,fg73r247,fg73r248,fg73r238,fg73r249,fg73r170],[7,6,2,12,3,3,6,12,16]⟩,⟨[fg73r6,fg73r99,fg73r116,fg73r250,fg73r152,fg73r251,fg73r252,fg73r253,fg73r254],[3,2,2,-1,1,1,2,1,1]⟩,⟨[fg73r14,fg73r57,fg73r255,fg73r256,fg73r257,fg73r258,fg73r259,fg73r260,fg73r261],[3,2,3,1,1,6,8,6,3]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r262,fg73r263,fg73r264,fg73r265],[7,3,3,1,1,6,-3,1,5]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r86,fg73r266,fg73r267,fg73r268,fg73r269,fg73r270],[7,3,1,1,2,1,5,2,4]⟩,⟨[fg73r6,fg73r91,fg73r151,fg73r271,fg73r124,fg73r247,fg73r272,fg73r183],[7,2,6,3,4,3,3,6]⟩,⟨[fg73r14,fg73r273,fg73r274,fg73r275,fg73r124,fg73r276,fg73r277,fg73r278,fg73r113],[560,40,100,180,480,9,5,9,689]⟩,⟨[fg73r14,fg73r49,fg73r279,fg73r280,fg73r281,fg73r282,fg73r278,fg73r52,fg73r283],[40,19,40,1,40,5,1,19,20]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r284,fg73r285,fg73r263,fg73r286],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r284,fg73r285,fg73r263,fg73r287],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r262,fg73r285,fg73r263,fg73r288],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r262,fg73r285,fg73r263,fg73r289],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r104,fg73r227,fg73r262,fg73r263,fg73r290,fg73r291],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r14,fg73r57,fg73r85,fg73r86,fg73r163,fg73r266,fg73r292,fg73r293,fg73r294],[14,6,2,2,12,-6,1,6,10]⟩,⟨[fg73r295,fg73r296,fg73r77,fg73r297,fg73r247,fg73r298,fg73r50,fg73r183],[12,36,24,-9,4,4,28,36]⟩]
private theorem fg73k7:WidePrice73.allOkay73 8 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r6,fg73r99,fg73r85,fg73r104,fg73r299,fg73r262,fg73r300,fg73r301,fg73r302,fg73r303],[4,1,2,1,1,4,-2,2,1,1]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r215,fg73r262,fg73r300,fg73r304,fg73r305,fg73r306,fg73r303],[7,5,2,2,4,-2,1,2,2,1]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r307,fg73r308,fg73r309,fg73r154,fg73r310,fg73r311,fg73r303],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[fg73r14,fg73r233,fg73r234,fg73r235,fg73r236,fg73r312,fg73r313,fg73r314,fg73r315,fg73r316],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r317,fg73r318,fg73r319,fg73r222,fg73r320,fg73r321],[1,7,3,1,1,1,1,4,1,1]⟩,⟨[fg73r6,fg73r99,fg73r255,fg73r105,fg73r322,fg73r247,fg73r323,fg73r324,fg73r325,fg73r326],[8,8,2,4,-2,4,4,6,2,3]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r215,fg73r262,fg73r300,fg73r304,fg73r305,fg73r327,fg73r303],[7,5,2,2,4,-2,1,2,2,1]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r104,fg73r105,fg73r328,fg73r329,fg73r330,fg73r247,fg73r331],[4,4,2,2,6,1,-3,1,4,5]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r317,fg73r262,fg73r300,fg73r303,fg73r332,fg73r331],[5,7,3,1,1,6,-3,1,3,5]⟩,⟨[fg73r6,fg73r91,fg73r151,fg73r124,fg73r152,fg73r153,fg73r333,fg73r334,fg73r335,fg73r50],[164,10,60,80,78,18,3,120,6,60]⟩,⟨[fg73r6,fg73r111,fg73r132,fg73r113,fg73r336,fg73r334,fg73r337,fg73r338,fg73r339,fg73r340],[43,20,-10,21,1,40,1,2,10,30]⟩,⟨[fg73r14,fg73r167,fg73r179,fg73r341,fg73r342,fg73r170,fg73r343,fg73r201,fg73r344,fg73r39],[560,560,40,100,180,480,9,5,9,129]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r215,fg73r300,fg73r259,fg73r332,fg73r305,fg73r50,fg73r345],[2,11,3,3,-2,-4,1,1,7,6]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r317,fg73r300,fg73r259,fg73r346,fg73r347,fg73r348],[4,8,2,2,2,-2,-4,2,2,1]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r240,fg73r241,fg73r349,fg73r350,fg73r351,fg73r352],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r14,fg73r99,fg73r85,fg73r353,fg73r284,fg73r354,fg73r355,fg73r356,fg73r357,fg73r358],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r317,fg73r262,fg73r300,fg73r359,fg73r360,fg73r332],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r215,fg73r262,fg73r300,fg73r359,fg73r360,fg73r305],[7,5,2,2,6,-3,1,1,3]⟩,⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r240,fg73r241,fg73r361,fg73r350,fg73r362,fg73r363],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r14,fg73r99,fg73r85,fg73r353,fg73r262,fg73r354,fg73r355,fg73r359,fg73r364,fg73r365],[14,6,2,2,12,6,-6,1,6,16]⟩]
private theorem fg73k8:WidePrice73.allOkay73 9 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r6,fg73r99,fg73r103,fg73r104,fg73r317,fg73r318,fg73r366,fg73r367,fg73r320,fg73r368,fg73r369],[5,7,3,1,1,3,6,-3,3,1,5]⟩,⟨[fg73r14,fg73r99,fg73r100,fg73r370,fg73r361,fg73r371,fg73r372,fg73r373,fg73r374,fg73r375,fg73r376],[7,1,1,3,6,3,-3,3,1,3,8]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r104,fg73r299,fg73r308,fg73r366,fg73r367,fg73r377,fg73r378,fg73r368],[10,1,7,3,3,1,8,-4,5,1,3]⟩,⟨[fg73r6,fg73r99,fg73r85,fg73r104,fg73r299,fg73r308,fg73r366,fg73r367,fg73r377,fg73r311,fg73r368],[10,1,7,3,3,1,8,-4,5,1,3]⟩,⟨[fg73r9,fg73r379,fg73r380,fg73r158,fg73r152,fg73r381,fg73r382,fg73r383,fg73r384,fg73r385,fg73r386],[166,126,23,252,84,4,114,4,172,8,166]⟩]
private theorem fg73k9:WidePrice73.allOkay73 10 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r387,fg73r388,fg73r85,fg73r389,fg73r390,fg73r391,fg73r392,fg73r393,fg73r394,fg73r395,fg73r396,fg73r397],[1,1778479,3572223,13475883,2732983,947172,892993,5465366,175,6206314,-1740427,5001785986]⟩,⟨[fg73r387,fg73r388,fg73r398,fg73r85,fg73r240,fg73r390,fg73r399,fg73r400,fg73r401,fg73r393,fg73r396,fg73r402,fg73r88],[1,1778479,13591791,65808229,16209216,16208866,5001785811,175,892993,26210818,-10795982,892993,35114328]⟩,⟨[fg73r387,fg73r388,fg73r14,fg73r389,fg73r399,fg73r391,fg73r403,fg73r392,fg73r394,fg73r396,fg73r89,fg73r404],[2,3556958,12413828,32417732,10003571972,1,50475406,1785986,25238053,14397740,28809326,28810526]⟩,⟨[fg73r387,fg73r388,fg73r389,fg73r399,fg73r403,fg73r401,fg73r393,fg73r394,fg73r395,fg73r396,fg73r402,fg73r101,fg73r405],[1,1778479,16208866,5001785986,12823872,8198348,1,6412111,6206915,-15404741,8198348,8198949,7305355]⟩,⟨[fg73r387,fg73r388,fg73r406,fg73r389,fg73r390,fg73r399,fg73r403,fg73r394,fg73r396,fg73r101,fg73r407,fg73r152],[6,10670874,20379568,68442670,28810526,30010715916,15804546,7903323,14382694,10193387,5357958,67810839]⟩,⟨[fg73r387,fg73r388,fg73r85,fg73r389,fg73r399,fg73r400,fg73r401,fg73r393,fg73r395,fg73r396,fg73r402,fg73r407,fg73r408],[1,1778479,9092368,16208866,5001785811,175,892818,7305531,13512445,-8099211,892818,175,8198949]⟩,⟨[fg73r387,fg73r388,fg73r85,fg73r389,fg73r390,fg73r399,fg73r400,fg73r401,fg73r393,fg73r396,fg73r409,fg73r410,fg73r50],[2,3556958,50065712,13591791,18825941,10003571622,350,1785986,25238054,29653109,35867296,18826641,29453283]⟩,⟨[fg73r387,fg73r388,fg73r389,fg73r399,fg73r400,fg73r401,fg73r411,fg73r396,fg73r410,fg73r122,fg73r102,fg73r412,fg73r413],[1,1778479,16208866,5001785811,175,8568623,3103457,-4473210,2732583,2733183,25238053,12619027,7675630]⟩,⟨[fg73r387,fg73r388,fg73r269,fg73r389,fg73r390,fg73r399,fg73r400,fg73r393,fg73r395,fg73r122,fg73r102,fg73r414],[1,1778479,4428201,14423230,1785636,5001785811,175,2777592,5413234,3635121,4491449,892993]⟩,⟨[fg73r387,fg73r388,fg73r406,fg73r389,fg73r399,fg73r392,fg73r415,fg73r73,fg73r113,fg73r416,fg73r417,fg73r247],[1,1778479,999479,16208866,5001785986,892993,7206393,9825788,350,12619027,5413234,7198870]⟩,⟨[fg73r387,fg73r388,fg73r398,fg73r85,fg73r406,fg73r389,fg73r403,fg73r400,fg73r392,fg73r401,fg73r395,fg73r411,fg73r418],[2,3556958,1200,16399100,16396698,32417732,20007143244,10003571972,350,1785636,25239254,1785636,7206393]⟩,⟨[fg73r387,fg73r388,fg73r269,fg73r85,fg73r389,fg73r390,fg73r403,fg73r400,fg73r392,fg73r393,fg73r419,fg73r420],[3,5335437,18618942,1145032,34221335,14405263,30010714866,15005357958,2678979,19238139,9048355,8119851]⟩,⟨[fg73r421,fg73r388,fg73r422,fg73r99,fg73r389,fg73r390,fg73r423,fg73r403,fg73r400,fg73r395,fg73r102,fg73r396],[3,19690305,1301,2370244,262949196,33616120,4867899,30014145825,14990264202,64778844,19481006,-17676620]⟩,⟨[fg73r421,fg73r388,fg73r398,fg73r14,fg73r389,fg73r390,fg73r423,fg73r403,fg73r400,fg73r395,fg73r102,fg73r418],[1,6563435,1301,790515,86859217,11205807,1622633,10004715275,4996754734,21594249,6489332,2946537]⟩,⟨[fg73r421,fg73r388,fg73r269,fg73r14,fg73r424,fg73r389,fg73r390,fg73r423,fg73r403,fg73r400,fg73r102,fg73r420],[2,13126870,43185896,1581030,43188498,173718434,22411614,3245266,20009430550,9993509468,99355660,15701175]⟩,⟨[fg73r421,fg73r388,fg73r14,fg73r389,fg73r399,fg73r403,fg73r415,fg73r73,fg73r416,fg73r417,fg73r247,fg73r405],[1,6563435,19736956,98065024,4996754734,11205807,28304688,37891682,21592948,18946441,26906982,1622633]⟩,⟨[fg73r425,fg73r388,fg73r85,fg73r406,fg73r240,fg73r390,fg73r426,fg73r403,fg73r400,fg73r427,fg73r395,fg73r396,fg73r88],[1,12013805,305187151,93092949,55429463,76316411,3122418,10008397276,4993755164,3122418,11021748,-37995478,138656712]⟩,⟨[fg73r425,fg73r388,fg73r85,fg73r422,fg73r389,fg73r390,fg73r423,fg73r403,fg73r400,fg73r394,fg73r396,fg73r404],[4,48055220,123366124,3621811,181252671,124012973,12489672,40121763088,19975020656,44086992,66114129,11487291]⟩,⟨[fg73r425,fg73r388,fg73r398,fg73r85,fg73r406,fg73r389,fg73r390,fg73r426,fg73r403,fg73r400,fg73r427,fg73r395,fg73r418],[1,12013805,27631677,55505404,9865700,55429463,20886948,3122418,10008397276,4993755164,3122418,38653425,5098846]⟩,⟨[fg73r425,fg73r388,fg73r424,fg73r389,fg73r390,fg73r426,fg73r423,fg73r403,fg73r400,fg73r427,fg73r393,fg73r419,fg73r420],[2,24027610,46338753,100536227,52096595,3932740,2312096,20016794552,9987510328,3932740,22043496,10322699,28455733]⟩,⟨[fg73r428,fg73r388,fg73r14,fg73r85,fg73r99,fg73r390,fg73r429,fg73r392,fg73r401,fg73r395,fg73r411,fg73r396,fg73r397],[1,17770572,250,114179604,25,125,351,238,8954986,132089502,8954986,-74649786,5017910448]⟩,⟨[fg73r428,fg73r388,fg73r14,fg73r85,fg73r389,fg73r399,fg73r403,fg73r392,fg73r394,fg73r419,fg73r396,fg73r247],[1,17770572,149999749,114179104,100,5017910448,264178653,8955224,132089502,601,-74649786,150000200]⟩,⟨[fg73r428,fg73r388,fg73r85,fg73r390,fg73r399,fg73r400,fg73r401,fg73r393,fg73r395,fg73r415,fg73r402,fg73r430,fg73r431],[2,35541144,747900316,200,10035820545,351,17910448,149299572,282089050,167210822,17910448,167210520,167209618]⟩,⟨[fg73r428,fg73r388,fg73r14,fg73r85,fg73r99,fg73r390,fg73r399,fg73r400,fg73r401,fg73r395,fg73r396,fg73r402,fg73r412],[2,35541144,17910948,246268454,8955625,8955825,10035820545,351,17910448,255222477,-149299572,17910448,8956527]⟩,⟨[fg73r428,fg73r388,fg73r85,fg73r99,fg73r390,fg73r399,fg73r400,fg73r401,fg73r393,fg73r396,fg73r409,fg73r410,fg73r50],[2,35541144,716419076,188059768,188059968,10035820545,351,17910448,264179004,302940102,358210892,188060670,282089952]⟩,⟨[fg73r428,fg73r388,fg73r14,fg73r99,fg73r390,fg73r399,fg73r400,fg73r401,fg73r395,fg73r411,fg73r396,fg73r412,fg73r413],[4,71082288,1000,802,1202,20071641090,702,149999899,299997396,149999899,-298599144,228360612,114179003]⟩,⟨[fg73r428,fg73r388,fg73r269,fg73r14,fg73r85,fg73r99,fg73r390,fg73r399,fg73r400,fg73r395,fg73r122,fg73r414],[2,35541144,149299572,77660886,73039840,35819994,35820194,10035820545,351,114879432,77660386,17910448]⟩,⟨[fg73r428,fg73r388,fg73r14,fg73r85,fg73r389,fg73r403,fg73r400,fg73r392,fg73r401,fg73r395,fg73r411,fg73r432,fg73r418],[2,35541144,300,228358208,200,20071641090,10035820896,351,17910097,264179004,17910097,1202,74650387]⟩,⟨[fg73r428,fg73r388,fg73r269,fg73r14,fg73r85,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r415,fg73r420],[1,17770572,132089502,250,114180306,17909997,17910097,10035820545,5017910448,8955224,96269909,28719858]⟩]
private theorem fg73k10:WidePrice73.allOkay73 12 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r433,fg73r388,fg73r85,fg73r406,fg73r389,fg73r390,fg73r391,fg73r403,fg73r400,fg73r392,fg73r434,fg73r435,fg73r88],[1,1778479,11748253,4573470,9009996,7198870,5413234,10003571622,5001785986,892993,206,3617356,7191347]⟩,⟨[fg73r433,fg73r388,fg73r14,fg73r390,fg73r391,fg73r403,fg73r400,fg73r392,fg73r434,fg73r432,fg73r102,fg73r404,fg73r39],[1,1778479,8053882,3581514,1795878,10003571622,5001785986,892993,206,3617356,10911997,43365,12627352]⟩,⟨[fg73r433,fg73r388,fg73r389,fg73r391,fg73r403,fg73r400,fg73r392,fg73r434,fg73r435,fg73r102,fg73r436,fg73r404,fg73r52],[1,1778479,26033136,5413234,10003571622,5001785986,892993,206,3617356,21620697,7198870,7206393,9824270]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r85,fg73r406,fg73r389,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r437,fg73r438],[2,3556958,3591756,12827828,12825426,19798105,12619627,20007143244,10003571972,1785986,412,5413234,9048355]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r403,fg73r429,fg73r392,fg73r434,fg73r73,fg73r439],[1,1778479,1795878,6412713,14423230,1785636,5001785986,9048005,9048355,892993,206,11682796,2706617]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r392,fg73r434,fg73r73,fg73r440,fg73r113,fg73r441,fg73r442],[1,1778479,1795878,6206914,16208866,5001785986,892993,206,25238053,5413234,350,7198870,7206393]⟩,⟨[fg73r433,fg73r388,fg73r406,fg73r389,fg73r390,fg73r399,fg73r392,fg73r434,fg73r435,fg73r150,fg73r73,fg73r113,fg73r412],[1,1778479,4573470,9009996,7198870,5001785986,892993,206,3617356,7191347,-11748253,350,5413234]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r444,fg73r431,fg73r437],[1,1778479,3581514,6206914,16208866,10028809675,5001785986,25238053,892993,206,14405263,1785636,3599435]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r406,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r432,fg73r431,fg73r445],[2,3556958,7163028,16396698,32417732,20041222652,10003571972,34079408,1785986,412,28810526,3571272,7206393]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r406,fg73r389,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r432,fg73r444,fg73r102],[1,1778479,1795878,2777592,14423230,1785636,10003571622,5001785986,892993,206,5413234,3635121,15317917]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r392,fg73r434,fg73r444,fg73r73,fg73r446,fg73r113,fg73r437],[1,1778479,1795878,6206914,16208866,5001785986,892993,206,9048355,25238053,1785636,350,2706617]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r447,fg73r448,fg73r437],[1,1778479,3581514,6206914,16208866,10028809675,5001785986,25238053,892993,206,14405263,1785636,3599435]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r406,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r432,fg73r448,fg73r445],[2,3556958,7163028,16396698,32417732,20041222652,10003571972,34079408,1785986,412,28810526,3571272,7206393]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r406,fg73r389,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r432,fg73r447,fg73r102],[1,1778479,1795878,2777592,14423230,1785636,10003571622,5001785986,892993,206,5413234,3635121,15317917]⟩,⟨[fg73r433,fg73r388,fg73r14,fg73r389,fg73r399,fg73r392,fg73r434,fg73r435,fg73r449,fg73r450,fg73r73,fg73r446,fg73r113],[1,1778479,9824270,16208866,5001785986,892993,206,3617356,5413234,7191347,21620697,7198870,350]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r406,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r432,fg73r277,fg73r451],[1,1778479,3581514,991956,16208866,10027817719,5001785986,24246097,892993,206,7198870,7206393,1785636]⟩,⟨[fg73r433,fg73r388,fg73r406,fg73r389,fg73r390,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r435,fg73r432,fg73r452],[2,3556958,9146940,25211339,7206393,20019603473,10003571972,12460229,1785986,412,43365,7191347,3635121]⟩,⟨[fg73r433,fg73r406,fg73r389,fg73r390,fg73r453,fg73r392,fg73r454,fg73r434,fg73r435,fg73r455,fg73r456,fg73r457,fg73r102,fg73r397],[12,58675951,140364071,32334395,1400,10715916,21341748,7119316,7371242,18017815,10903963,43148082,63854611,60021431832]⟩,⟨[fg73r433,fg73r85,fg73r406,fg73r389,fg73r399,fg73r400,fg73r392,fg73r454,fg73r434,fg73r435,fg73r456,fg73r457,fg73r458,fg73r459],[2,23541644,5583191,3607206,10003571622,350,1785986,3556958,32367896,10813507,14405263,-14405263,7198870,17976535]⟩,⟨[fg73r433,fg73r388,fg73r406,fg73r389,fg73r390,fg73r399,fg73r400,fg73r401,fg73r435,fg73r457,fg73r102,fg73r458,fg73r460,fg73r461],[2,3556958,185408,23409552,9008180,10003571622,350,1785986,5417124,1785986,8840854,1801787,3571560,9008880]⟩,⟨[fg73r433,fg73r85,fg73r406,fg73r390,fg73r399,fg73r400,fg73r392,fg73r435,fg73r456,fg73r462,fg73r457,fg73r458,fg73r463,fg73r464],[6,221770614,81500796,39560276,30010714866,1050,5357958,18071192,28846460,89942170,-28846460,46787557,-68365030,-10670874]⟩,⟨[fg73r433,fg73r388,fg73r14,fg73r399,fg73r400,fg73r392,fg73r455,fg73r457,fg73r465,fg73r102,fg73r466,fg73r467,fg73r460,fg73r39],[6,10670874,69669632,30010714866,1050,5357958,21578533,75538864,89449,151070522,10803265,21619179,64762360,97253196]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r389,fg73r399,fg73r400,fg73r392,fg73r457,fg73r102,fg73r466,fg73r467,fg73r460,fg73r468,fg73r52],[2,3556958,7163028,44831560,10003571622,350,1785986,14405263,50476106,14405263,7206393,28810114,10833991,12413828]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r400,fg73r392,fg73r456,fg73r457,fg73r102,fg73r466,fg73r463,fg73r464],[6,14331494,5996874,61172428,7157590,30010714866,1050,5357958,14461589,3556226,58954728,18017815,-3559658,-10670874]⟩,⟨[fg73r433,fg73r85,fg73r389,fg73r399,fg73r400,fg73r392,fg73r435,fg73r455,fg73r456,fg73r465,fg73r469,fg73r470,fg73r471,fg73r345],[6,70534656,54014838,30010714866,1050,5357958,49190094,7206393,21619179,21574041,-35940724,3556958,31139790,85046826]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r400,fg73r401,fg73r457,fg73r102,fg73r466,fg73r469,fg73r470,fg73r472],[12,37766619,11993748,151268034,43238358,60021429732,2100,10715916,26931999,117909456,16216083,39633694,7113916,59458641]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r400,fg73r392,fg73r454,fg73r456,fg73r457,fg73r102,fg73r466,fg73r473],[6,14331494,5996874,61172428,7157590,30010714866,1050,5357958,7111216,14461589,3556226,58954728,18017815,3559658]⟩,⟨[fg73r433,fg73r269,fg73r14,fg73r474,fg73r399,fg73r400,fg73r392,fg73r454,fg73r434,fg73r457,fg73r102,fg73r39,fg73r475,fg73r467],[2,3591756,44831560,25239254,10003571622,350,1785986,3556958,54035878,-25239254,50476106,32417732,54049780,7206393]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r14,fg73r85,fg73r390,fg73r399,fg73r400,fg73r401,fg73r434,fg73r457,fg73r476,fg73r39,fg73r458],[2,3556958,57645036,17807020,30601014,27025940,10003571622,350,1785986,50481720,-25240654,27026640,5391792,19819547]⟩,⟨[fg73r433,fg73r388,fg73r14,fg73r399,fg73r400,fg73r401,fg73r457,fg73r102,fg73r477,fg73r39,fg73r478,fg73r460,fg73r479,fg73r467],[6,10670874,73260688,30010714866,1050,5357958,86433678,120811322,50458724,97253196,81077820,172866120,81075720,21619179]⟩,⟨[fg73r433,fg73r388,fg73r14,fg73r399,fg73r400,fg73r401,fg73r457,fg73r102,fg73r477,fg73r39,fg73r460,fg73r480,fg73r413,fg73r467],[6,10670874,235410728,30010714866,1050,86431578,86431578,201886342,50458024,97253196,172861920,162149340,81073620,21619179]⟩,⟨[fg73r433,fg73r388,fg73r14,fg73r399,fg73r400,fg73r427,fg73r457,fg73r481,fg73r102,fg73r39,fg73r460,fg73r414,fg73r482,fg73r467],[14,24898706,61530800,70025001354,2450,50616438,-50616438,50458024,353332742,226924124,100596336,63118340,75773756,50444751]⟩]
private theorem fg73k11:WidePrice73.allOkay73 13 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r433,fg73r388,fg73r14,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r102,fg73r477,fg73r39,fg73r460,fg73r483,fg73r467],[6,10670874,78668396,30010714866,1050,5357958,5357958,16214724,164051986,12623668,97253196,75573576,16216824,21619179]⟩,⟨[fg73r433,fg73r14,fg73r390,fg73r399,fg73r400,fg73r392,fg73r455,fg73r456,fg73r457,fg73r102,fg73r477,fg73r39,fg73r463,fg73r464],[36,237691718,96998985,180064289196,6300,32147748,54053445,32716089,129444246,397082254,7372642,421088013,-21357948,-64025244]⟩,⟨[fg73r433,fg73r14,fg73r390,fg73r399,fg73r400,fg73r392,fg73r455,fg73r456,fg73r457,fg73r102,fg73r477,fg73r39,fg73r469,fg73r470],[36,237691718,96998985,180064289196,6300,32147748,54053445,32716089,129444246,397082254,7372642,421088013,-16200,21341748]⟩,⟨[fg73r433,fg73r14,fg73r390,fg73r399,fg73r400,fg73r392,fg73r454,fg73r455,fg73r456,fg73r457,fg73r102,fg73r477,fg73r39,fg73r473],[36,237691718,96998985,180064289196,6300,32147748,42667296,54053445,32716089,129444246,397082254,7372642,421088013,21357948]⟩,⟨[fg73r433,fg73r85,fg73r406,fg73r390,fg73r399,fg73r400,fg73r401,fg73r454,fg73r434,fg73r435,fg73r462,fg73r457,fg73r484,fg73r458],[2,131616458,23594960,32417732,10003571622,350,1785986,3556958,64822262,28826676,5391792,-30632446,32418432,25211339]⟩,⟨[fg73r433,fg73r388,fg73r398,fg73r389,fg73r399,fg73r400,fg73r401,fg73r435,fg73r455,fg73r457,fg73r102,fg73r407,fg73r460,fg73r485],[3,5335437,621004,48626598,15005357433,525,2678454,297414,6306052,21596610,75416745,525,17968394,21619179]⟩,⟨[fg73r433,fg73r388,fg73r389,fg73r399,fg73r400,fg73r427,fg73r435,fg73r457,fg73r481,fg73r102,fg73r467,fg73r460,fg73r414,fg73r152],[18,32012622,291759588,90032144598,3150,10954166,158524448,-10954166,54049780,295760506,64857537,194287080,27028040,82750692]⟩,⟨[fg73r433,fg73r388,fg73r389,fg73r399,fg73r400,fg73r434,fg73r102,fg73r486,fg73r467,fg73r480,fg73r414,fg73r408,fg73r487],[2,3556958,32417732,10003571622,350,412,44269192,6206914,7206393,25239254,1785986,40268240,28810526]⟩,⟨[fg73r433,fg73r388,fg73r406,fg73r389,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r102,fg73r460,fg73r200,fg73r408,fg73r488],[4,7113916,6703479,64835464,20007143244,700,3571972,3571972,6306227,94248733,32368028,28825572,5428942,6307627]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r400,fg73r427,fg73r455,fg73r457,fg73r102,fg73r407,fg73r463,fg73r464],[12,3532721,66047193,151268034,43238358,60021429732,2100,10905363,18017815,43148082,63856011,21621279,-7119316,-21341748]⟩,⟨[fg73r433,fg73r389,fg73r390,fg73r399,fg73r400,fg73r427,fg73r435,fg73r457,fg73r102,fg73r484,fg73r407,fg73r469,fg73r470,fg73r489],[6,75634017,21619179,30010714866,1050,49251546,5996874,-66023688,58954728,16772142,54609504,-139162528,3556958,104369871]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r102,fg73r469,fg73r470,fg73r490],[30,21444174,111064785,378170085,108095895,150053574330,5250,26789790,26789790,16216083,213693225,82868152,17784790,124322478]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r400,fg73r427,fg73r454,fg73r455,fg73r457,fg73r102,fg73r407,fg73r473],[12,3532721,66047193,151268034,43238358,60021429732,2100,10905363,14222432,18017815,43148082,63856011,21621279,7119316]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r392,fg73r454,fg73r434,fg73r457,fg73r73,fg73r491,fg73r113,fg73r492],[2,3591756,1998958,25211339,7206393,10003571972,1785986,3556958,25210306,-10826468,19651576,-10826468,700,18017815]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r392,fg73r454,fg73r457,fg73r73,fg73r491,fg73r113,fg73r458,fg73r493],[4,7183512,29208222,37817525,27017939,20007143944,3571972,7113916,3557370,-36327766,3557370,1400,12605153,26990135]⟩,⟨[fg73r433,fg73r388,fg73r269,fg73r406,fg73r389,fg73r399,fg73r392,fg73r457,fg73r465,fg73r73,fg73r491,fg73r113,fg73r467,fg73r460],[6,10670874,10775268,16808296,97253196,30010715916,5357958,32381798,54049780,-81579098,32381798,2100,21619179,64762360]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r392,fg73r457,fg73r465,fg73r73,fg73r491,fg73r113,fg73r463,fg73r464],[6,10775268,24014689,75634017,21619179,30010715916,5357958,3556226,18017815,-31134347,3556226,2100,-3559658,-10670874]⟩,⟨[fg73r433,fg73r14,fg73r389,fg73r390,fg73r399,fg73r392,fg73r435,fg73r457,fg73r73,fg73r491,fg73r113,fg73r469,fg73r470,fg73r494],[6,37281303,75634017,21619179,30010715916,5357958,43278177,21574041,21673425,21574041,2100,36032930,3556958,54053445]⟩,⟨[fg73r433,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r392,fg73r454,fg73r457,fg73r465,fg73r73,fg73r491,fg73r113,fg73r473],[6,10775268,24014689,75634017,21619179,30010715916,5357958,7111216,3556226,18017815,-31134347,3556226,2100,3559658]⟩,⟨[fg73r495,fg73r388,fg73r389,fg73r390,fg73r423,fg73r391,fg73r403,fg73r400,fg73r496,fg73r434,fg73r432,fg73r102,fg73r50],[1,6563435,80831324,17233700,1622633,5372197,10005370971,4996754734,655696,50,9673282,25566258,6162712]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r423,fg73r403,fg73r400,fg73r434,fg73r432,fg73r102,fg73r122,fg73r431],[1,6563435,17233700,17889396,98065024,1622633,10004715275,4996754734,50,26906982,94501058,28304688,11205807]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r390,fg73r423,fg73r403,fg73r400,fg73r434,fg73r432,fg73r102,fg73r412],[1,6563435,3081356,3737052,83912680,14152344,1622633,10004715275,4996754734,50,12754638,37891682,2946537]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r73,fg73r440,fg73r446,fg73r405,fg73r155],[1,6563435,6027893,48041644,98065024,4996754734,11205807,50,94501058,18946441,26906982,1622633,25509276]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r73,fg73r440,fg73r405,fg73r441,fg73r442],[1,6563435,6027893,48041644,98065024,4996754734,11205807,50,94501058,18946441,1622633,26906982,28304688]⟩,⟨[fg73r495,fg73r388,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r434,fg73r435,fg73r73,fg73r405,fg73r150,fg73r412],[1,6563435,7146228,71158042,26906982,4996754734,11205807,50,12918548,-26045418,1622633,25509276,18946441]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r73,fg73r405,fg73r444,fg73r431,fg73r437],[1,6563435,13988434,48041644,98065024,4996754734,11205807,50,94501058,1622633,55211670,7960541,13453491]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r406,fg73r389,fg73r399,fg73r403,fg73r434,fg73r432,fg73r73,fg73r405,fg73r431,fg73r445],[1,6563435,13988434,7170026,98065024,4996754734,11205807,50,55211670,87331032,1622633,7960541,14152344]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r73,fg73r446,fg73r405,fg73r444,fg73r437],[2,13126870,12055786,96083288,196130048,9993509468,22411614,100,189002116,15921082,3245266,62660094,18946441]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r73,fg73r405,fg73r447,fg73r448,fg73r437],[1,6563435,13988434,48041644,98065024,4996754734,11205807,50,94501058,1622633,55211670,7960541,13453491]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r406,fg73r389,fg73r399,fg73r403,fg73r434,fg73r432,fg73r73,fg73r405,fg73r448,fg73r445],[1,6563435,13988434,7170026,98065024,4996754734,11205807,50,55211670,87331032,1622633,7960541,14152344]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r73,fg73r446,fg73r405,fg73r447,fg73r437],[2,13126870,12055786,96083288,196130048,9993509468,22411614,100,189002116,15921082,3245266,62660094,18946441]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r432,fg73r73,fg73r405,fg73r277,fg73r451],[1,6563435,13988434,21134662,98065024,4996754734,11205807,50,26906982,94501058,1622633,28304688,7960541]⟩]
private theorem fg73k12:WidePrice73.allOkay73 13 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r495,fg73r388,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r435,fg73r73,fg73r446,fg73r405,fg73r452,fg73r497],[1,6563435,60960192,98065024,4996754734,11205807,50,12918548,81582510,26906982,1622633,18946441,25509276]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r434,fg73r432,fg73r73,fg73r405,fg73r498],[1,6563435,6027893,13174121,90104483,7960541,4996754734,11205807,50,18946441,62658894,1622633,12383606]⟩,⟨[fg73r495,fg73r269,fg73r85,fg73r406,fg73r389,fg73r403,fg73r400,fg73r454,fg73r434,fg73r456,fg73r457,fg73r458,fg73r405,fg73r499],[1,13988434,23092308,7170026,42853354,10004715275,4996754734,6563435,61775155,27605835,-27605835,13453491,1622633,35566376]⟩,⟨[fg73r495,fg73r388,fg73r398,fg73r14,fg73r389,fg73r390,fg73r403,fg73r400,fg73r401,fg73r457,fg73r102,fg73r405,fg73r461,fg73r460],[1,6563435,25673186,19736956,83912680,14152344,10004715275,4996754734,12754638,12754638,37891682,14377271,31701079,25509226]⟩,⟨[fg73r495,fg73r85,fg73r406,fg73r390,fg73r403,fg73r400,fg73r435,fg73r456,fg73r462,fg73r457,fg73r458,fg73r405,fg73r463,fg73r464],[3,796915428,192035442,113986106,30014145825,14990264202,72020804,90104483,356532274,-90104483,161633557,4867899,-199899421,-19690305]⟩,⟨[fg73r495,fg73r269,fg73r85,fg73r389,fg73r390,fg73r403,fg73r400,fg73r427,fg73r454,fg73r434,fg73r457,fg73r458,fg73r407,fg73r500],[1,6027893,1582230,74044202,24020822,10004715275,4996754734,16850796,6563435,40265077,-16850796,9868478,15228163,17641311]⟩,⟨[fg73r495,fg73r269,fg73r14,fg73r389,fg73r390,fg73r403,fg73r400,fg73r454,fg73r434,fg73r102,fg73r458,fg73r281,fg73r413],[1,6027893,11233864,79661134,18403890,10004715275,4996754734,6563435,6563485,20885498,4251546,10443349,1622633]⟩,⟨[fg73r495,fg73r269,fg73r14,fg73r389,fg73r390,fg73r403,fg73r400,fg73r427,fg73r454,fg73r434,fg73r457,fg73r102,fg73r458,fg73r414],[5,30139465,35282622,387862321,102462799,50023576375,24983773670,31330047,32817175,95477519,-31330047,62654094,31701079,23216882]⟩,⟨[fg73r495,fg73r388,fg73r398,fg73r389,fg73r403,fg73r427,fg73r435,fg73r455,fg73r457,fg73r481,fg73r102,fg73r467,fg73r460,fg73r397],[3,19690305,23578454,294195072,33617421,4867899,26377977,805268,-2452095,33617421,257125197,42457032,126344272,14990264202]⟩,⟨[fg73r495,fg73r388,fg73r14,fg73r389,fg73r399,fg73r403,fg73r427,fg73r455,fg73r457,fg73r102,fg73r467,fg73r460,fg73r466,fg73r479],[9,59070915,88013773,882585216,44970792606,100852263,14603697,103268067,396052767,833231111,127371096,379032816,83573852,17278411]⟩,⟨[fg73r495,fg73r388,fg73r14,fg73r389,fg73r399,fg73r403,fg73r427,fg73r455,fg73r457,fg73r481,fg73r102,fg73r467,fg73r460,fg73r477],[9,59070915,20778931,882585216,44970792606,100852263,14603697,2415804,-7356285,100852263,900465953,127371096,379032816,49956431]⟩,⟨[fg73r495,fg73r388,fg73r389,fg73r399,fg73r403,fg73r427,fg73r435,fg73r455,fg73r457,fg73r481,fg73r102,fg73r467,fg73r460,fg73r482],[2,13126870,196130048,9993509468,22411614,3245266,17585318,20185557,57311405,10622387,171416798,28304688,76370030,11789227]⟩,⟨[fg73r495,fg73r388,fg73r398,fg73r389,fg73r399,fg73r403,fg73r427,fg73r435,fg73r457,fg73r481,fg73r102,fg73r467,fg73r460,fg73r485],[1,6563435,8396330,98065024,4996754734,11205807,1622633,7987391,-1622633,11205807,86513667,13749710,41577912,805268]⟩,⟨[fg73r495,fg73r14,fg73r389,fg73r390,fg73r403,fg73r400,fg73r427,fg73r455,fg73r456,fg73r457,fg73r465,fg73r102,fg73r463,fg73r464],[6,25505165,496823135,78261119,60028291650,29980528404,9735798,29514413,6652945,72154496,4373332,209856764,-13129570,-39380610]⟩,⟨[fg73r495,fg73r14,fg73r389,fg73r390,fg73r403,fg73r400,fg73r427,fg73r455,fg73r456,fg73r457,fg73r465,fg73r102,fg73r469,fg73r470],[6,25505165,496823135,78261119,60028291650,29980528404,9735798,29514413,6652945,72154496,4373332,209856764,-2700,13126870]⟩,⟨[fg73r495,fg73r14,fg73r389,fg73r390,fg73r403,fg73r400,fg73r427,fg73r454,fg73r455,fg73r456,fg73r457,fg73r465,fg73r102,fg73r473],[6,25505165,496823135,78261119,60028291650,29980528404,9735798,26251040,29514413,6652945,72154496,4373332,209856764,13129570]⟩,⟨[fg73r495,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r454,fg73r434,fg73r457,fg73r73,fg73r491,fg73r405,fg73r492,fg73r501],[1,6027893,48041644,98065024,4996754734,11205807,6563435,101065743,-47251129,94501058,-47251129,1622633,102462799,14152344]⟩,⟨[fg73r495,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r457,fg73r465,fg73r73,fg73r491,fg73r405,fg73r467,fg73r460],[3,19690305,18083679,41662133,294195072,14990264202,33617421,63172211,102462799,-126348022,63172211,4867899,42457032,126344272]⟩,⟨[fg73r495,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r457,fg73r465,fg73r73,fg73r491,fg73r405,fg73r463,fg73r464],[3,18083679,27509789,251738040,42457032,14990264202,33617421,6562835,31701079,-13129270,6562835,4867899,-6564785,-19690305]⟩,⟨[fg73r495,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r435,fg73r457,fg73r73,fg73r491,fg73r405,fg73r469,fg73r470,fg73r494],[3,136230426,251738040,42457032,14990264202,33617421,77019558,38263914,36655488,38263914,4867899,63400808,6563435,95103237]⟩,⟨[fg73r495,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r454,fg73r457,fg73r465,fg73r73,fg73r491,fg73r405,fg73r473],[3,18083679,27509789,251738040,42457032,14990264202,33617421,13125520,6562835,31701079,-13129270,6562835,4867899,6564785]⟩,⟨[fg73r502,fg73r388,fg73r398,fg73r85,fg73r389,fg73r390,fg73r423,fg73r391,fg73r403,fg73r400,fg73r434,fg73r435,fg73r437],[1,12013805,1759134,19974397,42544988,33771423,3122418,12884475,10008397276,4993755164,50,103643,7785629]⟩,⟨[fg73r502,fg73r388,fg73r269,fg73r406,fg73r389,fg73r390,fg73r426,fg73r403,fg73r400,fg73r427,fg73r434,fg73r432,fg73r102,fg73r445],[1,12013805,11021698,9865700,55429463,20886948,3122418,10008397276,4993755164,3122418,50,38653425,21801446,5098846]⟩,⟨[fg73r502,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r434,fg73r73,fg73r440,fg73r446,fg73r405,fg73r150],[1,12013805,11021698,73684039,76316411,4993755164,20886948,50,115214938,34700569,49342681,3122418,46713774]⟩,⟨[fg73r502,fg73r388,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r434,fg73r432,fg73r73,fg73r405,fg73r444],[1,12013805,11021698,9699246,61674299,14642112,4993755164,20886948,50,34700569,56646490,3122418,22687364]⟩,⟨[fg73r502,fg73r406,fg73r389,fg73r390,fg73r403,fg73r427,fg73r454,fg73r434,fg73r435,fg73r455,fg73r456,fg73r457,fg73r102,fg73r397],[3,18336928,143343582,70309113,62660844,9367254,36041415,12015155,3611903,29028728,7648269,70070661,11866455,14981265492]⟩,⟨[fg73r502,fg73r269,fg73r85,fg73r406,fg73r474,fg73r99,fg73r390,fg73r399,fg73r403,fg73r454,fg73r434,fg73r457,fg73r405,fg73r503],[1,11021698,323087362,102129300,34700569,7726839,84043250,4993755164,20886948,12013805,81414993,-34700569,3122418,116114912]⟩,⟨[fg73r502,fg73r85,fg73r389,fg73r399,fg73r403,fg73r454,fg73r434,fg73r456,fg73r457,fg73r405,fg73r458,fg73r459,fg73r499,fg73r504],[2,64306280,5264744,9987510328,41773896,24027610,171395788,73684039,-73684039,6244836,49342681,51327620,51640643,55260460]⟩,⟨[fg73r502,fg73r388,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r401,fg73r457,fg73r102,fg73r405,fg73r505,fg73r460,fg73r461],[1,12013805,21712451,50330617,25985794,4993755164,20886948,23356887,23356887,11271762,26479305,47035758,46713724,11021698]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r85,fg73r389,fg73r390,fg73r399,fg73r403,fg73r454,fg73r434,fg73r458,fg73r281,fg73r413],[1,11021698,6141193,19870754,42544988,33771423,4993755164,20886948,12013805,12013855,7785629,19129311,3122418]⟩,⟨[fg73r502,fg73r269,fg73r85,fg73r406,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r454,fg73r434,fg73r457,fg73r458,fg73r414],[5,55108490,183423671,7552657,193595629,187986426,24968775820,104434740,57387933,60069025,174845141,-57387933,58057456,41775843]⟩,⟨[fg73r502,fg73r388,fg73r389,fg73r399,fg73r403,fg73r455,fg73r457,fg73r102,fg73r466,fg73r479,fg73r460,fg73r405,fg73r506,fg73r467],[7,84096635,534214877,34956286148,146208636,169724497,609186687,803197175,96705805,3307391,539475036,21856926,2481588,181900558]⟩]
private theorem fg73k13:WidePrice73.allOkay73 13 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r502,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r401,fg73r457,fg73r102,fg73r507,fg73r460,fg73r405,fg73r458],[2,24027610,22043396,147368078,152632822,9987510328,41773896,14642112,14642112,230429876,187986426,29284124,20886948,42021625]⟩,⟨[fg73r502,fg73r388,fg73r398,fg73r14,fg73r389,fg73r399,fg73r403,fg73r401,fg73r457,fg73r102,fg73r460,fg73r405,fg73r480,fg73r467],[1,12013805,176964728,73684039,76316411,4993755164,20886948,101314269,101314269,115214938,202628488,104436687,187986426,25985794]⟩,⟨[fg73r502,fg73r388,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r434,fg73r457,fg73r102,fg73r507,fg73r458],[2,24027610,22043396,63820286,110858926,41773896,9987510328,41773896,6244836,12489772,-6244836,63334292,83551686,31578151]⟩,⟨[fg73r502,fg73r388,fg73r14,fg73r389,fg73r399,fg73r403,fg73r427,fg73r457,fg73r102,fg73r466,fg73r479,fg73r460,fg73r407,fg73r467],[1,12013805,24561479,76316411,4993755164,20886948,24010015,38652127,90653658,38100862,24561280,77304204,20887597,25985794]⟩,⟨[fg73r502,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r455,fg73r456,fg73r457,fg73r102,fg73r466,fg73r479,fg73r463,fg73r464],[15,658095223,292922878,74906327460,313304220,46836270,86520953,96864032,233107931,136014477,84183421,33061953,-60075775,-180207075]⟩,⟨[fg73r502,fg73r14,fg73r474,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r455,fg73r456,fg73r102,fg73r469,fg73r470,fg73r508],[6,26172999,53937580,270554083,124485145,29962530984,125321688,18734508,34700569,31429619,67630572,-186857796,24027610,140141322]⟩,⟨[fg73r502,fg73r269,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r457,fg73r102,fg73r466,fg73r479,fg73r469,fg73r470,fg73r509],[6,60187035,301983702,155914764,29962530984,125321688,18734508,170734398,2493219,124331553,65137353,293413276,24027610,220061982]⟩,⟨[fg73r502,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r454,fg73r455,fg73r456,fg73r457,fg73r102,fg73r466,fg73r479,fg73r473],[15,658095223,292922878,74906327460,313304220,46836270,120131300,86520953,96864032,233107931,136014477,84183421,33061953,60075775]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r474,fg73r399,fg73r403,fg73r454,fg73r434,fg73r457,fg73r102,fg73r405,fg73r39,fg73r475,fg73r467],[1,11021698,150000450,86672157,4993755164,20886948,12013805,185358169,-86672157,115214938,3122418,76316411,187986426,25985794]⟩,⟨[fg73r502,fg73r14,fg73r390,fg73r399,fg73r403,fg73r455,fg73r456,fg73r457,fg73r102,fg73r477,fg73r405,fg73r39,fg73r463,fg73r464],[9,362040805,182825577,44943796476,187982532,87086184,51046569,210211983,114425015,12979157,28101762,401928984,-36045465,-108124245]⟩,⟨[fg73r502,fg73r14,fg73r390,fg73r399,fg73r403,fg73r455,fg73r456,fg73r457,fg73r102,fg73r477,fg73r405,fg73r39,fg73r469,fg73r470],[9,362040805,182825577,44943796476,187982532,87086184,51046569,210211983,114425015,12979157,28101762,401928984,-4050,36041415]⟩,⟨[fg73r502,fg73r14,fg73r390,fg73r399,fg73r403,fg73r454,fg73r455,fg73r456,fg73r457,fg73r102,fg73r477,fg73r405,fg73r39,fg73r473],[9,362040805,182825577,44943796476,187982532,72078780,87086184,51046569,210211983,114425015,12979157,28101762,401928984,36045465]⟩,⟨[fg73r502,fg73r388,fg73r14,fg73r399,fg73r403,fg73r427,fg73r457,fg73r481,fg73r102,fg73r477,fg73r39,fg73r480,fg73r460,fg73r467],[15,180207075,990990107,74906327460,313304220,46836270,-46836270,313310061,1881990901,153766831,1144746165,5841,1159566954,389786910]⟩,⟨[fg73r502,fg73r388,fg73r14,fg73r399,fg73r403,fg73r401,fg73r457,fg73r102,fg73r477,fg73r39,fg73r460,fg73r483,fg73r510,fg73r467],[3,36041415,803930806,14981265492,62660844,303942807,303942807,522609542,176964728,228949233,607885464,563959278,313310061,77957382]⟩,⟨[fg73r502,fg73r388,fg73r269,fg73r14,fg73r85,fg73r390,fg73r399,fg73r403,fg73r427,fg73r434,fg73r457,fg73r476,fg73r39,fg73r458],[1,12013805,94573384,45563763,93660383,62662791,4993755164,20886948,3122418,89796572,-44898261,41775843,13653620,36676997]⟩,⟨[fg73r502,fg73r388,fg73r14,fg73r399,fg73r403,fg73r427,fg73r457,fg73r481,fg73r102,fg73r477,fg73r39,fg73r460,fg73r511,fg73r467],[9,108124245,594590300,44943796476,187982532,28103709,-28103709,187986426,1129193632,92259190,686847699,695737836,1947,233872146]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r390,fg73r399,fg73r403,fg73r427,fg73r455,fg73r457,fg73r102,fg73r407,fg73r39,fg73r463,fg73r464],[3,4036366,129043020,77957382,14981265492,62660844,17015523,29028728,70070661,33815286,7648269,150991851,-12015155,-36041415]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r390,fg73r399,fg73r403,fg73r427,fg73r455,fg73r457,fg73r102,fg73r407,fg73r39,fg73r469,fg73r470],[3,4036366,129043020,77957382,14981265492,62660844,17015523,29028728,70070661,33815286,7648269,150991851,-1350,12013805]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r390,fg73r399,fg73r403,fg73r427,fg73r454,fg73r455,fg73r457,fg73r102,fg73r407,fg73r39,fg73r473],[3,4036366,129043020,77957382,14981265492,62660844,17015523,24026260,29028728,70070661,33815286,7648269,150991851,12015155]⟩,⟨[fg73r502,fg73r85,fg73r406,fg73r390,fg73r399,fg73r403,fg73r427,fg73r454,fg73r434,fg73r435,fg73r462,fg73r457,fg73r484,fg73r458],[1,268999489,34541018,76316411,4993755164,20886948,3122418,12013805,129117617,44407765,13653620,-58551881,55429463,50330617]⟩,⟨[fg73r502,fg73r388,fg73r398,fg73r389,fg73r399,fg73r403,fg73r427,fg73r435,fg73r455,fg73r457,fg73r481,fg73r102,fg73r467,fg73r460],[1,12013805,199,76316411,4993755164,20886948,3122418,30752648,649,-3120471,20886948,84462290,25985794,77304204]⟩,⟨[fg73r502,fg73r85,fg73r406,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r435,fg73r455,fg73r457,fg73r484,fg73r463,fg73r464],[3,11078352,25985197,150991851,77957382,14981265492,62660844,9367254,18908441,36676997,85367199,15296538,-12015155,-36041415]⟩,⟨[fg73r502,fg73r85,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r435,fg73r455,fg73r457,fg73r484,fg73r469,fg73r470,fg73r489],[3,89033943,150991851,77957382,14981265492,62660844,9367254,122849229,62662194,85367199,93252129,-103942138,12013805,77955591]⟩,⟨[fg73r502,fg73r406,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r435,fg73r457,fg73r481,fg73r102,fg73r469,fg73r470,fg73r414],[9,77955591,452975553,233872146,44943796476,187982532,80075297,16919630,-80075297,58057456,6570637,-4050,36041415,51973535]⟩,⟨[fg73r502,fg73r85,fg73r406,fg73r389,fg73r390,fg73r399,fg73r403,fg73r427,fg73r454,fg73r435,fg73r455,fg73r457,fg73r484,fg73r473],[3,11078352,25985197,150991851,77957382,14981265492,62660844,9367254,24026260,18908441,36676997,85367199,15296538,12015155]⟩,⟨[fg73r502,fg73r269,fg73r406,fg73r389,fg73r390,fg73r399,fg73r403,fg73r454,fg73r434,fg73r457,fg73r73,fg73r491,fg73r405,fg73r458],[5,55108490,7552657,193595629,187986426,24968775820,104434740,60069025,174845141,-57387933,-183423671,-57387933,15612090,58057456]⟩,⟨[fg73r502,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r403,fg73r457,fg73r465,fg73r73,fg73r491,fg73r405,fg73r467,fg73r460],[1,12013805,11021698,11021897,76316411,4993755164,20886948,38652127,62662142,-135433630,38652127,3122418,25985794,77304204]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r457,fg73r465,fg73r73,fg73r491,fg73r405,fg73r463,fg73r464],[3,33065094,7079897,150991851,77957382,14981265492,62660844,12013205,58057456,-198414538,12013205,9367254,-12015155,-36041415]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r457,fg73r465,fg73r73,fg73r491,fg73r405,fg73r469,fg73r470],[3,33065094,7079897,150991851,77957382,14981265492,62660844,12013205,58057456,-198414538,12013205,9367254,-1350,12013805]⟩,⟨[fg73r502,fg73r269,fg73r14,fg73r389,fg73r390,fg73r399,fg73r403,fg73r454,fg73r457,fg73r465,fg73r73,fg73r491,fg73r405,fg73r473],[3,33065094,7079897,150991851,77957382,14981265492,62660844,24026260,12013205,58057456,-198414538,12013205,9367254,12015155]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r424,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r102,fg73r439],[1,17770572,132089452,250,96269909,17909997,17910097,10035820545,5017910448,8955224,559751,78359512,28719858]⟩,⟨[fg73r512,fg73r388,fg73r85,fg73r99,fg73r390,fg73r403,fg73r400,fg73r496,fg73r392,fg73r434,fg73r50,fg73r0,fg73r513],[1,17770572,449998296,149999449,149999549,10167909997,5017910448,132089452,8955224,559751,299998447,432087649,37324868]⟩]
private theorem fg73k14:WidePrice73.allOkay73 13 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r512,fg73r388,fg73r269,fg73r390,fg73r403,fg73r400,fg73r429,fg73r392,fg73r434,fg73r102,fg73r436,fg73r36,fg73r439],[1,17770572,132089452,100,10167910448,5017910448,132089903,8955224,559751,149999500,17909997,17910247,28719858]⟩,⟨[fg73r512,fg73r388,fg73r389,fg73r391,fg73r403,fg73r400,fg73r392,fg73r434,fg73r435,fg73r102,fg73r436,fg73r36,fg73r513],[2,35541144,200,264180206,20071641090,10035820896,17910448,1119502,1302,299998498,300000400,300002002,74650387]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r85,fg73r406,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r50,fg73r412],[1,17770572,74649736,227448341,76048989,75349713,75349813,10035820545,5017910448,8955224,559751,76049239,57439716]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r392,fg73r434,fg73r102,fg73r122,fg73r431,fg73r437],[2,35541144,299999098,300000700,200,20071641090,10035820896,17910448,1119502,299999800,300000400,35820194,75349813]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r85,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r412,fg73r155,fg73r0],[1,17770572,74649736,151399352,75349713,75349813,10035820545,5017910448,8955224,559751,57439716,76049239,76048989]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r389,fg73r403,fg73r400,fg73r392,fg73r434,fg73r102,fg73r122,fg73r412,fg73r514,fg73r36],[1,17770572,74649736,100,10035820545,5017910448,8955224,559751,149999900,74650387,57439716,75349813,150000350]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r85,fg73r406,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r155,fg73r449],[1,17770572,74649736,227448341,76048989,75349713,75349813,10035820545,5017910448,8955224,559751,76049239,57439716]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r392,fg73r434,fg73r102,fg73r442,fg73r448,fg73r437],[2,35541144,299999098,300000700,200,20071641090,10035820896,17910448,1119502,299999800,300000400,35820194,75349813]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r432,fg73r150,fg73r102,fg73r449],[2,35541144,225348461,74650437,74650637,20071641090,10035820896,17910448,1119502,76048989,500,1397252,38830443]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r392,fg73r434,fg73r73,fg73r440,fg73r446,fg73r113,fg73r155],[1,17770572,132089452,150000350,100,5017910448,8955224,559751,149999900,57439716,75349813,351,76049239]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r392,fg73r434,fg73r73,fg73r446,fg73r113,fg73r437,fg73r442],[1,17770572,132089452,150000350,100,5017910448,8955224,559751,149999900,17910097,351,28719858,96269909]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r444,fg73r431,fg73r437],[2,35541144,299999098,300000700,200,20371640890,10035820896,299999800,17910448,1119502,300000400,35820194,75349813]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r432,fg73r431,fg73r445],[2,35541144,299999098,300,200,20371640890,10035820896,299999800,17910448,1119502,300000400,35820194,74650387]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r434,fg73r432,fg73r444,fg73r102],[1,17770572,132089452,38830443,17909997,17910097,10035820545,5017910448,8955224,559751,57439716,38830193,78359512]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r392,fg73r434,fg73r444,fg73r73,fg73r446,fg73r113,fg73r437],[1,17770572,132089452,150000350,100,5017910448,8955224,559751,96269909,149999900,17910097,351,28719858]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r447,fg73r448,fg73r437],[2,35541144,299999098,300000700,200,20371640890,10035820896,299999800,17910448,1119502,300000400,35820194,75349813]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r432,fg73r448,fg73r445],[2,35541144,299999098,300,200,20371640890,10035820896,299999800,17910448,1119502,300000400,35820194,74650387]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r99,fg73r390,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r432,fg73r449],[2,35541144,225348711,500,74650187,74650387,20073039342,10035820896,1398252,17910448,1119502,76049239,38830193]⟩,⟨[fg73r512,fg73r269,fg73r14,fg73r99,fg73r390,fg73r403,fg73r400,fg73r401,fg73r454,fg73r434,fg73r457,fg73r458,fg73r515,fg73r461],[2,132088150,75001050,74999750,74999950,20071641090,10035820896,17910448,35541144,839750,17910448,349563,57090102,132090754]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r406,fg73r474,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r454,fg73r434,fg73r457,fg73r516],[10,1320894520,949260742,192537318,192539818,564179606,564180606,100358205450,50179104480,89552240,177705720,568382866,-192539818,190928671]⟩,⟨[fg73r512,fg73r269,fg73r406,fg73r389,fg73r403,fg73r400,fg73r392,fg73r454,fg73r434,fg73r517,fg73r515,fg73r36,fg73r501],[2,264178904,299999800,200,20071641090,10035820896,17910448,35541144,36660646,264180206,300000400,600000500,74650387]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r99,fg73r390,fg73r453,fg73r401,fg73r454,fg73r434,fg73r435,fg73r457,fg73r458,fg73r518,fg73r397],[2,387313634,387316004,141045010,141045210,234,17910448,35541144,840218,123134730,17910214,66394823,141045444,10035820896]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r406,fg73r474,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r457,fg73r458,fg73r463,fg73r464],[10,1320894520,949260742,192537318,192539818,564179606,564180606,100358205450,50179104480,89552240,-192539818,190928671,-568382866,-177705720]⟩,⟨[fg73r512,fg73r269,fg73r14,fg73r85,fg73r99,fg73r390,fg73r399,fg73r400,fg73r401,fg73r454,fg73r434,fg73r457,fg73r458,fg73r461],[2,170148218,17910948,76120136,94029784,94029984,10035820545,351,17910448,35541144,839750,17910448,19379597,94030686]⟩,⟨[fg73r512,fg73r269,fg73r14,fg73r85,fg73r99,fg73r390,fg73r399,fg73r400,fg73r401,fg73r454,fg73r434,fg73r457,fg73r458,fg73r476],[2,828363020,17910948,546273566,282091156,282091356,10035820545,351,17910448,35541144,565023866,-264181610,207440969,282092058]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r453,fg73r392,fg73r401,fg73r455,fg73r457,fg73r467,fg73r460,fg73r102,fg73r397],[2,35541144,170148803,17910397,200,234,117,17910331,94030101,300000400,74650387,222760894,299999566,10035820896]⟩,⟨[fg73r512,fg73r388,fg73r389,fg73r399,fg73r400,fg73r392,fg73r455,fg73r457,fg73r467,fg73r460,fg73r102,fg73r468,fg73r519,fg73r520],[12,213246864,1200,60214923270,2106,107462688,600001400,2400000794,747901519,2393278976,1799998800,985072024,599998394,599996594]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r389,fg73r399,fg73r400,fg73r392,fg73r457,fg73r467,fg73r460,fg73r102,fg73r466,fg73r479,fg73r521],[2,35541144,2238056,200,10035820545,351,17910448,111940198,74650387,222760894,149999450,38059852,150000350,76120004]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r400,fg73r392,fg73r427,fg73r457,fg73r460,fg73r102,fg73r479,fg73r485],[6,106623432,261378596,368843984,600,30107461635,1053,132790582,79059238,186519820,369681134,634420342,265579058,447902322]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r474,fg73r389,fg73r399,fg73r400,fg73r392,fg73r434,fg73r457,fg73r102,fg73r485,fg73r475],[2,35541144,264178904,300000700,114879432,200,10035820545,351,17910448,230878366,-114879432,299999800,149300774,265579058]⟩,⟨[fg73r512,fg73r388,fg73r389,fg73r399,fg73r400,fg73r401,fg73r457,fg73r467,fg73r460,fg73r102,fg73r477,fg73r485,fg73r522,fg73r479],[2,35541144,200,10035820545,351,17910448,110821170,72971845,220522838,149999450,35821796,3357084,92911424,185822146]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r467,fg73r460,fg73r102,fg73r483],[10,177705720,474621154,89553740,1000,50179102725,1755,89552240,89552240,282089952,373251935,1301866778,1499999000,282093462]⟩]
private theorem fg73k15:WidePrice73.allOkay73 13 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r512,fg73r388,fg73r14,fg73r389,fg73r399,fg73r400,fg73r401,fg73r457,fg73r467,fg73r460,fg73r102,fg73r477,fg73r480,fg73r413],[6,106623432,1500005504,600,30107461635,1053,900001200,900001200,223951161,1796643894,1200001102,300001702,1692541818,846269856]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r400,fg73r427,fg73r434,fg73r457,fg73r102,fg73r485,fg73r414,fg73r523],[2,35541144,264178904,300000700,200,10035820545,351,114879432,230878366,-114879432,299999800,149300774,132789880,265579058]⟩,⟨[fg73r512,fg73r388,fg73r14,fg73r389,fg73r399,fg73r400,fg73r401,fg73r455,fg73r457,fg73r467,fg73r460,fg73r102,fg73r480,fg73r413],[10,177705720,599998394,1000,50179102725,1755,599996894,300001702,1500002000,373251935,1794399682,1499999000,1020892818,510444654]⟩,⟨[fg73r512,fg73r388,fg73r14,fg73r389,fg73r399,fg73r400,fg73r457,fg73r467,fg73r460,fg73r102,fg73r484,fg73r524,fg73r414,fg73r525],[2,35541144,300000700,200,10035820545,351,564179304,74650387,1127239106,299999800,264178904,828358208,17910448,1356717318]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r460,fg73r102,fg73r200,fg73r39,fg73r36,fg73r488],[2,35541144,197783964,10035820545,351,17910448,17910448,33197470,167491274,299999800,149300774,200,134013550,33198172]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r389,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r460,fg73r102,fg73r200,fg73r52,fg73r488],[2,35541144,197783964,134013550,10035820545,351,17910448,17910448,33197470,167491274,299999800,149300774,134013350,33198172]⟩,⟨[fg73r512,fg73r388,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r467,fg73r460,fg73r102,fg73r486,fg73r526,fg73r39,fg73r0],[6,106623432,30107461635,1053,53731344,-40299810,188060202,223951161,668282682,761193964,138805436,94031154,600,317909182]⟩,⟨[fg73r512,fg73r388,fg73r399,fg73r400,fg73r401,fg73r434,fg73r435,fg73r467,fg73r102,fg73r480,fg73r526,fg73r39,fg73r36,fg73r487],[2,35541144,10035820545,351,17910448,1119502,1302,74650387,299998498,264180206,17910448,200,300002202,300000400]⟩,⟨[fg73r512,fg73r388,fg73r389,fg73r399,fg73r400,fg73r401,fg73r434,fg73r435,fg73r467,fg73r102,fg73r480,fg73r526,fg73r52,fg73r487],[2,35541144,300002202,10035820545,351,17910448,1119502,1302,74650387,299998498,264180206,17910448,300002002,300000400]⟩,⟨[fg73r512,fg73r388,fg73r269,fg73r14,fg73r389,fg73r399,fg73r392,fg73r457,fg73r465,fg73r467,fg73r460,fg73r73,fg73r491,fg73r113],[2,35541144,264178904,111940498,200,10035820896,17910448,111940198,188060202,74650387,222760894,-452241008,111940198,702]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r427,fg73r455,fg73r457,fg73r465,fg73r463,fg73r464],[6,755316166,461755560,223950561,223951161,60214923270,30107462688,53732844,1500,37220546,111660138,116487579,-35543846,-106623432]⟩,⟨[fg73r512,fg73r269,fg73r14,fg73r99,fg73r390,fg73r453,fg73r401,fg73r455,fg73r457,fg73r469,fg73r470,fg73r471,fg73r102,fg73r397],[2,170148608,17910714,74650187,74650387,234,17910448,19379675,76049239,49766180,11847048,74650621,1398018,10035820896]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r406,fg73r474,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r457,fg73r469,fg73r470,fg73r527],[10,1320894520,949260742,192537318,192539818,564179606,564180606,100358205450,50179104480,89552240,-192539818,-509147626,59235240,190928671]⟩,⟨[fg73r512,fg73r14,fg73r389,fg73r453,fg73r392,fg73r455,fg73r457,fg73r469,fg73r470,fg73r471,fg73r102,fg73r528,fg73r529,fg73r397],[10,599998394,1000,1170,89552240,300001702,1500002000,1675929202,59235240,1020892818,1499997830,599998064,373251935,50179104480]⟩,⟨[fg73r512,fg73r14,fg73r474,fg73r99,fg73r390,fg73r399,fg73r400,fg73r392,fg73r457,fg73r469,fg73r470,fg73r102,fg73r466,fg73r152],[6,228149217,153709625,223950561,223951161,30107461635,1053,53731344,37219046,-2702,35541144,4194756,190928671,983465383]⟩,⟨[fg73r512,fg73r14,fg73r389,fg73r399,fg73r400,fg73r392,fg73r457,fg73r469,fg73r470,fg73r471,fg73r102,fg73r528,fg73r529,fg73r408],[2,300000700,200,10035820545,351,17910448,300000400,575187202,11847048,564180606,299999800,300000400,74650387,300001702]⟩,⟨[fg73r512,fg73r14,fg73r389,fg73r399,fg73r400,fg73r392,fg73r457,fg73r469,fg73r470,fg73r471,fg73r102,fg73r529,fg73r476,fg73r508],[2,300003304,200,10035820545,351,17910448,-1302,-24816202,11847048,264181508,300001102,74650387,1302,300003004]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r406,fg73r99,fg73r390,fg73r399,fg73r400,fg73r457,fg73r469,fg73r470,fg73r522,fg73r407,fg73r527],[10,1320894520,949260742,192537318,564179606,564180606,50179102725,1755,-192539818,-509147626,59235240,192539818,89552240,190928671]⟩,⟨[fg73r512,fg73r99,fg73r390,fg73r399,fg73r400,fg73r435,fg73r457,fg73r469,fg73r470,fg73r102,fg73r522,fg73r479,fg73r407,fg73r529],[18,107464188,107465988,90322384905,3159,649253540,864173798,1505025214,106623432,107448870,649258040,1513431838,161194032,564387495]⟩,⟨[fg73r512,fg73r269,fg73r14,fg73r389,fg73r399,fg73r400,fg73r401,fg73r457,fg73r469,fg73r470,fg73r102,fg73r530,fg73r494,fg73r531],[2,131389024,300000700,200,10035820545,351,17910448,17910448,11007298,11847048,299999800,149300774,132789880,132789178]⟩,⟨[fg73r512,fg73r269,fg73r99,fg73r390,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r469,fg73r470,fg73r102,fg73r0,fg73r532],[2,197783964,74650187,74650387,10035820545,351,17910448,17910448,33197470,143797178,11847048,1398252,89937611,107848559]⟩,⟨[fg73r512,fg73r269,fg73r389,fg73r399,fg73r400,fg73r469,fg73r470,fg73r471,fg73r102,fg73r407,fg73r36,fg73r533,fg73r489],[2,149299472,200,10035820545,351,-24813598,11847048,114879432,299999800,17910448,300000700,149300774,150699626]⟩,⟨[fg73r512,fg73r269,fg73r390,fg73r399,fg73r400,fg73r401,fg73r457,fg73r469,fg73r470,fg73r102,fg73r36,fg73r533,fg73r494,fg73r534],[2,131389024,200,10035820545,351,17910448,17910448,11007298,11847048,299999000,300000300,149300374,132789880,132788978]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r406,fg73r99,fg73r390,fg73r399,fg73r400,fg73r401,fg73r457,fg73r481,fg73r469,fg73r470,fg73r535],[2,197783964,88539359,89937611,74650187,74650387,10035820545,351,17910448,17910448,33197470,143797178,11847048,107848559]⟩,⟨[fg73r512,fg73r269,fg73r14,fg73r99,fg73r390,fg73r399,fg73r392,fg73r457,fg73r469,fg73r470,fg73r73,fg73r491,fg73r113,fg73r494],[2,73250233,76049739,74650187,74650387,10035820896,17910448,76049239,127284880,11847048,1398252,76049239,702,190928671]⟩,⟨[fg73r512,fg73r269,fg73r85,fg73r474,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r454,fg73r455,fg73r457,fg73r465,fg73r473],[6,755316166,461755560,1500,223950561,223951161,60214923270,30107462688,53731344,71079586,37220546,111660138,116487579,35543846]⟩]
private theorem fg73k16:WidePrice73.allOkay73 13 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r536,fg73r474,fg73r14,fg73r99,fg73r390,fg73r399,fg73r391,fg73r403,fg73r537,fg73r394,fg73r395,fg73r396,fg73r388,fg73r538,fg73r539],[2,22991728,498,86397295,601,11949614,1202,20040725506,10000000000,40726107,103070059,-79511202,4298350,3806634,1991596]⟩,⟨[fg73r536,fg73r474,fg73r14,fg73r99,fg73r390,fg73r391,fg73r403,fg73r537,fg73r394,fg73r395,fg73r396,fg73r388,fg73r538,fg73r540,fg73r541],[2,22991728,498,86397295,601,1202,20040725506,10000000000,40726107,103070059,-79511202,4298350,3806634,11949614,1991596]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r543,fg73r14,fg73r240,fg73r99,fg73r399,fg73r403,fg73r537,fg73r394,fg73r395,fg73r544,fg73r545],[2,22991728,4298350,3806634,498,1202,86396694,11949614,20040724304,10000000000,40725506,103071862,-19878101,1991596]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r543,fg73r14,fg73r240,fg73r99,fg73r403,fg73r537,fg73r394,fg73r395,fg73r544,fg73r540,fg73r541],[2,22991728,4298350,3806634,498,1202,86396694,20040724304,10000000000,40725506,103071862,-19878101,11949614,1991596]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r543,fg73r14,fg73r240,fg73r99,fg73r399,fg73r403,fg73r537,fg73r394,fg73r395,fg73r546,fg73r541],[2,22991728,4298350,3806634,498,1202,86396694,11949614,20040724304,10000000000,40725506,103071862,19878101,1991596]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r269,fg73r14,fg73r99,fg73r390,fg73r399,fg73r429,fg73r547,fg73r548,fg73r545,fg73r549,fg73r102,fg73r550],[2,22991728,4298350,82288942,498,107178412,20781718,11949614,40726708,694435,3806634,1991596,61508426,204467864,10000000000]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r14,fg73r99,fg73r390,fg73r399,fg73r551,fg73r537,fg73r547,fg73r548,fg73r545,fg73r549,fg73r102,fg73r552],[3,34487592,6447525,747,181130972,51535931,17924421,14969454969,30545031,-4049186,5709951,2987394,215696052,225248380,103070059]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r537,fg73r419,fg73r547,fg73r548,fg73r545,fg73r549,fg73r102,fg73r247],[4,45983456,8596700,206142316,172793388,23899228,19959273292,40726708,2404,-39755601,7613268,3983192,287594736,575189472,206143724]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r85,fg73r99,fg73r399,fg73r551,fg73r537,fg73r393,fg73r415,fg73r547,fg73r548,fg73r545,fg73r549,fg73r36],[4,45983456,8596700,43239296,172793388,23899228,19959273292,40726708,206141320,206143724,11779729,7613268,3983192,81453416,206142316]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r537,fg73r393,fg73r547,fg73r548,fg73r545,fg73r102,fg73r430,fg73r122],[4,45983456,8596700,493739456,172793388,23899228,19959273292,40726708,287594736,32143083,7613268,3983192,287594736,81453416,287597140]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r547,fg73r548,fg73r545,fg73r73,fg73r446,fg73r113,fg73r416,fg73r553],[4,45983456,8596700,206144720,172793388,23899228,20000000000,32143083,7613268,3983192,575189472,143798570,81453416,287594736,225251986]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r398,fg73r14,fg73r99,fg73r399,fg73r551,fg73r547,fg73r548,fg73r545,fg73r73,fg73r113,fg73r441,fg73r554],[2,22991728,4298350,1202,103072360,86396694,11949614,10000000000,-19878101,3806634,1991596,287594736,40726708,103071862,143798570]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r543,fg73r14,fg73r99,fg73r390,fg73r403,fg73r537,fg73r393,fg73r415,fg73r419,fg73r547,fg73r540,fg73r541],[4,45983456,8596700,7613268,143795960,235139744,62346356,39918546584,20000000000,287594736,19104656,143799772,32143083,23899228,3983192]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r543,fg73r14,fg73r99,fg73r390,fg73r399,fg73r403,fg73r537,fg73r393,fg73r415,fg73r419,fg73r555,fg73r556],[4,45983456,8596700,7613268,143795960,235139744,62346356,23899228,39918546584,20000000000,287594736,19104656,143799772,32143083,3983192]⟩,⟨[fg73r557,fg73r474,fg73r14,fg73r99,fg73r390,fg73r399,fg73r391,fg73r403,fg73r537,fg73r394,fg73r395,fg73r396,fg73r388,fg73r538,fg73r539],[1,11162989,250,43386173,300,5846412,600,10020550280,5000000000,20550580,51347504,-40017146,2038613,2034089,974399]⟩,⟨[fg73r557,fg73r474,fg73r14,fg73r99,fg73r390,fg73r391,fg73r403,fg73r537,fg73r394,fg73r395,fg73r396,fg73r388,fg73r538,fg73r540,fg73r541],[1,11162989,250,43386173,300,600,10020550280,5000000000,20550580,51347504,-40017146,2038613,2034089,5846412,974399]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r543,fg73r14,fg73r240,fg73r99,fg73r399,fg73r403,fg73r537,fg73r394,fg73r395,fg73r544,fg73r545],[2,22325978,4077226,4068178,500,1200,86771746,11692824,20041099360,10000000000,41100560,102696808,-20008873,1948798]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r543,fg73r14,fg73r240,fg73r99,fg73r403,fg73r537,fg73r394,fg73r395,fg73r544,fg73r540,fg73r541],[2,22325978,4077226,4068178,500,1200,86771746,20041099360,10000000000,41100560,102696808,-20008873,11692824,1948798]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r543,fg73r14,fg73r240,fg73r99,fg73r399,fg73r403,fg73r537,fg73r394,fg73r395,fg73r546,fg73r541],[2,22325978,4077226,4068178,500,1200,86771746,11692824,20041099360,10000000000,41100560,102696808,20008873,1948798]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r269,fg73r14,fg73r99,fg73r390,fg73r399,fg73r429,fg73r547,fg73r548,fg73r545,fg73r549,fg73r102,fg73r550],[6,66977934,12231678,246491776,1500,321910286,61595048,35078472,123305280,1597225,12204534,5846394,184900328,616404016,30000000000]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r14,fg73r99,fg73r390,fg73r399,fg73r551,fg73r537,fg73r547,fg73r548,fg73r545,fg73r549,fg73r102,fg73r552],[6,66977934,12231678,1500,363012046,102696808,35078472,29938347360,61652640,-8678215,12204534,5846394,431392104,451996976,205390016]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r537,fg73r419,fg73r547,fg73r548,fg73r545,fg73r549,fg73r102,fg73r247],[2,22325978,4077226,102696108,86771746,11692824,9979449120,20550880,1200,-20008573,4068178,1948798,143797368,287594736,102696808]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r85,fg73r99,fg73r399,fg73r551,fg73r537,fg73r393,fg73r415,fg73r547,fg73r548,fg73r545,fg73r549,fg73r36],[2,22325978,4077226,20494488,86771746,11692824,9979449120,20550880,102695608,102696808,5665329,4068178,1948798,41101760,102696108]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r537,fg73r393,fg73r547,fg73r548,fg73r545,fg73r102,fg73r430,fg73r122],[2,22325978,4077226,246494676,86771746,11692824,9979449120,20550880,143797368,15940769,4068178,1948798,143797368,41101760,143798568]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r547,fg73r548,fg73r545,fg73r73,fg73r446,fg73r113,fg73r416,fg73r553],[2,22325978,4077226,102697308,86771746,11692824,10000000000,15940769,4068178,1948798,287594736,71899284,41101760,143797368,113001044]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r398,fg73r14,fg73r99,fg73r399,fg73r551,fg73r547,fg73r548,fg73r545,fg73r73,fg73r113,fg73r441,fg73r554],[2,22325978,4077226,1200,102697308,86771746,11692824,10000000000,-20008873,4068178,1948798,287594736,41101760,102696808,143798568]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r543,fg73r14,fg73r99,fg73r390,fg73r403,fg73r537,fg73r393,fg73r415,fg73r419,fg73r547,fg73r540,fg73r541],[2,22325978,4077226,4068178,71897984,117569870,30798124,19958898240,10000000000,143797368,10302436,71899884,15940769,11692824,1948798]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r543,fg73r14,fg73r99,fg73r390,fg73r399,fg73r403,fg73r537,fg73r393,fg73r415,fg73r419,fg73r555,fg73r556],[2,22325978,4077226,4068178,71897984,117569870,30798124,11692824,19958898240,10000000000,143797368,10302436,71899884,15940769,1948798]⟩]
private theorem fg73k17:WidePrice73.allOkay73 14 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r558,fg73r388,fg73r99,fg73r390,fg73r538,fg73r391,fg73r403,fg73r400,fg73r496,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r559],[2,6480644,16639994,600,3110702,701,20015202076,10005501820,500,2750910,9700357,16002966,-12851512,1139304,518444]⟩,⟨[fg73r558,fg73r388,fg73r99,fg73r390,fg73r391,fg73r403,fg73r400,fg73r496,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r560,fg73r561],[2,6480644,16639994,600,701,20015202076,10005501820,500,2750910,9700357,16002966,-12851512,1139304,3110702,518444]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r398,fg73r14,fg73r85,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r563,fg73r564],[1,3240322,569652,600,250,1201,8319697,1555351,10007601389,5002750910,1375455,4850479,8002383,-1606589,259222]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r398,fg73r14,fg73r85,fg73r99,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r563,fg73r560,fg73r561],[1,3240322,569652,600,250,1201,8319697,10007601389,5002750910,1375455,4850479,8002383,-1606589,1555351,259222]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r14,fg73r85,fg73r240,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r565,fg73r561],[1,3240322,569652,250,1,600,8319697,1555351,10007600189,5002750910,1375455,4849879,8002383,1606589,259222]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r269,fg73r14,fg73r99,fg73r538,fg73r453,fg73r429,fg73r401,fg73r411,fg73r566,fg73r564,fg73r567,fg73r102,fg73r397],[20,64806440,11393040,123816788,5000,166393940,31107020,9399664,123828788,27509100,18109436,-1174583,5184440,133228452,504690796,100055018200]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r424,fg73r99,fg73r538,fg73r399,fg73r400,fg73r392,fg73r566,fg73r564,fg73r567,fg73r553,fg73r102,fg73r568],[4,12961288,2278608,32010532,33278788,6221404,19995800862,15202778,5501820,1576277,1036888,51409048,1000,102818092,32008132]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r14,fg73r99,fg73r538,fg73r399,fg73r400,fg73r401,fg73r393,fg73r566,fg73r564,fg73r102,fg73r402,fg73r405,fg73r569],[4,12961288,2278608,83419580,33278788,6221404,19995800862,15202778,32009532,51409048,-14428739,1036888,51409044,32009532,26507712,83420980]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r398,fg73r14,fg73r99,fg73r538,fg73r399,fg73r400,fg73r566,fg73r564,fg73r567,fg73r102,fg73r407,fg73r247],[2,6480644,1139304,1200,16005266,16639394,3110702,9997900431,7601389,-3213178,518444,25705724,51409046,2750910,16004766]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r269,fg73r85,fg73r99,fg73r390,fg73r538,fg73r399,fg73r400,fg73r393,fg73r566,fg73r564,fg73r407,fg73r430],[2,6480644,1139304,3151204,22555722,29492256,12852862,3110702,9997900431,7601389,22553320,3213253,518444,2750910,22553820]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r269,fg73r14,fg73r99,fg73r390,fg73r538,fg73r399,fg73r400,fg73r401,fg73r566,fg73r564,fg73r102,fg73r409,fg73r410],[4,12961288,2278608,51409048,5502820,42114692,8835904,6221404,19995800862,15202778,5501820,16236871,1036888,67474476,72981100,39241460]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r14,fg73r99,fg73r538,fg73r399,fg73r392,fg73r566,fg73r564,fg73r553,fg73r73,fg73r446,fg73r113,fg73r416],[2,6480644,1139304,16005266,16639394,3110702,10005501820,2750910,3213253,518444,22553820,51409046,12852862,15202778,25704524]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r14,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r566,fg73r564,fg73r567,fg73r441,fg73r570,fg73r102],[1,3240322,569652,8002633,8319697,1555351,9997900431,5002750910,1375455,-1606439,259222,12852262,8002383,600,25703923]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r398,fg73r14,fg73r99,fg73r538,fg73r399,fg73r392,fg73r566,fg73r564,fg73r441,fg73r73,fg73r113,fg73r571],[1,3240322,569652,600,8002633,8319697,1555351,5002750910,1375455,-1606589,259222,8002383,25704523,7601389,12852862]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r14,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r393,fg73r415,fg73r419,fg73r566,fg73r560,fg73r561],[2,6480644,1139304,12851561,19791899,3152505,19995800862,10005501820,2750910,25704524,6547251,12853463,3213253,3110702,518444]⟩,⟨[fg73r558,fg73r388,fg73r562,fg73r14,fg73r99,fg73r390,fg73r538,fg73r403,fg73r400,fg73r392,fg73r393,fg73r415,fg73r419,fg73r572,fg73r573],[2,6480644,1139304,12851561,19791899,3152505,3110702,19995800862,10005501820,2750910,25704524,6547251,12853463,3213253,518444]⟩,⟨[fg73r574,fg73r388,fg73r99,fg73r390,fg73r538,fg73r391,fg73r403,fg73r400,fg73r496,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r559],[2,6390458,16711621,599,3067412,698,20014240482,10004715676,500,2357838,9524905,15686879,-12605742,1106720,511228]⟩,⟨[fg73r574,fg73r388,fg73r99,fg73r390,fg73r391,fg73r403,fg73r400,fg73r496,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r560,fg73r561],[2,6390458,16711621,599,698,20014240482,10004715676,500,2357838,9524905,15686879,-12605742,1106720,3067412,511228]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r398,fg73r14,fg73r85,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r563,fg73r564],[2,6390458,1106720,1198,500,2396,16711022,3067412,20014241180,10004715676,2357838,9525504,15688676,-3151735,511228]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r398,fg73r14,fg73r85,fg73r99,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r563,fg73r560,fg73r561],[2,6390458,1106720,1198,500,2396,16711022,20014241180,10004715676,2357838,9525504,15688676,-3151735,3067412,511228]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r14,fg73r240,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r565,fg73r561],[2,6390458,1106720,500,1198,16711022,3067412,20014238784,10004715676,2357838,9524306,15688676,3151735,511228]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r269,fg73r14,fg73r99,fg73r538,fg73r453,fg73r429,fg73r401,fg73r411,fg73r566,fg73r564,fg73r567,fg73r102,fg73r397],[2,6390458,1106720,12279074,500,16711022,3067412,653636,12280272,2357838,1704202,-81667,511228,12933908,49772328,10004715676]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r424,fg73r99,fg73r538,fg73r399,fg73r400,fg73r392,fg73r566,fg73r564,fg73r567,fg73r553,fg73r102,fg73r568],[2,6390458,1106720,15689176,16711022,3067412,9997595086,7120590,2357838,770559,511228,25212982,500,50425964,15687978]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r14,fg73r99,fg73r538,fg73r399,fg73r400,fg73r401,fg73r393,fg73r566,fg73r564,fg73r102,fg73r402,fg73r405,fg73r569],[1,3195229,553360,20451079,8355511,1533706,4998797543,3560295,7844338,12606491,-3536952,255614,12606491,7844338,6665419,20451428]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r398,fg73r14,fg73r99,fg73r538,fg73r399,fg73r400,fg73r566,fg73r564,fg73r567,fg73r102,fg73r407,fg73r247],[2,6390458,1106720,1198,15689176,16711022,3067412,9997595086,7120590,-3151735,511228,25214180,50425964,2357838,15688676]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r269,fg73r85,fg73r99,fg73r390,fg73r538,fg73r399,fg73r400,fg73r393,fg73r566,fg73r564,fg73r407,fg73r430],[1,3195229,553360,1540444,11067245,14659056,6303545,1533706,4998797543,3560295,11066047,1575905,255614,1178919,11066297]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r269,fg73r14,fg73r99,fg73r390,fg73r538,fg73r399,fg73r400,fg73r401,fg73r566,fg73r564,fg73r102,fg73r409,fg73r410],[12,38342748,6640320,151277892,14150028,126927808,26661676,18404472,59985570516,42723540,14147028,46938049,3067368,195909080,210070484,112108756]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r14,fg73r99,fg73r538,fg73r399,fg73r392,fg73r566,fg73r564,fg73r553,fg73r73,fg73r446,fg73r113,fg73r416],[1,3195229,553360,7844588,8355511,1533706,5002357838,1178919,1575905,255614,11066297,25212982,6303545,7120590,12606491]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r14,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r566,fg73r564,fg73r567,fg73r441,fg73r570,fg73r102],[4,12780916,2213440,31378352,33422044,6134824,39990380344,20009431352,4715676,-6302871,1022456,50425964,31377352,2396,100849532]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r398,fg73r14,fg73r99,fg73r538,fg73r399,fg73r392,fg73r566,fg73r564,fg73r441,fg73r73,fg73r113,fg73r571],[2,6390458,1106720,1198,15689176,16711022,3067412,10004715676,2357838,-3151735,511228,15688676,50425964,14241180,25214180]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r14,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r393,fg73r415,fg73r419,fg73r566,fg73r560,fg73r561],[2,6390458,1106720,12605793,19793207,3082185,19995190172,10004715676,2357838,25212982,6442121,12607689,3151810,3067412,511228]⟩,⟨[fg73r574,fg73r388,fg73r562,fg73r14,fg73r99,fg73r390,fg73r538,fg73r403,fg73r400,fg73r392,fg73r393,fg73r415,fg73r419,fg73r572,fg73r573],[2,6390458,1106720,12605793,19793207,3082185,3067412,19995190172,10004715676,2357838,25212982,6442121,12607689,3151810,511228]⟩]
private theorem fg73k18:WidePrice73.allOkay73 15 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r575,fg73r388,fg73r14,fg73r85,fg73r389,fg73r390,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r559],[1,17324501,60250815,1202,45177301,10425816,8315757,10075852390,5028294050,14147025,37132524,13294886,-14787814,3365987,1385956]⟩,⟨[fg73r575,fg73r388,fg73r14,fg73r85,fg73r389,fg73r390,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r560,fg73r561],[1,17324501,60250815,1202,45177301,10425816,10075852390,5028294050,14147025,37132524,13294886,-14787814,3365987,8315757,1385956]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r398,fg73r14,fg73r240,fg73r389,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r563,fg73r564],[2,34649002,6731974,41702062,99649998,1202,111206234,16631514,20109999112,10056588100,28294050,53412214,89144668,-17819723,2771912]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r398,fg73r14,fg73r240,fg73r389,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r563,fg73r560,fg73r561],[2,34649002,6731974,41702062,99649998,1202,111206234,20109999112,10056588100,28294050,53412214,89144668,-17819723,16631514,2771912]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r398,fg73r14,fg73r240,fg73r389,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r565,fg73r561],[2,34649002,6731974,41702062,99649998,1202,111206234,16631514,20109999112,10056588100,28294050,53412214,89144668,17819723,2771912]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r269,fg73r14,fg73r389,fg73r538,fg73r453,fg73r429,fg73r401,fg73r411,fg73r566,fg73r564,fg73r567,fg73r102,fg73r397],[10,173245010,33659870,109156416,498249990,556031170,83157570,77444948,317672736,141470250,64025302,-9680431,13859560,395117684,1348123872,50282940500]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r14,fg73r424,fg73r389,fg73r538,fg73r399,fg73r400,fg73r392,fg73r566,fg73r564,fg73r567,fg73r102,fg73r568],[1,17324501,3365987,49824999,44572334,55603117,8315757,5000793671,27500379,14147025,2233222,1385956,50427410,142556882,23720702]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r269,fg73r14,fg73r389,fg73r390,fg73r538,fg73r399,fg73r400,fg73r401,fg73r566,fg73r564,fg73r102,fg73r402,fg73r569],[12,207894012,40391844,605128920,889365524,545536168,121701236,99789084,60009524052,330004548,169764300,-88508795,16631472,1223877640,169764300,781710332]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r269,fg73r14,fg73r389,fg73r390,fg73r538,fg73r399,fg73r400,fg73r401,fg73r566,fg73r564,fg73r102,fg73r409,fg73r410],[12,207894012,40391844,605128920,889365524,545536168,121701236,99789084,60009524052,330004548,169764300,302346371,16631472,1223877640,1393656364,781710332]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r14,fg73r389,fg73r538,fg73r399,fg73r392,fg73r566,fg73r564,fg73r553,fg73r73,fg73r446,fg73r113,fg73r416],[1,17324501,3365987,94397333,55603117,8315757,5028294050,14147025,8909899,1385956,62346229,142556882,35639521,55000758,50427410]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r14,fg73r389,fg73r538,fg73r403,fg73r400,fg73r392,fg73r566,fg73r564,fg73r441,fg73r570,fg73r102,fg73r567],[2,34649002,6731974,188794666,111206234,16631514,20003174684,10056588100,28294050,-7393907,2771912,89144668,41703264,243410500,100854820]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r398,fg73r14,fg73r389,fg73r538,fg73r403,fg73r400,fg73r443,fg73r392,fg73r566,fg73r564,fg73r441,fg73r571],[2,34649002,6731974,41703264,188794666,111206234,16631514,20288288448,10056588100,285113764,28294050,-17819723,2771912,89144668,142558084]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r14,fg73r389,fg73r403,fg73r400,fg73r443,fg73r392,fg73r393,fg73r415,fg73r419,fg73r566,fg73r560,fg73r561],[1,17324501,3365987,73545701,55603117,10004572146,5028294050,2984804,14147025,50427410,44572334,26706708,8909899,8315757,1385956]⟩,⟨[fg73r575,fg73r388,fg73r562,fg73r14,fg73r389,fg73r538,fg73r403,fg73r400,fg73r443,fg73r392,fg73r393,fg73r415,fg73r419,fg73r572,fg73r573],[1,17324501,3365987,73545701,55603117,8315757,10004572146,5028294050,2984804,14147025,50427410,44572334,26706708,8909899,1385956]⟩,⟨[fg73r576,fg73r388,fg73r14,fg73r99,fg73r390,fg73r538,fg73r391,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r559],[2,41811146,498,102408333,601,20069342,1202,20112758546,10056588100,28294050,56171047,86384633,-71277690,4440088,3344884]⟩,⟨[fg73r576,fg73r388,fg73r14,fg73r99,fg73r390,fg73r391,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r396,fg73r539,fg73r434,fg73r577],[2,41811146,498,102408333,601,1202,20112758546,10056588100,28294050,56171047,86384633,-71277690,4440088,20069342,3344884]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r398,fg73r14,fg73r85,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r544,fg73r579],[2,41811146,4440088,1202,498,2404,102407732,20069342,20112759748,10056588100,28294050,56171648,86386436,-17819723,3344884]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r398,fg73r14,fg73r85,fg73r99,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r544,fg73r434,fg73r577],[2,41811146,4440088,1202,498,2404,102407732,20112759748,10056588100,28294050,56171648,86386436,-17819723,20069342,3344884]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r398,fg73r14,fg73r85,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r394,fg73r395,fg73r546,fg73r577],[2,41811146,4440088,1202,498,2404,102407732,20069342,20112759748,10056588100,28294050,56171648,86386436,17819723,3344884]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r269,fg73r14,fg73r99,fg73r538,fg73r453,fg73r429,fg73r401,fg73r411,fg73r547,fg73r579,fg73r549,fg73r102,fg73r397],[10,209055730,22200440,314908494,2490,512038660,100346710,82961412,314914504,141470250,58508838,-10369989,16724420,397875916,1342607408,50282940500]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r424,fg73r99,fg73r538,fg73r399,fg73r400,fg73r392,fg73r547,fg73r579,fg73r549,fg73r553,fg73r102,fg73r552],[4,83622292,8880176,172773868,204815464,40138684,20000416452,112759748,56588100,7554021,6689768,285113764,996,570227528,172771464]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r14,fg73r99,fg73r538,fg73r399,fg73r400,fg73r401,fg73r393,fg73r547,fg73r579,fg73r102,fg73r402,fg73r405,fg73r580],[1,20905573,2220044,114471908,51203866,10034671,5000104113,28189937,43193218,71278441,-19708166,1672442,71278441,43193218,29046193,114472260]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r398,fg73r14,fg73r99,fg73r538,fg73r399,fg73r400,fg73r547,fg73r579,fg73r549,fg73r102,fg73r407,fg73r247],[2,41811146,4440088,1202,86386934,102407732,20069342,10000208226,56379874,-17819723,3344884,142558084,285113764,28294050,86386436]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r269,fg73r85,fg73r99,fg73r390,fg73r538,fg73r399,fg73r400,fg73r393,fg73r547,fg73r579,fg73r407,fg73r430],[1,20905573,2220044,7553345,63726298,86843387,35639521,10034671,5000104113,28189937,63725096,8909899,1672442,14147025,63725345]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r269,fg73r14,fg73r99,fg73r390,fg73r538,fg73r399,fg73r400,fg73r401,fg73r547,fg73r579,fg73r102,fg73r409,fg73r410],[12,250866876,26640528,855341292,169767288,730631164,116184772,120416052,60001249356,338279244,169764300,305104603,20069304,1245943496,1415722220,792743260]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r14,fg73r99,fg73r538,fg73r399,fg73r392,fg73r547,fg73r579,fg73r553,fg73r73,fg73r446,fg73r113,fg73r416],[1,20905573,2220044,43193467,51203866,10034671,5028294050,14147025,8909899,1672442,63725345,142556882,35639521,56379874,71278441]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r14,fg73r99,fg73r538,fg73r403,fg73r400,fg73r392,fg73r547,fg73r579,fg73r549,fg73r441,fg73r570,fg73r102],[4,83622292,8880176,172773868,204815464,40138684,40000832904,20113176200,56588100,-35638845,6689768,285113764,172772872,2404,570225124]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r398,fg73r14,fg73r99,fg73r538,fg73r399,fg73r392,fg73r547,fg73r579,fg73r441,fg73r73,fg73r113,fg73r554],[2,41811146,4440088,1202,86386934,102407732,20069342,10056588100,28294050,-17819723,3344884,86386436,285113764,112759748,142558084]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r14,fg73r99,fg73r390,fg73r403,fg73r400,fg73r392,fg73r393,fg73r415,fg73r419,fg73r547,fg73r434,fg73r577],[2,41811146,4440088,71277737,117515727,15107995,20000416452,10056588100,28294050,142556882,41062451,71279643,17819798,20069342,3344884]⟩,⟨[fg73r576,fg73r388,fg73r578,fg73r14,fg73r99,fg73r390,fg73r538,fg73r403,fg73r400,fg73r392,fg73r393,fg73r415,fg73r419,fg73r555,fg73r581],[2,41811146,4440088,71277737,117515727,15107995,20069342,20000416452,10056588100,28294050,142556882,41062451,71279643,17819798,3344884]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r269,fg73r14,fg73r99,fg73r390,fg73r399,fg73r551,fg73r537,fg73r547,fg73r548,fg73r545,fg73r102,fg73r582,fg73r583],[6,68975184,12895050,431392104,1494,362261944,103071862,35848842,29938909938,61090062,104527621,11419902,5974788,450496760,450503972,225251986]⟩,⟨[fg73r584,fg73r548,fg73r585,fg73r269,fg73r406,fg73r424,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r540,fg73r581,fg73r587],[1,2149175,1903317,1856612,32142834,16196744,54978076,11779729,5974807,10044172264,5000000000,64535618,11495864,46538462,995798,32143083]⟩]
private theorem fg73k19:WidePrice73.allOkay73 15 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r584,fg73r548,fg73r585,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r540,fg73r588,fg73r577,fg73r587],[3,6447525,5709951,5569836,112625246,181130972,51535931,17924421,30051533072,15000000000,112623134,34487592,172008874,4049186,2987394,112625993]⟩,⟨[fg73r584,fg73r585,fg73r14,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r435,fg73r589,fg73r590,fg73r591,fg73r538,fg73r577],[3,5709951,53813792,181130972,51535931,17924421,30110345273,15000000000,171435335,34487592,53813045,53243112,59382881,-4049186,6447525,2987394]⟩,⟨[fg73r584,fg73r548,fg73r585,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r435,fg73r589,fg73r590,fg73r592,fg73r593,fg73r577],[2,4298350,3806634,104590436,86396694,11949614,20245349952,10000000000,286076660,22991728,1518076,35495408,5231300,103071862,19878101,1991596]⟩,⟨[fg73r584,fg73r474,fg73r240,fg73r422,fg73r99,fg73r388,fg73r391,fg73r403,fg73r537,fg73r496,fg73r594,fg73r595,fg73r596,fg73r597,fg73r598,fg73r102],[6,68975184,162576383,51535931,259190082,35848842,11138178,59877821370,30000000000,1494,-32393488,175461408,12895050,11419902,5974788,862784208]⟩,⟨[fg73r584,fg73r474,fg73r14,fg73r99,fg73r390,fg73r388,fg73r551,fg73r435,fg73r594,fg73r595,fg73r596,fg73r597,fg73r598,fg73r73,fg73r113,fg73r412],[3,34487592,107056904,181130972,51535931,17924421,15000000000,107056157,-16196744,87730704,6447525,5709951,2987394,118192223,61090062,112625993]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r269,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r595,fg73r599,fg73r539,fg73r600,fg73r102,fg73r525,fg73r601],[2,22991728,4298350,3713224,103072360,86396694,11949614,19959273292,10000000000,58487136,-19878101,3806634,1991596,287594736,143798570,103071862]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r269,fg73r85,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r595,fg73r599,fg73r539,fg73r600,fg73r602,fg73r0],[4,45983456,8596700,7426448,4808,316591958,143798570,23899228,39918546584,20000000000,116974272,32143083,7613268,3983192,225251986,225250990]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r269,fg73r99,fg73r390,fg73r388,fg73r551,fg73r537,fg73r595,fg73r599,fg73r539,fg73r600,fg73r102,fg73r36,fg73r603],[3,34487592,6447525,5569836,181130972,51535931,17924421,14969454969,30545031,87730704,-4049186,5709951,2987394,225248380,747,112625993]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r585,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r443,fg73r435,fg73r465,fg73r604,fg73r595,fg73r605,fg73r577],[2,22991728,4298350,3806634,17068992,86396694,11949614,20025329266,10000000000,66055974,17068494,51117567,10390859,100050572,19878101,1991596]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r585,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r443,fg73r435,fg73r465,fg73r604,fg73r595,fg73r577,fg73r606],[2,22991728,4298350,3806634,17068992,86396694,11949614,20025329266,10000000000,66055974,17068494,51117567,10390859,100050572,1991596,19878101]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r269,fg73r14,fg73r99,fg73r390,fg73r399,fg73r551,fg73r537,fg73r547,fg73r548,fg73r545,fg73r102,fg73r582,fg73r583],[6,66977934,12231678,431392104,1500,363012046,102696808,35078472,29938347360,61652640,104322829,12204534,5846394,451996976,452004176,226002088]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r406,fg73r424,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r540,fg73r581,fg73r587],[1,2038613,2034089,71898634,31881288,17356430,54716531,11330658,5846412,10046042568,5000000000,66593448,11162989,46053415,974399,31881538]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r540,fg73r588,fg73r577,fg73r587],[6,12231678,12204534,431391804,226000588,363012046,102696808,35078472,60102691108,30000000000,225996388,66977934,345746210,8678215,5846394,226002088]⟩,⟨[fg73r607,fg73r585,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r540,fg73r591,fg73r538,fg73r577,fg73r587],[6,12204534,431391804,226000588,363012046,102696808,35078472,60102691108,30000000000,225996388,66977934,345746210,-8678215,12231678,5846394,226002088]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r589,fg73r590,fg73r592,fg73r593,fg73r577],[2,4077226,4068178,138114830,102697308,86771746,11692824,20246492976,10000000000,287594736,22325978,35419322,5682438,102696808,20008873,1948798]⟩,⟨[fg73r607,fg73r474,fg73r14,fg73r240,fg73r99,fg73r388,fg73r391,fg73r403,fg73r537,fg73r594,fg73r595,fg73r596,fg73r597,fg73r598,fg73r102,fg73r247],[1,11162989,51348654,650,43385873,5846412,71898634,9979449120,5000000000,-40017746,28872650,2038613,2034089,974399,143797368,51348404]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r594,fg73r595,fg73r596,fg73r597,fg73r598,fg73r102,fg73r430,fg73r122],[1,11162989,71898634,51348654,43385873,5846412,9979449120,5000000000,31881538,28872650,2038613,2034089,974399,143797368,20550880,71899284]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r99,fg73r388,fg73r391,fg73r403,fg73r537,fg73r594,fg73r595,fg73r596,fg73r597,fg73r598,fg73r102,fg73r36,fg73r404],[1,11162989,51347754,43385873,5846412,20550880,9979449120,5000000000,11330658,28872650,2038613,2034089,974399,143797368,51348654,51348404]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r14,fg73r99,fg73r388,fg73r551,fg73r594,fg73r595,fg73r596,fg73r597,fg73r598,fg73r73,fg73r113,fg73r412,fg73r444],[1,11162989,51347754,51348654,43385873,5846412,5000000000,11330658,28872650,2038613,2034089,974399,143797368,20550880,20550880,51348404]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r269,fg73r85,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r595,fg73r599,fg73r539,fg73r600,fg73r602,fg73r0],[2,22325978,4077226,143797268,2400,158671030,71899284,11692824,19958898240,10000000000,57745300,15940769,4068178,1948798,113001044,113000544]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r269,fg73r99,fg73r390,fg73r388,fg73r551,fg73r537,fg73r595,fg73r599,fg73r539,fg73r600,fg73r102,fg73r36,fg73r603],[6,66977934,12231678,431391804,363012046,102696808,35078472,29938347360,61652640,173235900,-8678215,12204534,5846394,451996976,1500,226002088]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r585,fg73r269,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r443,fg73r465,fg73r604,fg73r595,fg73r605,fg73r577],[6,66977934,12231678,12204534,369796756,1500,260315238,35078472,60123067712,30000000000,246372992,154102804,30797524,296425996,60026619,5846394]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r585,fg73r269,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r443,fg73r465,fg73r604,fg73r595,fg73r577,fg73r606],[6,66977934,12231678,12204534,369796756,1500,260315238,35078472,60123067712,30000000000,246372992,154102804,30797524,296425996,5846394,60026619]⟩]
private theorem fg73k20:WidePrice73.allOkay73 15 fg73c20=true:=by decide +kernel
@[reducible] private noncomputable def fg73c21:List FQ.C:=[⟨[fg73r608,fg73r609,fg73r14,fg73r424,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r610,fg73r560,fg73r435,fg73r611,fg73r612],[1,569652,9177065,3274302,9895724,1576027,1555351,10001697525,5002750910,3797094,1375455,3240322,9926450,15603321,259222,6426506]⟩,⟨[fg73r608,fg73r609,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r610,fg73r560,fg73r435,fg73r613,fg73r611,fg73r614],[2,1139304,22185614,1902,24981492,8342098,3110702,20022859740,10005501820,9019626,2750910,6480644,12189932,9021028,957871,518444,9021528]⟩,⟨[fg73r608,fg73r609,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r560,fg73r435,fg73r588,fg73r615,fg73r612],[2,1139304,1137284,15033978,21974316,5334922,3110702,19995800862,10005501820,2750910,6480644,24218636,30069358,545717,518444,15035880]⟩,⟨[fg73r608,fg73r609,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r610,fg73r560,fg73r435,fg73r616,fg73r615,fg73r614],[2,1139304,22185614,1902,24981492,8342098,3110702,20022859740,10005501820,9019626,2750910,6480644,12189932,9021028,957871,518444,9021528]⟩,⟨[fg73r608,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r560,fg73r435,fg73r617,fg73r618,fg73r619,fg73r620,fg73r559,fg73r615],[8,141619120,82562342,12442808,79983203448,40022007280,11003640,25922576,30610316,141617120,16004766,54022812,785786,-4850329,4557216,2073776]⟩,⟨[fg73r608,fg73r609,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r610,fg73r435,fg73r618,fg73r619,fg73r592,fg73r621,fg73r615],[1,569652,25529871,8319697,1555351,10006077716,5002750910,8177285,1375455,3240322,17527238,2926562,1923917,8002383,1606589,259222]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r594,fg73r622,fg73r623,fg73r624,fg73r625],[10,32403220,156033210,2500,1201,109869178,26672208,15553510,99979004310,50027509100,13754550,-10914340,75178199,61668840,5696520,2592220]⟩,⟨[fg73r608,fg73r388,fg73r85,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r462,fg73r457,fg73r620,fg73r559,fg73r615],[6,19441932,128240420,38157391,97130090,47211908,9332106,59987402586,30016505460,8252730,39313478,93619926,55464035,-38157391,13966420,3417912,1555332]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r457,fg73r626,fg73r627],[2,6480644,1139304,22185614,1902,24981492,8342098,3110702,20022859740,10005501820,9019626,2750910,5709288,9021028,-9021528,957871,518444]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r457,fg73r628,fg73r559,fg73r629],[2,6480644,22185614,1902,24981492,8342098,3110702,20022859740,10005501820,9019626,2750910,5709288,9021028,-9021528,957871,1139304,518444]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r623,fg73r630,fg73r631,fg73r632,fg73r633,fg73r102],[2,6480644,1139304,500,21974316,5334922,3110702,19995800862,10005501820,2750910,12333768,-545717,518444,46242522,31206642,30069358]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r634,fg73r405],[1,3240322,569652,10754043,33707156,8319697,1555351,9997900431,5002750910,8002383,25704523,8002383,22171650,-1606589,259222,20855245,6626928]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r435,fg73r623,fg73r630,fg73r631,fg73r634,fg73r635,fg73r407],[1,3240322,569652,2751660,33707156,8319697,1555351,9997900431,5002750910,25704523,6166884,-1606589,259222,12852862,8002383,1375455]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r634,fg73r636],[8,25922576,4557216,604148356,191386948,124829372,12442808,79983203448,40022007280,11003640,310467052,11003640,71342352,-30806199,2073776,185640484,321472692]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r637,fg73r638],[4,12961288,2278608,64120210,43379990,10101202,6221404,39991601724,20011003640,5501820,62413284,5501820,35671176,7801961,1036888,40506758,36710864]⟩,⟨[fg73r608,fg73r388,fg73r14,fg73r99,fg73r539,fg73r453,fg73r392,fg73r401,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r639,fg73r559,fg73r615,fg73r397],[3,9720966,49962617,24959091,4666053,7601389,2047181,2079184,55484072,8674109,20500122,3507027,24804460,-4819767,1708956,777666,15008252730]⟩,⟨[fg73r608,fg73r388,fg73r85,fg73r406,fg73r99,fg73r539,fg73r399,fg73r403,fg73r453,fg73r392,fg73r560,fg73r455,fg73r457,fg73r639,fg73r559,fg73r615,fg73r640],[5,16201610,10203701,69362533,41598485,7776755,25013754550,170084404,69363783,6877275,34976014,36458566,40011915,-8032945,2848260,1296110,114475171]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r392,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r466,fg73r641,fg73r102],[2,6480644,40907600,16005266,16639394,3110702,9997900431,7601389,2750910,8002383,28338534,-3213178,1139304,518444,8002383,17703341,51409046]⟩,⟨[fg73r608,fg73r388,fg73r14,fg73r99,fg73r539,fg73r399,fg73r392,fg73r435,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r641,fg73r73,fg73r491,fg73r113],[1,3240322,44461199,8319697,1555351,5002750910,1375455,36458566,8002383,22171650,-1606589,569652,259222,20855245,-10754043,8002383,7601389]⟩,⟨[fg73r608,fg73r388,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r401,fg73r435,fg73r457,fg73r465,fg73r623,fg73r639,fg73r559,fg73r615,fg73r477,fg73r476],[12,38883864,141860789,99836364,18664212,59987402586,45608334,16505460,17168659,12607616,87318824,99217840,-19279068,6835824,3110664,54091835,3897844]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r401,fg73r435,fg73r455,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r484],[6,19441932,28660534,71264700,49918182,9332106,29993701293,22804167,8252730,154227138,43659412,93622632,49608920,-9639534,3417912,1555332,45608334]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r642,fg73r615],[3,9720966,1708956,31054046,18908571,24959091,4666053,29993701293,15008252730,4126365,18907821,3151904,9455712,14551437,24804460,4819767,777666]⟩,⟨[fg73r608,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r615,fg73r643],[3,9720966,1708956,31054046,18908571,24959091,4666053,29993701293,15008252730,4126365,18907821,3151904,9455712,14551437,24804460,777666,4819767]⟩,⟨[fg73r608,fg73r609,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r644,fg73r464,fg73r645],[3,1708956,37109905,2853,34598625,9639534,4666053,30022803717,15008252730,9700808,4126365,9700058,-9700808,4789355,-10621930,-9720966,777666]⟩,⟨[fg73r608,fg73r609,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r646,fg73r470,fg73r645],[3,1708956,37109905,2853,34598625,9639534,4666053,30022803717,15008252730,9700808,4126365,9700058,-9700808,4789355,-7381608,3240322,777666]⟩,⟨[fg73r608,fg73r609,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r647,fg73r648,fg73r645],[3,1708956,37109905,2853,34598625,9639534,4666053,30022803717,15008252730,9700808,4126365,9700058,-9700808,4789355,900964,9720966,777666]⟩,⟨[fg73r649,fg73r609,fg73r14,fg73r424,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r610,fg73r560,fg73r435,fg73r611,fg73r612],[1,553360,8661108,3221734,9896379,1540868,1533706,10001680118,5002357838,4085032,1178919,3195229,9754863,14964478,255614,6303620]⟩,⟨[fg73r649,fg73r609,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r610,fg73r560,fg73r435,fg73r613,fg73r611,fg73r614],[10,5533600,105382092,9480,124457966,40902856,15337060,100108717984,50023578380,44255708,11789190,31952290,60006606,44262688,4692753,2556140,44265188]⟩,⟨[fg73r649,fg73r609,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r560,fg73r435,fg73r588,fg73r615,fg73r612],[6,3320160,1263680,44259500,65821742,15688676,9202236,59985570516,30014147028,7073514,19171374,71416114,88523188,1610867,1533684,44265188]⟩,⟨[fg73r649,fg73r609,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r610,fg73r560,fg73r435,fg73r616,fg73r615,fg73r614],[10,5533600,105382092,9480,124457966,40902856,15337060,100108717984,50023578380,44255708,11789190,31952290,60006606,44262688,4692753,2556140,44265188]⟩,⟨[fg73r649,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r560,fg73r435,fg73r617,fg73r618,fg73r619,fg73r620,fg73r559,fg73r615],[4,69475576,41266382,6134824,39990380344,20009431352,4715676,12780916,13713512,69474576,7844338,25123020,1772326,-2381301,2213440,1022456]⟩,⟨[fg73r649,fg73r609,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r610,fg73r435,fg73r618,fg73r619,fg73r592,fg73r621,fg73r615],[2,1106720,49438882,16711022,3067412,20011866430,10004715676,16676258,2357838,6390458,33749706,5704754,3820750,15688676,3151735,511228]⟩]
private theorem fg73k21:WidePrice73.allOkay73 16 fg73c21=true:=by decide +kernel
@[reducible] private noncomputable def fg73c22:List FQ.C:=[⟨[fg73r649,fg73r388,fg73r398,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r594,fg73r622,fg73r623,fg73r624,fg73r625],[15,47928435,224467170,3750,1797,164550761,39218096,23005590,149963926290,75035367570,17683785,-16108670,110661173,90714090,8300400,3834210]⟩,⟨[fg73r649,fg73r388,fg73r85,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r462,fg73r457,fg73r620,fg73r559,fg73r615],[2,6390458,40327168,12365774,31917066,15206044,3067412,19995190172,10004715676,2357838,12636336,29928956,17563682,-12365774,4451287,1106720,511228]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r457,fg73r626,fg73r627],[10,31952290,5533600,105382092,9480,124457966,40902856,15337060,100108717984,50023578380,44255708,11789190,28054316,44262688,-44265188,4692753,2556140]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r457,fg73r628,fg73r559,fg73r629],[10,31952290,105382092,9480,124457966,40902856,15337060,100108717984,50023578380,44255708,11789190,28054316,44262688,-44265188,4692753,5533600,2556140]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r623,fg73r630,fg73r631,fg73r632,fg73r633,fg73r102],[6,19171374,3320160,1500,65821742,15688676,9202236,59985570516,30014147028,7073514,36285636,-1610867,1533684,134052056,89786868,88523188]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r634,fg73r405],[2,6390458,1106720,20405848,66115140,16711022,3067412,19995190172,10004715676,15688676,50425964,15688676,43472564,-3151735,511228,40902856,13330838]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r435,fg73r623,fg73r630,fg73r631,fg73r634,fg73r635,fg73r407],[2,6390458,1106720,4717172,66115140,16711022,3067412,19995190172,10004715676,50425964,12095212,-3151735,511228,25214180,15688676,2357838]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r634,fg73r636],[4,12780916,2213440,286784904,93281356,59859312,6134824,39990380344,20009431352,4715676,148199584,4715676,33621776,-14602879,1022456,88341672,152916260]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r637,fg73r638],[4,12780916,2213440,60490752,43670548,10248504,6134824,39990380344,20009431352,4715676,59857912,4715676,33621776,7482539,1022456,38730864,34647028]⟩,⟨[fg73r649,fg73r388,fg73r14,fg73r99,fg73r539,fg73r453,fg73r392,fg73r401,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r639,fg73r559,fg73r615,fg73r397],[42,134199618,671660780,350931462,64415652,99688260,23045714,26468884,744869656,116361580,275865364,53596832,340283860,-66186435,23241120,10735788,210099029196]⟩,⟨[fg73r649,fg73r388,fg73r85,fg73r406,fg73r99,fg73r539,fg73r399,fg73r403,fg73r453,fg73r392,fg73r560,fg73r455,fg73r457,fg73r639,fg73r559,fg73r615,fg73r640],[10,31952290,15971792,134049556,83555110,15337060,50023578380,330950268,134052056,11789190,65964428,70831812,78443380,-15758675,5533600,2556140,220476592]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r392,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r466,fg73r641,fg73r102],[2,6390458,39454460,15689176,16711022,3067412,9997595086,7120590,2357838,7844338,27783888,-3151735,1106720,511228,7844338,17369842,50425964]⟩,⟨[fg73r649,fg73r388,fg73r14,fg73r99,fg73r539,fg73r399,fg73r392,fg73r435,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r641,fg73r73,fg73r491,fg73r113],[2,6390458,86520988,16711022,3067412,10004715676,2357838,70831812,15688676,43472564,-3151735,1106720,511228,40902856,-20405848,15688676,14241180]⟩,⟨[fg73r649,fg73r388,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r401,fg73r435,fg73r457,fg73r465,fg73r623,fg73r639,fg73r559,fg73r615,fg73r477,fg73r476],[12,38342748,138567025,100266132,18404472,59985570516,42723540,14147028,21386255,12326344,83626396,97223960,-18910410,6640320,3067368,51515371,1820684]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r401,fg73r435,fg73r455,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r484],[6,19171374,23045714,72905826,50133066,9202236,29992785258,21361770,7073514,151277892,41813198,89789568,48611980,-9455205,3320160,1533684,42723540]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r642,fg73r615],[6,19171374,3320160,58978196,36973344,50133066,9202236,59985570516,30014147028,7073514,36971844,6163172,18489516,28576512,48611980,9455205,1533684]⟩,⟨[fg73r649,fg73r388,fg73r609,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r615,fg73r643],[6,19171374,3320160,58978196,36973344,50133066,9202236,59985570516,30014147028,7073514,36971844,6163172,18489516,28576512,48611980,1533684,9455205]⟩,⟨[fg73r649,fg73r609,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r644,fg73r464,fg73r645],[1,553360,11789610,948,11507246,3151735,1533706,10007120440,5002357838,3175118,1178919,3174868,-3175118,1564251,-3497859,-3195229,255614]⟩,⟨[fg73r649,fg73r609,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r646,fg73r470,fg73r645],[3,1660080,35368830,2844,34521738,9455205,4601118,30021361320,15007073514,9525354,3536757,9524604,-9525354,4692753,-7298348,3195229,766842]⟩,⟨[fg73r649,fg73r609,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r647,fg73r648,fg73r645],[1,553360,11789610,948,11507246,3151735,1533706,10007120440,5002357838,3175118,1178919,3174868,-3175118,1564251,302630,3195229,255614]⟩,⟨[fg73r650,fg73r609,fg73r14,fg73r424,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r610,fg73r560,fg73r435,fg73r611,fg73r612],[1,3365987,122690931,17773670,46670229,8932888,8315757,10008840032,5028294050,7252690,14147025,17324501,54350454,99572640,1385956,35639596]⟩,⟨[fg73r650,fg73r609,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r610,fg73r560,fg73r435,fg73r613,fg73r611,fg73r614],[10,33659870,746353504,729940722,324328418,231702752,83157570,100764028168,50282940500,249384916,141470250,173245010,329482452,249372896,26752761,13859560,249384916]⟩,⟨[fg73r650,fg73r609,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r560,fg73r435,fg73r588,fg73r615,fg73r612],[6,20195922,98673220,637472366,244474034,89144668,49894542,60009524052,30169764300,84882150,103947006,397197404,498762620,8886835,8315736,249384916]⟩,⟨[fg73r650,fg73r609,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r610,fg73r560,fg73r435,fg73r616,fg73r615,fg73r614],[10,33659870,746353504,729940722,324328418,231702752,83157570,100764028168,50282940500,249384916,141470250,173245010,329482452,249372896,26752761,13859560,249384916]⟩,⟨[fg73r650,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r560,fg73r435,fg73r617,fg73r618,fg73r620,fg73r559,fg73r615],[4,50924702,635810522,177840134,33263028,40006349368,20113176200,56588100,69298004,83684214,391938192,44572334,151399166,-13353279,13463948,5543824]⟩,⟨[fg73r650,fg73r609,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r610,fg73r435,fg73r618,fg73r619,fg73r592,fg73r621,fg73r615],[2,6731974,407495886,111206234,16631514,20069587228,10056588100,66412544,28294050,34649002,218701220,33857476,19555940,89144668,17819723,2771912]⟩,⟨[fg73r650,fg73r388,fg73r14,fg73r240,fg73r422,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r622,fg73r623,fg73r624,fg73r625],[3,51973503,448192917,37929928,22286167,166809351,24947271,30004762026,15084882150,42441075,298717920,-17773670,64476363,102759717,10097961,4157868]⟩,⟨[fg73r650,fg73r388,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r427,fg73r560,fg73r435,fg73r462,fg73r457,fg73r620,fg73r559,fg73r615],[2,34649002,579559756,55175826,166382060,16631514,20003174684,10056588100,138191788,109897738,151288998,199145280,300103774,-109897738,65371307,6731974,2771912]⟩,⟨[fg73r650,fg73r388,fg73r609,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r427,fg73r560,fg73r435,fg73r456,fg73r457,fg73r626,fg73r627],[10,173245010,33659870,728671340,979325638,92625666,83157570,100015873420,50282940500,159152414,17682164,156237442,498757812,231702752,-249384916,26752761,13859560]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r427,fg73r560,fg73r435,fg73r456,fg73r457,fg73r628,fg73r559,fg73r629],[10,173245010,728671340,979325638,92625666,83157570,100015873420,50282940500,159152414,17682164,156237442,498757812,231702752,-249384916,26752761,33659870,13859560]⟩,⟨[fg73r650,fg73r388,fg73r609,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r456,fg73r457,fg73r630,fg73r631,fg73r632,fg73r633,fg73r102],[1,17324501,3365987,49824999,11030783,8315757,10001587342,5028294050,14147025,10319095,22286167,-22286167,2233222,1385956,126279348,121858807,53412214]⟩,⟨[fg73r650,fg73r388,fg73r609,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r634,fg73r405],[2,34649002,6731974,145734268,473908430,111206234,16631514,20003174684,10056588100,89144668,285113764,89144668,246795814,-17819723,2771912,231702752,60850618]⟩]
private theorem fg73k22:WidePrice73.allOkay73 16 fg73c22=true:=by decide +kernel
@[reducible] private noncomputable def fg73c23:List FQ.C:=[⟨[fg73r650,fg73r388,fg73r609,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r435,fg73r623,fg73r630,fg73r631,fg73r634,fg73r635,fg73r407],[2,34649002,6731974,56589600,473908430,111206234,16631514,20003174684,10056588100,285113764,68506478,-17819723,2771912,142558084,89144668,28294050]⟩,⟨[fg73r650,fg73r388,fg73r609,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r634,fg73r636],[4,69298004,13463948,3093804544,386735228,609147696,33263028,40006349368,20113176200,56588100,1227441288,56588100,250189156,-157501061,5543824,829150728,1705741852]⟩,⟨[fg73r650,fg73r388,fg73r609,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r623,fg73r630,fg73r631,fg73r637,fg73r638],[4,69298004,13463948,689911408,179428226,42984242,33263028,40006349368,20113176200,56588100,398290560,56588100,250189156,49786621,5543824,262987274,255735784]⟩,⟨[fg73r650,fg73r388,fg73r14,fg73r389,fg73r539,fg73r453,fg73r392,fg73r401,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r639,fg73r559,fg73r615,fg73r397],[42,727629042,6524819602,2335330914,349261794,770010612,352952746,241222304,4960957952,778907072,1807932908,64105120,1938873566,-374214183,141371454,58210152,211188350100]⟩,⟨[fg73r650,fg73r388,fg73r269,fg73r85,fg73r389,fg73r539,fg73r399,fg73r400,fg73r392,fg73r427,fg73r560,fg73r457,fg73r465,fg73r639,fg73r559,fg73r615,fg73r640],[2,34649002,135535966,470064900,111206234,16631514,10001587342,55000758,127944048,99649998,130793518,-99649998,188794666,-17819723,6731974,2771912,334681246]⟩,⟨[fg73r650,fg73r388,fg73r14,fg73r389,fg73r539,fg73r399,fg73r400,fg73r392,fg73r401,fg73r435,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r466,fg73r641],[2,34649002,473908430,111206234,16631514,10001587342,55000758,12016516,16277534,285113764,52711101,173928680,-17819723,6731974,2771912,36433567,122402051]⟩,⟨[fg73r650,fg73r388,fg73r14,fg73r389,fg73r539,fg73r399,fg73r400,fg73r392,fg73r401,fg73r457,fg73r465,fg73r623,fg73r639,fg73r559,fg73r615,fg73r477,fg73r476],[66,1143417066,7935014302,3669805722,548839962,330052382286,1815025014,157633186,776070464,393043772,2931756964,3046801318,-588050859,222155142,91473096,1935246952,383026692]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r389,fg73r539,fg73r399,fg73r400,fg73r401,fg73r435,fg73r455,fg73r457,fg73r623,fg73r639,fg73r559,fg73r615,fg73r484],[6,103947006,352952746,579164340,333618702,49894542,30004762026,165002274,84882150,855341292,280853650,597438552,276981938,-53459169,20195922,8315736,330004548]⟩,⟨[fg73r650,fg73r388,fg73r609,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r642,fg73r615],[6,103947006,20195922,418786792,513330294,333618702,49894542,60009524052,30169764300,84882150,214380300,35731252,107193756,160240248,276981938,53459169,8315736]⟩,⟨[fg73r650,fg73r388,fg73r609,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r623,fg73r615,fg73r643],[6,103947006,20195922,418786792,513330294,333618702,49894542,60009524052,30169764300,84882150,214380300,35731252,107193756,160240248,276981938,8315736,53459169]⟩,⟨[fg73r650,fg73r609,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r456,fg73r457,fg73r465,fg73r644,fg73r464,fg73r645],[1,3365987,81769420,85447942,19978972,15301,8315757,10001587342,5028294050,14147025,35607642,17804422,-17804422,8917587,-18680106,-17324501,1385956]⟩,⟨[fg73r650,fg73r609,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r456,fg73r457,fg73r465,fg73r646,fg73r470,fg73r645],[3,10097961,245308260,256343826,59936916,45903,24947271,30004762026,15084882150,42441075,106822926,53413266,-53413266,26752761,-38715817,17324501,4157868]⟩,⟨[fg73r650,fg73r609,fg73r398,fg73r14,fg73r389,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r455,fg73r456,fg73r457,fg73r647,fg73r648,fg73r645],[2,6731974,110033318,224432008,39927342,16631514,20029835639,10056588100,8886985,28294050,133668995,8917587,35639446,-17773670,2711210,34649002,2771912]⟩,⟨[fg73r651,fg73r652,fg73r14,fg73r424,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r454,fg73r434,fg73r435,fg73r653,fg73r612],[1,2220044,20740276,20531902,58757638,7553772,10034671,10056170397,5028294050,55962171,14147025,20905573,58218011,56379623,1672442,35639596]⟩,⟨[fg73r651,fg73r652,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r454,fg73r434,fg73r435,fg73r613,fg73r653,fg73r614],[2,4440088,61779468,1906,148196636,45788904,20069342,20153351562,10056588100,50978370,28294050,41811146,75838190,50979778,5074729,3344884,50980276]⟩,⟨[fg73r651,fg73r652,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r454,fg73r434,fg73r435,fg73r588,fg73r654,fg73r612],[6,13320264,83377852,393609632,86386436,60208026,60172767166,30169764300,171517810,84882150,125433438,431435674,338277738,10265951,10034652,254901380]⟩,⟨[fg73r651,fg73r652,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r454,fg73r434,fg73r435,fg73r655,fg73r654,fg73r614],[2,4440088,61779468,1906,148196636,45788904,20069342,20153351562,10056588100,50978370,28294050,41811146,75838190,50979778,5074729,3344884,50980276]⟩,⟨[fg73r651,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r454,fg73r435,fg73r617,fg73r618,fg73r590,fg73r591,fg73r559,fg73r654],[1,86638335,65183565,12725578,10034671,10000208226,5028294050,14147025,20905573,86638086,1254121,13061181,29004342,-1920012,2220044,1672442]⟩,⟨[fg73r651,fg73r652,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r454,fg73r435,fg73r618,fg73r590,fg73r592,fg73r593,fg73r654],[2,4440088,229195466,102407732,20069342,20142721684,10056588100,142305232,28294050,41811146,142808532,26122362,30049286,86386436,17819723,3344884]⟩,⟨[fg73r651,fg73r388,fg73r398,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r594,fg73r622,fg73r460,fg73r656,fg73r657],[15,313583595,845694345,3735,1803,984020474,215962484,150520065,150003123390,75424410750,212205375,-102659510,637251647,509501310,33300660,25086630]⟩,⟨[fg73r651,fg73r388,fg73r85,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r434,fg73r435,fg73r462,fg73r457,fg73r591,fg73r559,fg73r654],[2,41811146,93173722,61276854,168789792,66382060,20069342,20000416452,10056588100,28294050,54620200,112759246,51482890,-61276854,15371307,4440088,3344884]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r434,fg73r435,fg73r457,fg73r658,fg73r659],[2,41811146,4440088,61779468,1906,148196636,45788904,20069342,20153351562,10056588100,50978370,28294050,34027044,50979778,-50980276,5074729,3344884]⟩,⟨[fg73r651,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r434,fg73r435,fg73r457,fg73r660,fg73r559,fg73r661],[2,41811146,61779468,1906,148196636,45788904,20069342,20153351562,10056588100,50978370,28294050,34027044,50979778,-50980276,5074729,4440088,3344884]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r460,fg73r599,fg73r662,fg73r482,fg73r525,fg73r102,fg73r601],[2,41811146,4440088,86386934,102407732,20069342,20000416452,10056588100,28294050,67933508,-17819723,3344884,112759246,255317330,285113764,86386436]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r99,fg73r390,fg73r539,fg73r453,fg73r401,fg73r435,fg73r457,fg73r460,fg73r599,fg73r662,fg73r525,fg73r102,fg73r36,fg73r397],[9,188150157,19980396,604353247,143518453,90312039,169139622,127323225,507416607,-41816397,222067992,-8429527,15051978,312658075,32381897,465602451,45254646450]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r457,fg73r460,fg73r599,fg73r662,fg73r525,fg73r102,fg73r36,fg73r528],[2,41811146,4440088,102407732,20069342,20000416452,10056588100,28294050,112759246,86386436,240706380,-17819723,3344884,228944520,172354518,199146180,86386436]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r401,fg73r435,fg73r457,fg73r460,fg73r599,fg73r662,fg73r483,fg73r405],[2,41811146,4440088,56590002,371500698,102407732,20069342,20000416452,10056588100,86386436,285113764,86386436,240706380,-17819723,3344884,228944520,58092386]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r435,fg73r460,fg73r599,fg73r662,fg73r483,fg73r407],[6,125433438,13320264,83383570,509797042,393609632,86386436,60208026,60001249356,30169764300,509795548,203800524,-10265951,10034652,254901380,84882150]⟩,⟨[fg73r651,fg73r388,fg73r14,fg73r99,fg73r539,fg73r453,fg73r392,fg73r401,fg73r435,fg73r455,fg73r457,fg73r465,fg73r460,fg73r663,fg73r559,fg73r654,fg73r397],[42,878034066,2579458140,2150562372,421456182,789318236,104827572,489347478,2879418440,511474274,1234452064,579663092,1849610700,-374214183,93241848,70242564,211188350100]⟩,⟨[fg73r651,fg73r388,fg73r99,fg73r539,fg73r399,fg73r400,fg73r453,fg73r392,fg73r457,fg73r465,fg73r460,fg73r663,fg73r559,fg73r654,fg73r479,fg73r506,fg73r664],[14,292678022,716854124,140485394,70001462811,394653889,3486,198058350,60430984,483839598,596396524,-124738061,31080616,23414188,60434470,910183662,879973098]⟩,⟨[fg73r651,fg73r388,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r401,fg73r435,fg73r457,fg73r460,fg73r663,fg73r559,fg73r654,fg73r466,fg73r479,fg73r480],[4,83622292,653609241,204815464,40138684,20000416452,112759748,56588100,540430143,114680486,365227988,-35639446,8880176,6689768,28295001,29797385,283611882]⟩,⟨[fg73r651,fg73r388,fg73r14,fg73r474,fg73r99,fg73r539,fg73r399,fg73r400,fg73r392,fg73r455,fg73r457,fg73r460,fg73r663,fg73r559,fg73r654,fg73r477,fg73r102],[6,125433438,217577354,84257472,307223196,60208026,30000624678,169139622,84882150,114472260,259159308,264230100,-53459169,13320264,10034652,150916666,1006257958]⟩]
private theorem fg73k23:WidePrice73.allOkay73 16 fg73c23=true:=by decide +kernel
@[reducible] private noncomputable def fg73c24:List FQ.C:=[⟨[fg73r651,fg73r388,fg73r398,fg73r14,fg73r99,fg73r539,fg73r399,fg73r400,fg73r401,fg73r435,fg73r455,fg73r457,fg73r460,fg73r663,fg73r559,fg73r654,fg73r484],[2,41811146,34942524,87888816,102407732,20069342,10000208226,56379874,28294050,285113764,94537294,199146184,88076700,-17819723,4440088,3344884,112759748]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r460,fg73r605,fg73r654],[2,41811146,4440088,62403670,60427670,102407732,20069342,20000416452,10056588100,28294050,60427172,10071596,30214788,56171648,88076700,17819723,3344884]⟩,⟨[fg73r651,fg73r388,fg73r652,fg73r398,fg73r14,fg73r99,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r455,fg73r457,fg73r465,fg73r460,fg73r654,fg73r606],[2,41811146,4440088,62403670,60427670,102407732,20069342,20000416452,10056588100,28294050,60427172,10071596,30214788,56171648,88076700,3344884,17819723]⟩,⟨[fg73r651,fg73r652,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r463,fg73r464,fg73r665],[3,6660132,112968118,2859,207070767,53459169,30104013,30169139172,15084882150,56171498,42441075,56170751,-56171498,25373645,-73159453,-62716719,5017326]⟩,⟨[fg73r651,fg73r652,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r469,fg73r470,fg73r665],[3,6660132,112968118,2859,207070767,53459169,30104013,30169139172,15084882150,56171498,42441075,56170751,-56171498,25373645,-52253880,20905573,5017326]⟩,⟨[fg73r651,fg73r652,fg73r398,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r435,fg73r457,fg73r465,fg73r596,fg73r473,fg73r665],[3,6660132,112968118,2859,207070767,53459169,30104013,30169139172,15084882150,56171498,42441075,56170751,-56171498,25373645,10442734,62716719,5017326]⟩,⟨[fg73r536,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r537,fg73r666,fg73r393,fg73r547,fg73r548,fg73r545,fg73r102,fg73r667,fg73r668,fg73r580],[4,45983456,8596700,493739456,172793388,23899228,19959273292,40726708,206143724,287594736,-91292133,7613268,3983192,287594736,206143724,206143724,493740864]⟩,⟨[fg73r584,fg73r548,fg73r585,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r586,fg73r540,fg73r613,fg73r581,fg73r671],[10,21491750,19033170,18566120,225249496,9530,678853902,246870432,59748070,100472093828,50000000000,225242456,114958640,273026932,24044711,9957980,225251986]⟩,⟨[fg73r584,fg73r548,fg73r585,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r586,fg73r540,fg73r655,fg73r577,fg73r671],[10,21491750,19033170,18566120,225249496,9530,678853902,246870432,59748070,100472093828,50000000000,225242456,114958640,273026932,24044711,9957980,225251986]⟩,⟨[fg73r584,fg73r474,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r540,fg73r594,fg73r538,fg73r578,fg73r672,fg73r600,fg73r673],[6,68975184,11139672,225250492,362261944,103071862,35848842,60103066144,30000000000,225246268,275042564,-32393488,12895050,11419902,112625993,5974788,112625993]⟩,⟨[fg73r584,fg73r474,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r540,fg73r594,fg73r674,fg73r675,fg73r539,fg73r676,fg73r673],[6,68975184,11139672,225250492,362261944,103071862,35848842,60103066144,30000000000,225246268,275042564,-32393488,112625993,12895050,11419902,5974788,112625993]⟩,⟨[fg73r584,fg73r474,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r540,fg73r594,fg73r677,fg73r675,fg73r678,fg73r679,fg73r673],[6,68975184,11139672,225250492,362261944,103071862,35848842,60103066144,30000000000,225246268,275042564,-32393488,112625993,12895050,11419902,5974788,112625993]⟩,⟨[fg73r584,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r594,fg73r680,fg73r681,fg73r682,fg73r683,fg73r673,fg73r684],[6,11139672,225250492,362261944,103071862,35848842,60103066144,30000000000,225246268,68975184,-32393488,12895050,11419902,38571888,5974788,112625993,76361465]⟩,⟨[fg73r584,fg73r269,fg73r14,fg73r99,fg73r390,fg73r388,fg73r391,fg73r403,fg73r537,fg73r594,fg73r622,fg73r681,fg73r682,fg73r683,fg73r685,fg73r686,fg73r687],[3,5568033,747,181130972,51535931,17924421,1803,29938909938,15000000000,-16196744,112624190,5709951,19285944,2987394,6447525,11684739,-34487592]⟩,⟨[fg73r584,fg73r240,fg73r422,fg73r99,fg73r388,fg73r391,fg73r403,fg73r537,fg73r496,fg73r594,fg73r681,fg73r683,fg73r685,fg73r686,fg73r688,fg73r689,fg73r102],[6,162576383,51535931,259190082,35848842,11138178,59877821370,30000000000,1494,-32393488,11419902,5974788,12895050,23369478,-15580160,22991728,862784208]⟩,⟨[fg73r584,fg73r14,fg73r99,fg73r390,fg73r388,fg73r551,fg73r435,fg73r594,fg73r681,fg73r683,fg73r685,fg73r686,fg73r688,fg73r689,fg73r73,fg73r113,fg73r412],[3,107056904,181130972,51535931,17924421,15000000000,107056157,-16196744,5709951,2987394,6447525,11684739,-7790080,11495864,118192223,61090062,112625993]⟩,⟨[fg73r584,fg73r269,fg73r14,fg73r99,fg73r390,fg73r388,fg73r391,fg73r403,fg73r537,fg73r586,fg73r594,fg73r622,fg73r681,fg73r683,fg73r685,fg73r686,fg73r690],[3,5568033,747,181130972,51535931,17924421,1803,29938909938,15000000000,15201648,-16196744,112624190,5709951,2987394,6447525,11684739,19285944]⟩,⟨[fg73r584,fg73r474,fg73r585,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r691,fg73r591,fg73r538,fg73r577],[10,114958640,19033170,18566120,225249496,9530,678853902,246870432,59748070,100472093828,50000000000,225242456,158068292,-225251986,24044711,21491750,9957980]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r585,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r691,fg73r658,fg73r676],[10,114958640,21491750,19033170,18566120,225249496,9530,678853902,246870432,59748070,100472093828,50000000000,225242456,158068292,-225251986,24044711,9957980]⟩,⟨[fg73r584,fg73r474,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r691,fg73r660,fg73r538,fg73r578,fg73r692],[10,114958640,18566120,225249496,9530,678853902,246870432,59748070,100472093828,50000000000,225242456,158068292,-225251986,24044711,21491750,19033170,9957980]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r670,fg73r691,fg73r595,fg73r599,fg73r539,fg73r600,fg73r102,fg73r525,fg73r550],[9,103462776,19342575,16709508,61087821,563756270,174971147,53773263,61090062,-61090062,141011988,-1965881,17129853,8962182,472113841,236061209,45000000000]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r269,fg73r99,fg73r388,fg73r403,fg73r537,fg73r691,fg73r595,fg73r599,fg73r539,fg73r600,fg73r102,fg73r525,fg73r36,fg73r693],[2,22991728,4298350,3713224,86396694,11949614,19959273292,10000000000,103071862,264630860,-19878101,3806634,1991596,287594736,246870432,103072360,103071862]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r269,fg73r85,fg73r99,fg73r390,fg73r388,fg73r551,fg73r537,fg73r540,fg73r691,fg73r599,fg73r539,fg73r600,fg73r36,fg73r694],[1,11495864,2149175,227108598,112627195,135460986,92262639,5974807,4989818323,10181677,196008418,-112625993,36192269,1903317,995798,249,112625993]⟩,⟨[fg73r584,fg73r474,fg73r548,fg73r14,fg73r99,fg73r388,fg73r551,fg73r435,fg73r691,fg73r595,fg73r599,fg73r539,fg73r600,fg73r73,fg73r695,fg73r113,fg73r483],[2,22991728,4298350,346229568,86396694,11949614,10000000000,243157208,103071862,264630860,-19878101,3806634,1991596,44437528,103071862,40726708,246870432]⟩,⟨[fg73r584,fg73r474,fg73r585,fg73r398,fg73r99,fg73r388,fg73r670,fg73r435,fg73r696,fg73r691,fg73r465,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r550],[6,68975184,11419902,51206976,259190082,35848842,40726708,40725214,103071862,268488878,40726708,300151716,-59634303,12895050,5974788,618425454,30000000000]⟩,⟨[fg73r584,fg73r474,fg73r585,fg73r669,fg73r99,fg73r388,fg73r551,fg73r537,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r697,fg73r506,fg73r664],[2,22991728,3806634,498,86396694,11949614,9979636646,20363354,51535682,161558500,-19878101,4298350,1991596,236058556,51536180,99359136,191621028]⟩,⟨[fg73r584,fg73r474,fg73r585,fg73r398,fg73r14,fg73r99,fg73r388,fg73r551,fg73r537,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r698,fg73r480],[2,22991728,3806634,37013484,103072360,86396694,11949614,9979636646,20363354,51535931,161558998,-19878101,4298350,1991596,287594736,51535931,92262639]⟩,⟨[fg73r584,fg73r474,fg73r585,fg73r14,fg73r669,fg73r99,fg73r388,fg73r551,fg73r537,fg73r696,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r477],[6,68975184,11419902,13775128,61090062,259190082,35848842,29938909938,61090062,123435216,309215586,300151716,-59634303,12895050,5974788,900216056,37431848]⟩,⟨[fg73r584,fg73r474,fg73r585,fg73r398,fg73r99,fg73r388,fg73r551,fg73r537,fg73r435,fg73r696,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r699],[2,22991728,3806634,17068992,86396694,11949614,9979636646,20363354,81452918,61508426,143798570,100050572,-19878101,4298350,1991596,206141818,40726708]⟩,⟨[fg73r584,fg73r474,fg73r585,fg73r14,fg73r99,fg73r388,fg73r551,fg73r435,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r73,fg73r695,fg73r113,fg73r480],[2,22991728,3806634,346229568,86396694,11949614,10000000000,243157208,103071862,264630860,-19878101,4298350,1991596,44437528,103071862,40726708,246870432]⟩,⟨[fg73r584,fg73r548,fg73r585,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r696,fg73r691,fg73r465,fg73r700,fg73r687,fg73r579],[6,12895050,11419902,11138719,96679113,378458688,119268606,35848842,60167861697,30000000000,96680607,953,-96677748,48087516,-86873084,-68975184,5974788]⟩,⟨[fg73r584,fg73r548,fg73r585,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r696,fg73r691,fg73r465,fg73r688,fg73r689,fg73r579],[6,12895050,11419902,11138719,96679113,378458688,119268606,35848842,60167861697,30000000000,96680607,953,-96677748,48087516,-63881356,22991728,5974788]⟩]
private theorem fg73k24:WidePrice73.allOkay73 16 fg73c24=true:=by decide +kernel
@[reducible] private noncomputable def fg73c25:List FQ.C:=[⟨[fg73r584,fg73r548,fg73r585,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r696,fg73r691,fg73r465,fg73r701,fg73r690,fg73r579],[6,12895050,11419902,11138719,96679113,378458688,119268606,35848842,60167861697,30000000000,96680607,953,-96677748,48087516,17897900,68975184,5974788]⟩,⟨[fg73r557,fg73r474,fg73r542,fg73r14,fg73r99,fg73r399,fg73r551,fg73r537,fg73r666,fg73r393,fg73r547,fg73r548,fg73r545,fg73r102,fg73r667,fg73r668,fg73r580],[2,22325978,4077226,246494676,86771746,11692824,9979449120,20550880,102696808,143797368,-45683075,4068178,1948798,143797368,102696808,102696808,246495376]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r586,fg73r540,fg73r613,fg73r581,fg73r671],[10,20386130,20340890,718986340,225999588,9500,680354106,246495376,58464120,100472468964,50000000000,225992588,111629890,274907566,23203323,9743990,226002088]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r586,fg73r540,fg73r435,fg73r655,fg73r577,fg73r671],[10,20386130,20340890,944985928,9500,680354106,246495376,58464120,100472468964,50000000000,225992588,111629890,274907566,225999588,23203323,9743990,226002088]⟩,⟨[fg73r607,fg73r585,fg73r269,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r586,fg73r540,fg73r435,fg73r590,fg73r591,fg73r538,fg73r577,fg73r671],[5,10170445,472489164,340176578,123247213,29232060,50236244457,25000000000,112999619,55814945,137450933,112998369,2375,11601424,10193065,4871995,112999619]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r540,fg73r594,fg73r538,fg73r578,fg73r672,fg73r600,fg73r673],[3,33488967,215695902,113000294,181506023,51348404,17539236,30051345554,15000000000,112998194,139384138,-17356430,6115839,6102267,56500522,2923197,56500522]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r540,fg73r594,fg73r674,fg73r675,fg73r539,fg73r676,fg73r673],[3,33488967,215695902,113000294,181506023,51348404,17539236,30051345554,15000000000,112998194,139384138,-17356430,56500522,6115839,6102267,2923197,56500522]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r540,fg73r594,fg73r677,fg73r675,fg73r678,fg73r679,fg73r673],[3,33488967,215695902,113000294,181506023,51348404,17539236,30051345554,15000000000,112998194,139384138,-17356430,56500522,6115839,6102267,2923197,56500522]⟩,⟨[fg73r607,fg73r269,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r443,fg73r586,fg73r435,fg73r594,fg73r680,fg73r681,fg73r682,fg73r683,fg73r673,fg73r684],[3,328696196,181506023,51348404,17539236,30051345554,15000000000,112998194,33488967,113000294,-17356430,6115839,6102267,19129017,2923197,56500522,38436022]⟩,⟨[fg73r607,fg73r269,fg73r14,fg73r99,fg73r390,fg73r388,fg73r391,fg73r403,fg73r537,fg73r594,fg73r622,fg73r681,fg73r682,fg73r683,fg73r685,fg73r686,fg73r687],[3,215694102,750,181506023,51348404,17539236,1800,29938347360,15000000000,-17356430,112999244,6102267,19129017,2923197,6115839,11948661,-33488967]⟩,⟨[fg73r607,fg73r14,fg73r240,fg73r99,fg73r388,fg73r391,fg73r403,fg73r537,fg73r594,fg73r681,fg73r683,fg73r685,fg73r686,fg73r688,fg73r689,fg73r102,fg73r247],[3,154045962,1950,130157619,17539236,215695902,29938347360,15000000000,-120053238,6102267,2923197,6115839,11948661,-7966028,11162989,431392104,154045212]⟩,⟨[fg73r607,fg73r269,fg73r14,fg73r99,fg73r388,fg73r403,fg73r537,fg73r594,fg73r681,fg73r683,fg73r685,fg73r686,fg73r688,fg73r689,fg73r102,fg73r430,fg73r122],[3,215695902,154045962,130157619,17539236,29938347360,15000000000,95644614,6102267,2923197,6115839,11948661,-7966028,11162989,431392104,61652640,215697852]⟩,⟨[fg73r607,fg73r269,fg73r99,fg73r388,fg73r391,fg73r403,fg73r537,fg73r594,fg73r681,fg73r683,fg73r685,fg73r686,fg73r688,fg73r689,fg73r102,fg73r36,fg73r404],[3,154043262,130157619,17539236,61652640,29938347360,15000000000,33991974,6102267,2923197,6115839,11948661,-7966028,11162989,431392104,154045962,154045212]⟩,⟨[fg73r607,fg73r269,fg73r14,fg73r99,fg73r388,fg73r551,fg73r594,fg73r681,fg73r683,fg73r685,fg73r686,fg73r688,fg73r689,fg73r73,fg73r113,fg73r412,fg73r444],[3,154043262,154045962,130157619,17539236,15000000000,33991974,6102267,2923197,6115839,11948661,-7966028,11162989,431392104,61652640,61652640,154045212]⟩,⟨[fg73r607,fg73r269,fg73r14,fg73r99,fg73r390,fg73r388,fg73r391,fg73r403,fg73r537,fg73r586,fg73r594,fg73r622,fg73r681,fg73r683,fg73r685,fg73r686,fg73r690],[3,215694102,750,181506023,51348404,17539236,1800,29938347360,15000000000,14359950,-17356430,112999244,6102267,2923197,6115839,11948661,19129017]⟩,⟨[fg73r607,fg73r474,fg73r585,fg73r269,fg73r85,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r540,fg73r702,fg73r691,fg73r591,fg73r538,fg73r577],[10,111629890,20340890,492984252,9500,452001676,906356194,20493288,58464120,99794491200,50000000000,163277676,226002088,-226002088,23203323,20386130,9743990]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r585,fg73r269,fg73r85,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r540,fg73r702,fg73r691,fg73r658,fg73r676],[10,111629890,20386130,20340890,492984252,9500,452001676,906356194,20493288,58464120,99794491200,50000000000,163277676,226002088,-226002088,23203323,9743990]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r85,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r540,fg73r702,fg73r691,fg73r660,fg73r538,fg73r578,fg73r692],[10,111629890,492984252,9500,452001676,906356194,20493288,58464120,99794491200,50000000000,163277676,226002088,-226002088,23203323,20386130,20340890,9743990]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r269,fg73r669,fg73r99,fg73r388,fg73r403,fg73r537,fg73r540,fg73r702,fg73r691,fg73r599,fg73r539,fg73r600,fg73r102,fg73r601],[4,44651956,8154452,236245882,133551174,276240800,23385648,39917796480,20000000000,254309056,51348654,-184899828,-14343419,8136356,3897596,369794856,236247482]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r670,fg73r691,fg73r595,fg73r599,fg73r539,fg73r600,fg73r480,fg73r102,fg73r550],[18,200933802,36695034,821677948,123300780,1130137898,349192184,105235416,123305280,-123305280,273097140,-5483765,36613602,17539182,472497464,944977828,90000000000]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r99,fg73r388,fg73r403,fg73r537,fg73r435,fg73r691,fg73r595,fg73r599,fg73r539,fg73r600,fg73r480,fg73r102,fg73r36,fg73r693],[2,22325978,4077226,86771746,11692824,19958898240,10000000000,102698108,102696808,263138916,-20008873,4068178,1948798,246495376,184896628,205395416,102696808]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r269,fg73r85,fg73r99,fg73r390,fg73r388,fg73r551,fg73r537,fg73r540,fg73r691,fg73r599,fg73r539,fg73r600,fg73r36,fg73r694],[2,22325978,4077226,595801444,226004488,271672074,184900328,11692824,9979449120,20550880,394258876,-226002088,72441291,4068178,1948798,500,226002088]⟩,⟨[fg73r607,fg73r474,fg73r548,fg73r14,fg73r99,fg73r388,fg73r551,fg73r435,fg73r691,fg73r595,fg73r599,fg73r539,fg73r600,fg73r73,fg73r695,fg73r113,fg73r483],[2,22325978,4077226,205395416,86771746,11692824,10000000000,102698108,102696808,263138916,-20008873,4068178,1948798,184896628,102696808,41101760,246495376]⟩,⟨[fg73r607,fg73r474,fg73r585,fg73r269,fg73r406,fg73r99,fg73r388,fg73r670,fg73r696,fg73r691,fg73r465,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r550],[6,66977934,12204534,328694996,41100260,260315238,35078472,41101760,102696808,266988664,41101760,296425996,-60026619,12231678,5846394,616175148,30000000000]⟩,⟨[fg73r607,fg73r474,fg73r585,fg73r669,fg73r99,fg73r388,fg73r551,fg73r537,fg73r696,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r697,fg73r468],[14,156281846,28477246,3500,607402222,81849768,69856143840,143856160,102698908,513485440,1020392348,-140062111,28540582,13641586,1807770936,205392216,493097536]⟩,⟨[fg73r607,fg73r474,fg73r585,fg73r269,fg73r14,fg73r669,fg73r99,fg73r388,fg73r551,fg73r537,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r485],[2,22325978,4068178,143797268,102697308,20550880,86771746,11692824,9979449120,20550880,-20550880,16643540,10803049,4077226,1948798,287594736,123247688]⟩,⟨[fg73r607,fg73r474,fg73r585,fg73r269,fg73r406,fg73r99,fg73r388,fg73r551,fg73r537,fg73r696,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r102,fg73r699],[6,66977934,12204534,123186196,246609060,260315238,35078472,29938347360,61652640,184900328,431395704,296425996,-60026619,12231678,5846394,616175148,123305280]⟩,⟨[fg73r607,fg73r474,fg73r585,fg73r14,fg73r99,fg73r388,fg73r551,fg73r435,fg73r691,fg73r595,fg73r663,fg73r538,fg73r577,fg73r73,fg73r695,fg73r113,fg73r480],[2,22325978,4068178,205395416,86771746,11692824,10000000000,102698108,102696808,263138916,-20008873,4077226,1948798,184896628,102696808,41101760,246495376]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r435,fg73r696,fg73r702,fg73r691,fg73r465,fg73r700,fg73r687,fg73r579],[3,6115839,6102267,264933120,239422681,10788176,17539236,29938347360,15000000000,98476136,475,49238443,-49237018,23202373,-45346953,-33488967,2923197]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r435,fg73r696,fg73r702,fg73r691,fg73r465,fg73r688,fg73r689,fg73r579],[3,6115839,6102267,264933120,239422681,10788176,17539236,29938347360,15000000000,98476136,475,49238443,-49237018,23202373,-34183964,11162989,2923197]⟩,⟨[fg73r607,fg73r548,fg73r585,fg73r269,fg73r406,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r696,fg73r702,fg73r691,fg73r465,fg73r701,fg73r690,fg73r579],[3,6115839,6102267,166456984,98476136,239422681,10788176,17539236,29938347360,15000000000,475,49238443,-49237018,23202373,11857986,33488967,2923197]⟩]
private theorem fg73k25:WidePrice73.allOkay73 16 fg73c25=true:=by decide +kernel
@[reducible] private noncomputable def fg73c26:List FQ.C:=[⟨[fg73r608,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r594,fg73r559,fg73r703,fg73r631,fg73r704],[1,3240322,11092807,951,12490746,4171049,1555351,10011429870,5002750910,4509813,1375455,2854644,4510514,1915742,569652,1127691,259222,1127691]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r559,fg73r703,fg73r631,fg73r705],[1,3240322,568642,7516989,10987158,2667461,1555351,9997900431,5002750910,1375455,8868996,15034679,-1091434,569652,3758970,259222,3758970]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r594,fg73r706,fg73r707,fg73r627,fg73r704],[1,3240322,11092807,951,12490746,4171049,1555351,10011429870,5002750910,4509813,1375455,2854644,4510514,1915742,1127691,569652,259222,1127691]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r706,fg73r707,fg73r627,fg73r705],[1,3240322,568642,7516989,10987158,2667461,1555351,9997900431,5002750910,1375455,8868996,15034679,-1091434,3758970,569652,259222,3758970]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r594,fg73r708,fg73r707,fg73r709,fg73r704],[1,3240322,11092807,951,12490746,4171049,1555351,10011429870,5002750910,4509813,1375455,2854644,4510514,1915742,1127691,569652,259222,1127691]⟩,⟨[fg73r608,fg73r388,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r708,fg73r707,fg73r709,fg73r705],[1,3240322,568642,7516989,10987158,2667461,1555351,9997900431,5002750910,1375455,8868996,15034679,-1091434,3758970,569652,259222,3758970]⟩,⟨[fg73r608,fg73r398,fg73r14,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r435,fg73r594,fg73r622,fg73r710,fg73r711,fg73r712,fg73r704],[3,20699262,13054299,13057152,37313858,12354767,4666053,29993701293,15008252730,4126365,9720966,26110701,5430466,791900,1708956,17334618,777666,3264288]⟩,⟨[fg73r608,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r622,fg73r710,fg73r711,fg73r712,fg73r705,fg73r464],[1,11252138,2175241,10987158,2667461,1555351,9997900431,5002750910,1375455,4351183,-1091434,5341748,569652,1425822,259222,1088096,-3240322]⟩,⟨[fg73r608,fg73r14,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r710,fg73r712,fg73r705,fg73r646,fg73r470,fg73r713],[3,24256893,1705926,32961474,8002383,4666053,29993701293,15008252730,4126365,46809963,-3274302,1708956,777666,11276910,-1037144,3240322,8012622]⟩,⟨[fg73r608,fg73r398,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r594,fg73r622,fg73r712,fg73r646,fg73r470,fg73r714,fg73r715],[30,468099630,7500,3603,329607534,80016624,46660530,299937012930,150082527300,41263650,-32743020,225534597,7776660,-10371440,32403220,17089560,15553320]⟩,⟨[fg73r608,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r435,fg73r594,fg73r622,fg73r710,fg73r712,fg73r705,fg73r648],[1,11252138,2175241,10987158,2667461,1555351,9997900431,5002750910,1375455,1814500,4351183,-1091434,5341748,569652,259222,1088096,1425822]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r594,fg73r559,fg73r703,fg73r631,fg73r704],[10,31952290,105382092,9480,124457966,40902856,15337060,100108717984,50023578380,44255708,11789190,28054316,44262688,18771012,5533600,11066297,2556140,11066297]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r559,fg73r703,fg73r631,fg73r705],[3,9585687,631840,22129750,32910871,7844338,4601118,29992785258,15007073514,3536757,26122370,44261594,-3221734,1660080,11066297,766842,11066297]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r594,fg73r706,fg73r707,fg73r627,fg73r704],[10,31952290,105382092,9480,124457966,40902856,15337060,100108717984,50023578380,44255708,11789190,28054316,44262688,18771012,11066297,5533600,2556140,11066297]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r706,fg73r707,fg73r627,fg73r705],[3,9585687,631840,22129750,32910871,7844338,4601118,29992785258,15007073514,3536757,26122370,44261594,-3221734,11066297,1660080,766842,11066297]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r560,fg73r435,fg73r594,fg73r708,fg73r707,fg73r709,fg73r704],[10,31952290,105382092,9480,124457966,40902856,15337060,100108717984,50023578380,44255708,11789190,28054316,44262688,18771012,11066297,5533600,2556140,11066297]⟩,⟨[fg73r649,fg73r388,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r708,fg73r707,fg73r709,fg73r705],[3,9585687,631840,22129750,32910871,7844338,4601118,29992785258,15007073514,3536757,26122370,44261594,-3221734,11066297,1660080,766842,11066297]⟩,⟨[fg73r649,fg73r398,fg73r14,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r435,fg73r594,fg73r622,fg73r710,fg73r711,fg73r712,fg73r704],[1,6448972,4257404,4258352,12389741,4034230,1533706,9997595086,5002357838,1178919,3195229,8515506,1764990,280278,553360,5664327,255614,1064588]⟩,⟨[fg73r649,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r622,fg73r710,fg73r711,fg73r712,fg73r705,fg73r464],[15,192533280,16060986,132432383,7099718,23005590,149963926290,75035367570,17683785,224467170,-16108670,62664344,8300400,21089625,3834210,15968820,-47928435]⟩,⟨[fg73r649,fg73r14,fg73r85,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r710,fg73r712,fg73r705,fg73r646,fg73r470,fg73r713],[3,22761590,631840,32910871,7844338,4601118,29992785258,15007073514,3536757,44893434,-3221734,1660080,766842,11066297,-1022696,3195229,7872533]⟩,⟨[fg73r649,fg73r398,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r594,fg73r622,fg73r712,fg73r646,fg73r470,fg73r714,fg73r715],[15,224467170,3750,1797,164550761,39218096,23005590,149963926290,75035367570,17683785,-16108670,110661173,3834210,-5113480,15976145,8300400,7668420]⟩,⟨[fg73r649,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r435,fg73r594,fg73r622,fg73r710,fg73r712,fg73r705,fg73r648],[15,192533280,16060986,132432383,7099718,23005590,149963926290,75035367570,17683785,26838810,224467170,-16108670,62664344,8300400,3834210,15968820,21089625]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r474,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r559,fg73r703,fg73r631,fg73r704],[10,173245010,496968588,979325638,249384916,324328418,231702752,83157570,100015873420,50282940500,141470250,156237442,498757812,107011044,33659870,62346229,13859560,62346229]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r559,fg73r703,fg73r631,fg73r705],[3,51973503,49336610,318736183,122237017,44572334,24947271,30004762026,15084882150,42441075,146625199,249381310,-17773670,10097961,62346229,4157868,62346229]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r474,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r706,fg73r707,fg73r627,fg73r704],[10,173245010,496968588,979325638,249384916,324328418,231702752,83157570,100015873420,50282940500,141470250,156237442,498757812,107011044,62346229,33659870,13859560,62346229]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r706,fg73r707,fg73r627,fg73r705],[3,51973503,49336610,318736183,122237017,44572334,24947271,30004762026,15084882150,42441075,146625199,249381310,-17773670,62346229,10097961,4157868,62346229]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r474,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r708,fg73r707,fg73r709,fg73r704],[10,173245010,496968588,979325638,249384916,324328418,231702752,83157570,100015873420,50282940500,141470250,156237442,498757812,107011044,62346229,33659870,13859560,62346229]⟩,⟨[fg73r650,fg73r388,fg73r398,fg73r14,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r560,fg73r435,fg73r594,fg73r708,fg73r707,fg73r709,fg73r705],[3,51973503,49336610,318736183,122237017,44572334,24947271,30004762026,15084882150,42441075,146625199,249381310,-17773670,62346229,10097961,4157868,62346229]⟩,⟨[fg73r650,fg73r398,fg73r14,fg73r474,fg73r422,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r435,fg73r716,fg73r710,fg73r711,fg73r712,fg73r704],[1,44022390,97353724,24551596,644826,39073046,16530071,8315757,10001587342,5028294050,14147025,17324501,55550250,5221587,3365987,32174454,1385956,6137899]⟩,⟨[fg73r650,fg73r398,fg73r14,fg73r422,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r622,fg73r710,fg73r711,fg73r712,fg73r705,fg73r464],[3,2205068,409160455,22286167,166809351,24947271,30004762026,15084882150,42441075,296512852,-17773670,65578897,10097961,22868574,4157868,18413697,-51973503]⟩,⟨[fg73r650,fg73r85,fg73r99,fg73r389,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r710,fg73r712,fg73r705,fg73r646,fg73r470,fg73r713],[3,49336610,368072793,490309810,44572334,24947271,30004762026,15084882150,42441075,298717920,-17773670,10097961,4157868,62346229,-5544073,17324501,43932532]⟩,⟨[fg73r650,fg73r14,fg73r240,fg73r422,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r435,fg73r594,fg73r622,fg73r712,fg73r646,fg73r470,fg73r714,fg73r715],[3,448192917,37929928,22286167,166809351,24947271,30004762026,15084882150,42441075,298717920,-17773670,64476363,4157868,-5544073,17324501,10097961,8315736]⟩]
private theorem fg73k26:WidePrice73.allOkay73 17 fg73c26=true:=by decide +kernel
@[reducible] private noncomputable def fg73c27:List FQ.C:=[⟨[fg73r650,fg73r14,fg73r240,fg73r422,fg73r389,fg73r539,fg73r403,fg73r400,fg73r392,fg73r610,fg73r435,fg73r594,fg73r622,fg73r710,fg73r712,fg73r705,fg73r648],[3,411365523,1102534,22286167,166809351,24947271,30004762026,15084882150,42441075,29104929,298717920,-17773670,64476363,10097961,4157868,18413697,22868574]⟩,⟨[fg73r651,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r434,fg73r435,fg73r594,fg73r559,fg73r717,fg73r662,fg73r704],[2,41811146,61779468,1906,148196636,45788904,20069342,20153351562,10056588100,50978370,28294050,34027044,50979778,20298916,4440088,12745069,3344884,12745069]⟩,⟨[fg73r651,fg73r388,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r435,fg73r594,fg73r559,fg73r717,fg73r662,fg73r705],[3,62716719,41688926,196804816,43193218,30104013,30086383583,15084882150,85758905,42441075,153001118,169138869,-20531902,6660132,63725345,5017326,63725345]⟩,⟨[fg73r651,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r434,fg73r435,fg73r594,fg73r718,fg73r719,fg73r659,fg73r704],[2,41811146,61779468,1906,148196636,45788904,20069342,20153351562,10056588100,50978370,28294050,34027044,50979778,20298916,12745069,4440088,3344884,12745069]⟩,⟨[fg73r651,fg73r388,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r435,fg73r594,fg73r718,fg73r719,fg73r659,fg73r705],[3,62716719,41688926,196804816,43193218,30104013,30086383583,15084882150,85758905,42441075,153001118,169138869,-20531902,63725345,6660132,5017326,63725345]⟩,⟨[fg73r651,fg73r388,fg73r398,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r453,fg73r392,fg73r434,fg73r435,fg73r594,fg73r720,fg73r719,fg73r721,fg73r704],[2,41811146,61779468,1906,148196636,45788904,20069342,20153351562,10056588100,50978370,28294050,34027044,50979778,20298916,12745069,4440088,3344884,12745069]⟩,⟨[fg73r651,fg73r388,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r434,fg73r435,fg73r594,fg73r720,fg73r719,fg73r721,fg73r705],[3,62716719,41688926,196804816,43193218,30104013,30086383583,15084882150,85758905,42441075,153001118,169138869,-20531902,63725345,6660132,5017326,63725345]⟩,⟨[fg73r651,fg73r398,fg73r14,fg73r474,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r454,fg73r435,fg73r716,fg73r622,fg73r722,fg73r675,fg73r723,fg73r704],[3,35584203,66776277,66779136,207070767,53459169,30104013,30000624678,15084882150,42441075,62716719,133554666,11993761,16152130,6660132,94374729,5017326,16694784]⟩,⟨[fg73r651,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r443,fg73r392,fg73r454,fg73r435,fg73r594,fg73r722,fg73r675,fg73r723,fg73r705,fg73r724],[3,41688926,196804816,43193218,30104013,30086383583,15084882150,85758905,42441075,62716719,169138869,-20531902,6660132,27595593,5017326,63725345,47030561]⟩,⟨[fg73r651,fg73r398,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r594,fg73r622,fg73r675,fg73r723,fg73r714,fg73r715,fg73r464],[15,845694345,3735,1803,984020474,215962484,150520065,150003123390,75424410750,212205375,-102659510,637251647,137977965,25086630,33300660,50173260,-313583595]⟩,⟨[fg73r651,fg73r398,fg73r14,fg73r422,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r594,fg73r622,fg73r723,fg73r714,fg73r715,fg73r469,fg73r470],[15,845694345,3735,1803,984020474,215962484,150520065,150003123390,75424410750,212205375,-102659510,637251647,25086630,33300660,50173260,-33450100,104527865]⟩,⟨[fg73r651,fg73r398,fg73r14,fg73r99,fg73r390,fg73r539,fg73r403,fg73r400,fg73r392,fg73r454,fg73r435,fg73r594,fg73r622,fg73r723,fg73r705,fg73r714,fg73r473],[3,129003867,20066445,196804816,43193218,30104013,30000624678,15084882150,42441075,35121126,40135002,-20531902,107381386,5017326,10034652,6660132,27595593]⟩,⟨[fg73r584,fg73r474,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r716,fg73r538,fg73r578,fg73r717,fg73r600,fg73r725],[20,229917280,37132240,450498992,19060,1261528960,397562020,119496140,200944187656,100000000000,450484912,316136584,96178844,42983500,38066340,112625993,19915960,112625993]⟩,⟨[fg73r584,fg73r474,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r716,fg73r718,fg73r675,fg73r539,fg73r676,fg73r725],[20,229917280,37132240,450498992,19060,1261528960,397562020,119496140,200944187656,100000000000,450484912,316136584,96178844,112625993,42983500,38066340,19915960,112625993]⟩,⟨[fg73r584,fg73r474,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r716,fg73r720,fg73r675,fg73r678,fg73r679,fg73r725],[20,229917280,37132240,450498992,19060,1261528960,397562020,119496140,200944187656,100000000000,450484912,316136584,96178844,112625993,42983500,38066340,19915960,112625993]⟩,⟨[fg73r584,fg73r269,fg73r406,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r586,fg73r594,fg73r578,fg73r726,fg73r727,fg73r682,fg73r728,fg73r725],[20,37132240,450498992,19060,1357707804,493740864,119496140,200944187656,100000000000,450484912,229917280,192357688,8255767,42983500,29810573,546053864,19915960,112625993]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r435,fg73r716,fg73r538,fg73r578,fg73r717,fg73r600,fg73r725],[5,55814945,472492964,4750,316973730,100044365,29232060,50236234482,25000000000,112996294,81638838,112999794,23203323,10193065,10170445,28250261,4871995,28250261]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r435,fg73r716,fg73r718,fg73r675,fg73r539,fg73r676,fg73r725],[5,55814945,472492964,4750,316973730,100044365,29232060,50236234482,25000000000,112996294,81638838,112999794,23203323,28250261,10193065,10170445,4871995,28250261]⟩,⟨[fg73r607,fg73r474,fg73r269,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r540,fg73r435,fg73r716,fg73r720,fg73r675,fg73r678,fg73r679,fg73r725],[5,55814945,472492964,4750,316973730,100044365,29232060,50236234482,25000000000,112996294,81638838,112999794,23203323,28250261,10193065,10170445,4871995,28250261]⟩,⟨[fg73r607,fg73r269,fg73r669,fg73r99,fg73r390,fg73r388,fg73r403,fg73r537,fg73r670,fg73r586,fg73r435,fg73r594,fg73r578,fg73r726,fg73r727,fg73r682,fg73r728,fg73r725],[5,472492964,4750,340177053,123247688,29232060,50236234482,25000000000,112996294,55814945,112999794,46406646,1857239,10193065,8313206,137453783,4871995,28250261]⟩]
private theorem fg73k27:WidePrice73.allOkay73 17 fg73c27=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70E64u773:EvenRules53 64 ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 0 ζ h.q.hc h.q.hv.1 h.bi h.so re yn ez ezr erz d0x0 d1x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 3 ζ h.q.hc h.bi h.pay.pole.1 un ay ez ezr erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 4 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 un ezr d0x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 8 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 8 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 8 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 8 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 8 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so re un ut yn hg ie d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 1 ζ h.q.hc h.q.hi h.so re un ut yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 2 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg d2x0 d3x0
    ·exact False.elim (WidePrice73.f5 fg73k4 1 h.q.hv.1 h.q.hv.2 hw d0x0 d2x0)
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 un uk yn hg d1x0 d5x0
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x2 d1x3 d4x0 d5x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f4 fg73k3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact False.elim (WidePrice73.f5 fg73k4 2 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 3 h.q.hv.2 hw d2x0 d3x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 16 ζ h.q.hc h.q.hv.2 h.bi h.so un ut uv yn hg ie hw d5x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 17 ζ h.q.hv.2 h.bi h.so av yn cm hg ie lm la high.eq d0x0 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 r (51) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 18 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut yn cm hg ie la high.eq d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 h.q.he.2 d3x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 19 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 20 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d2x0 d4x0 d4x1
      ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0)
      ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0)
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0)
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 21 ζ h.q.hc h.q.hi h.pay.pole.1 ut yn lm high.eq high.w2 d0x0 d1x1 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 22 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x1 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 23 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn la high.eq d0x0 d1x1 d3x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f6 fg73k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d3x0 d4x0)
      ·rcases step53 r (128) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 24 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d3x0 d3x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 25 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay high.eq d0x0 d1x1 d3x0 d3x1 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 26 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm la high.eq d0x0 d1x1 d3x1
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k8 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d1x2 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 27 ζ h.q.he.2 h.q.hi h.q.ha h.pay.pole.1 ut yn cm hg high.eq d0x0 d2x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d5x0)
       ·exact False.elim (WidePrice73.f7 fg73k6 0 h.q.he.2 lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d1x2 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 29 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d2x0 d3x0 d4x0 d5x2 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d5x1 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f6 fg73k5 2 h.q.he.2 hg lm d0x0 d1x1 d5x1 d7x0)
         ·rcases step53 k (43) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq d1x1 d1x2 d8x0 d9x0)
           ·exact False.elim (WidePrice73.f7 fg73k6 1 h.q.hv.1 h.q.hv.2 high.w5 d1x1 d4x0 d7x0 d8x0 d9x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 2 h.q.he.2 h.q.hi h.b0 h.so ay d1x2 d3x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 30 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d2x0 d4x0 d7x0 d9x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f4 fg73k3 1 h.q.he.2 d3x0 d8x0 d10x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 31 ζ h.q.hc h.q.hi h.pay.pole.1 ut ya high.eq high.w5 d0x0 d2x0 d4x0 d9x0 d10x0 d11x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d1x2 d2x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 0 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x1 d2x0 d4x0 d10x0 d11x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 1 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 2 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 3 ζ h.q.hi h.so h.pay.pole.1 ut yn cm lm la high.eq d0x0 d1x1 d2x0 d4x1
    ·exact False.elim (WidePrice73.f4 fg73k3 2 h.q.he.2 h.bi d0x0 d1x1 d2x0)
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 4 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d1x1 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d2x0 d5x0)
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d5x0 d6x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f9 fg73k8 3 h.q.hv.1 ay ie lm high.eq d3x0 d4x0 d5x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 5 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d4x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 6 ζ h.q.hc h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x0 d3x0 d4x0 d7x0 d8x0
          ·rcases step53 w (88) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 7 ζ h.q.hc h.bi h.pay.pole.1 ut hg d0x0 d1x2 d3x0 d5x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 8 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d4x0 d6x0 d8x0 d9x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d4x0 d4x1
      ·rcases step53 w (257) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 10 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
       ·rcases step53 r (129) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 11 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d0x0 d4x0 d4x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d0x0 d2x0 d4x1
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 4 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d1x1 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d2x0 d5x0)
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d5x0 d6x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f9 fg73k8 3 h.q.hv.1 ay ie lm high.eq d3x0 d4x0 d5x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 5 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d4x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 6 ζ h.q.hc h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x0 d3x0 d4x0 d7x0 d8x0
          ·rcases step53 w (88) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 7 ζ h.q.hc h.bi h.pay.pole.1 ut hg d0x0 d1x2 d3x0 d5x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 8 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d4x0 d6x0 d8x0 d9x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d4x0 d4x1
      ·rcases step53 w (257) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 10 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
       ·rcases step53 r (129) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 11 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d0x0 d4x0 d4x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d0x0 d2x0 d4x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 14 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm high.eq d0x0 d0x1 d0x5 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 16 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f7 fg73k6 5 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 17 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1

theorem certJoin70E64u774:EvenRules53 64 ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases cost with d1x0|d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 12 ζ h.q.hc h.q.hs h.b0 h.bi h.so h.oddLimit un ut erz d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.oddLimit un ut erz d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so h.oddLimit un ut d0x0 d1x0
  ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
   rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un kz d0x0 ve vr vw d1x0
   ·exact False.elim (WidePrice73.f2 fg73k1 2 ya d0x1 d1x0)
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 19 ζ h.q.hc h.bi h.so h.oddLimit re un ut ue hg hw d0x0 d1x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.oddLimit un ut hg hw d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hg hw d0x0 d2x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (-1) with d4x0|d4x0
      ·rcases step53 k (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x2 d0x3 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x2 d1x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f4 fg73k3 0 h.q.he.2 d0x3 d3x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 24 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un hg ie d0x0 d1x0 d2x0 d5x0
     ·exact False.elim (WidePrice73.f5 fg73k4 4 h.q.hv.2 hw d0x0 d2x0 d3x0)
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 26 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un hg hw d0x0 d1x0 d3x0 d4x0
     ·rcases step53 k (3) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x3 d1x0 d2x0 d5x0
       ·exact False.elim (WidePrice73.f5 fg73k4 5 h.q.hv.2 hw d0x0 d4x0 d5x0)
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un hg hw d0x0 d1x0 d5x0 d6x0
       ·rcases step53 k (4) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x3 d1x0 d4x0 d7x0
         ·exact False.elim (WidePrice73.f5 fg73k4 6 h.q.hv.2 hw d0x0 d6x0 d7x0)
        ·rcases splitGap53 h.q.hp (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 31 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg hw d0x0 d1x0 d6x0 d7x0
         ·rcases step53 k (5) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 0 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un hg ie d0x0 d0x3 d1x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un hg hw d0x0 d1x0 d8x0
   ·exact False.elim (WidePrice73.f2 fg73k1 2 ya d0x1 d1x0)
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 2 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut cm hg la high.eq d1x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ut ay high.eq d0x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 4 ζ h.q.hv.1 h.q.hv.2 h.so un ut ie la hw high.eq d1x0 d2x0 d4x0 d4x1
      ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d4x0)
      ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d4x0)
    ·rcases step53 r (52) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 5 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d1x0 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 6 ζ h.q.he.2 h.q.hi h.bi h.so un ut cm hg d0x0 d1x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 7 ζ h.q.he.2 h.q.hi h.bi h.so un ut ya cm hg high.eq d0x0 d1x0 d4x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 8 ζ h.q.hc h.q.he.1 h.bi un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 11 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 11 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 13 ζ h.q.hi h.bi h.so un ut ya lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 14 ζ h.q.hi h.bi h.so un ut ya lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 15 ζ h.q.hi h.bi h.so un ut ya cm lm la high.eq high.w2 d0x0 d2x1
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 w (76) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (1) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 7 hg hw high.eq d0x1 d0x3 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 16 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg high.eq d0x0 d0x1 d1x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact False.elim (WidePrice73.f5 fg73k4 8 high.eq d0x1 d0x3 d2x0 d3x0 d4x0)
      ·exact False.elim (WidePrice73.f5 fg73k4 9 hw high.eq d0x1 d0x3 d2x0 d4x0)
      ·exact False.elim (WidePrice73.f5 fg73k4 10 hw high.eq d0x1 d0x3 d2x0 d4x0)
      ·exact False.elim (WidePrice73.f5 fg73k4 11 hw high.eq d0x1 d0x3 d2x0 d4x0)
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 18 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d3x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f7 fg73k6 5 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 19 ζ h.q.hi h.bi h.so h.pay.pole.1 un ie high.eq d0x0 d0x1 d1x0 d3x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 20 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un cm high.eq high.w2 d0x0 d0x1 d1x0 d3x1
   ·exact False.elim (WidePrice73.f2 fg73k1 2 ya d0x1 d1x0)

theorem certJoin70E64u776cv:EvenRules53 64 ⟨150000450,73684039,-115214938,51971588,34700569,-11021748,-49342681,-3122418,12013805,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases step53 k (-1) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.limit un ut ya erz d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 17 ζ h.q.hc h.q.hv.1 h.q.hs h.bi h.so h.oddLimit un ut ezr d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 18 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.limit un ut ya erz d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 19 ζ h.q.hc h.q.hK h.bi h.so h.limit h.oddLimit un ut ya ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.oddLimit re un ut hg ie d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.limit un ut ya hg hw d0x0 d1x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x2 d0x3 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un hg hw d0x0 d1x0 d2x0
   ·exact False.elim (WidePrice73.f2 fg73k1 2 ya d0x1 d1x0)
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 25 ζ h.q.hv.2 h.bi h.so un ya cm hg ie lm la high.eq d0x0 d1x0
   ·rcases step53 k (42) with d2x0|d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 r (51) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (25) with d6x0|d6x0
        ·rcases step53 k (37) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 26 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so h.pay.pole.1 un cm hg high.eq d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 27 ζ h.q.hv.1 h.bi h.pay.pole.1 un cm hg la high.eq d3x0 d4x0 d5x0 d6x0 d7x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 h.q.he.1 d5x0 d6x0)
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (25) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 h.q.he.2 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 28 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay high.eq d0x0 d3x0 d5x0 d6x0 d7x0
        ·exact False.elim (WidePrice73.f8 fg73k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d6x0)
        ·exact False.elim (WidePrice73.f8 fg73k7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d6x0)
        ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d6x0)
      ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so d1x1 d2x0 d4x0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f10 fg73k9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq d3x0 d4x0 d5x0)
       ·rcases step53 r (52) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f10 fg73k9 1 h.q.hv.1 h.b0 h.so ya hg ie high.eq d3x0 d4x0 d5x0 d6x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 29 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 30 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ya cm hg high.eq d4x0 d7x0
      ·exact False.elim (WidePrice73.f9 fg73k8 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya d1x1 d2x0 d3x0 d4x0)
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.ha hg high.eq d2x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 31 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d5x0 d6x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d2x0 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d3x0 d4x0 d5x0 d6x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 4 ζ h.bi h.so h.pay.pole.1 un ya lm la high.eq d0x0 d1x1 d1x2 d3x0 d3x1
     ·rcases step53 w (256) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 5 ζ h.q.hi h.q.ha h.bi h.so h.pay.pole.1 un ya lm la d0x0 d3x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 6 ζ h.q.he.2 h.bi h.so h.pay.pole.1 un ya high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 7 ζ h.bi h.so h.pay.pole.1 un ya cm lm la high.eq d0x0 d1x1 d1x2 d3x1
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·rcases step53 w (85) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f10 fg73k9 2 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so ay hg high.eq d1x2 d2x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 8 ζ h.q.he.2 h.q.hi h.q.ha h.pay.pole.1 un cm hg high.eq d0x0 d2x0 d3x0 d4x0 d5x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.he.2 ay lm high.eq d0x0 d1x1 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 9 ζ h.q.hi h.so h.pay.pole.1 un lm la high.eq d0x0 d1x1 d2x0 d3x0 d5x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 10 ζ h.q.hi h.so h.pay.pole.1 un lm la high.eq d0x0 d1x1 d2x0 d3x0 d5x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 11 ζ h.q.hi h.so h.pay.pole.1 un cm lm la high.eq d0x0 d1x1 d2x0 d3x0 d5x1
     ·exact False.elim (WidePrice73.f4 fg73k3 2 h.q.he.2 h.bi d0x0 d1x1 d3x0)
    ·rcases step53 b (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f7 fg73k6 7 h.q.he.2 ya hg lm d0x0 d1x1 d2x0 d4x0)
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 k (43) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f10 fg73k9 3 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so ay hg high.eq d1x2 d7x0 d8x0)
          ·exact False.elim (WidePrice73.f7 fg73k6 8 h.q.hv.1 h.q.hv.2 high.w5 d1x1 d4x0 d5x0 d6x0 d8x0)
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq d1x1 d1x2 d6x0 d8x0)
          ·exact False.elim (WidePrice73.f7 fg73k6 8 h.q.hv.1 h.q.hv.2 high.w5 d1x1 d4x0 d5x0 d6x0 d8x0)
        ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.he.2 h.q.hi hg high.eq d0x0 d1x2 d6x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 12 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x1 d3x0 d4x0 d5x0 d8x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f9 fg73k8 5 h.q.he.2 h.q.hi ay hg high.eq d0x0 d1x2 d6x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 13 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq d0x0 d1x1 d3x0 d5x0 d7x0 d8x0 d9x0
          ·rcases step53 k (44) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 6 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq d1x1 d1x2 d9x0 d10x0)
            ·exact False.elim (WidePrice73.f7 fg73k6 9 h.q.hv.1 h.q.hv.2 high.w5 d1x1 d5x0 d7x0 d9x0 d10x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 un ya hg high.eq d1x2 d3x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 15 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x1 d3x0 d5x0 d8x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 16 ζ h.q.he.2 h.q.hi h.so h.pay.pole.1 un ya lm high.eq d0x0 d2x0 d3x0 d5x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 17 ζ h.q.he.2 h.q.hi h.so h.pay.pole.1 un ya lm high.eq d0x0 d2x0 d3x0 d5x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 18 ζ h.q.he.2 h.q.hi h.so h.pay.pole.1 un ya cm lm high.eq d0x0 d2x0 d3x0 d5x1
     ·exact False.elim (WidePrice73.f4 fg73k3 2 h.q.he.2 h.bi d0x0 d1x1 d3x0)
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 19 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 un ya cm hg ie hw high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 20 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 21 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ya ie lm high.eq d1x1 d3x0 d3x1
     ·rcases step53 w (257) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 22 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un ya ie lm high.eq d1x1 d3x0 d3x1 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d3x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 23 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d3x0 d3x1 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 24 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ya cm ie lm high.eq d1x1 d3x1
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 19 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 un ya cm hg ie hw high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 20 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 21 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ya ie lm high.eq d1x1 d3x0 d3x1
     ·rcases step53 w (257) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 22 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un ya ie lm high.eq d1x1 d3x0 d3x1 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d3x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 23 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d3x0 d3x1 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 24 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ya cm ie lm high.eq d1x1 d3x1
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 25 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 un cm hg high.eq d0x0 d0x1 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 27 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 28 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 29 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un cm high.eq high.w2 d0x0 d0x1 d1x0 d3x1
   ·exact False.elim (WidePrice73.f2 fg73k1 2 ya d0x1 d1x0)

theorem certJoin70E64u784hi:EvenRules53 64 ⟨150000450,150000350,-149999900,74650387,57439716,-132089502,-75349813,8955224,17770572,50,0,5000000000,559751,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 20 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so uk yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 21 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 22 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 ut ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 23 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 24 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 25 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 ut ay erz az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut erz d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 24 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 25 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 ut ay erz az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut erz d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 24 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 25 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 ut ay erz az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut erz d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 24 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 25 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 ut ay erz az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut erz d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 24 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 25 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 ut ay erz az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut erz d2x0 d4x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 27 ζ h.q.hc h.q.hi h.q.hv.1 h.bi un ut yn ay erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so un ut yn hg d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 31 ζ h.q.hc h.q.hv.1 h.b0 h.so un ut ue yn hg d2x0 d4x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 0 ζ h.q.hc h.q.he.2 h.so un ut uk yn hg d1x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 1 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d3x0 d4x0 d5x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 12 h.q.hv.1 h.q.hv.2 h.b0 h.so d3x0 d4x0)
      ·rcases step53 r (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f3 fg73k2 1 d3x0 d4x0 d5x0 d6x0)
        ·exact False.elim (WidePrice73.f5 fg73k4 13 h.q.hv.1 h.q.hv.2 hw d2x0 d6x0)
       ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 4 h.q.he.2 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so un ut yn hg d2x0 d6x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 1 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0)
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hg d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 5 ζ h.q.hc h.q.he.2 h.bi un ut yn hg d1x0 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 r (3) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 d5x0 d6x0 d7x0)
         ·exact False.elim (WidePrice73.f5 fg73k4 14 h.q.hv.1 h.q.hv.2 hw d4x0 d7x0)
        ·rcases splitGap53 h.q.hp (by decide) (1) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f2 fg73k1 5 h.q.he.2 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so un ut yn hg d4x0 d7x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg d1x0 d4x0 d5x0 d6x0
        ·exact False.elim (WidePrice73.f5 fg73k4 1 h.q.hv.1 h.q.hv.2 hw d0x0 d6x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ h.q.hc h.q.he.2 h.b0 h.so un ut yn hg hw d0x0 d1x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 k (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x3 d1x5 d2x0 d3x0
    ·exact False.elim (WidePrice73.f5 fg73k4 2 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 3 h.q.hv.2 hw d2x0 d3x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut uv yn hg hw d3x0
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
  ·rcases step53 r (50) with d1x0|d1x0
   ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0)
   ·rcases step53 w (77) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k8 7 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d0x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 18 ζ h.q.he.2 h.q.hi h.b0 h.so un ut ay cm hg high.eq d0x0 d2x0 d4x0
     ·rcases splitMultiple53 hb0 (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 19 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so un ut yn cm hg high.eq d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 20 ζ h.q.he.2 h.q.hv.2 h.bi un ut yn cm hg d1x0 d2x0 d3x0 d4x0
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 21 ζ h.q.he.2 h.q.hv.1 h.b0 h.so av ay cm hg ie high.eq d0x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d0x0 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 22 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so un ut yn high.eq d0x0 d4x0 d4x1
      ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d4x0)
      ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d4x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d3x1 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f9 fg73k8 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d0x0 d3x1 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 23 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay cm hg high.eq d0x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 24 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay cm hg high.eq d0x0 d3x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi av yn ay lm high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0)
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 26 ζ h.q.hc h.bi h.pay.pole.1 ut yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 27 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut yn ya high.eq d1x0 d2x0 d3x2 d5x0
     ·rcases step53 k (53) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0)
      ·rcases step53 r (43) with d5x0|d5x0
       ·rcases step53 p (189) with d6x0|d6x0
        ·rcases step53 a (0) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f9 fg73k8 9 h.q.he.2 lm high.eq d1x0 d2x0 d3x1 d3x3 d4x0 d6x0 d7x0)
         ·exact False.elim (WidePrice73.f6 fg73k5 4 h.q.he.2 hg lm d2x0 d3x1 d5x0 d7x0)
        ·rcases step53 w (85) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pole.1 ut yn hg high.eq d2x0 d4x0 d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.he.2 lm high.eq d1x0 d2x0 d3x1 d5x0 d7x0)
       ·rcases h.highCash64 high.toHigh53 with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d6x0)
        ·exact False.elim (WidePrice73.f7 fg73k6 11 h.q.he.2 h.q.hi high.eq d1x0 d2x0 d3x2 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 30 ζ h.q.hc h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d6x1 d6x2
        ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f2 fg73k1 6 h.q.he.2 d5x0 d7x0)
         ·rcases step53 p (156) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f10 fg73k9 4 ay high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d6x3 d7x0 d8x0 d9x0)
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 w (87) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f9 fg73k8 10 h.q.he.2 hg high.eq d2x0 d3x1 d4x0 d6x3 d8x0 d10x0 d11x0)
             ·exact False.elim (WidePrice73.f6 fg73k5 5 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d10x0 d11x0)
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f2 fg73k1 7 h.q.he.2 d10x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 31 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d11x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 0 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d7x0 d9x0
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 w (87) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d2x0 d4x0 d9x0 d11x0
             ·exact False.elim (WidePrice73.f6 fg73k5 5 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d10x0 d11x0)
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f2 fg73k1 7 h.q.he.2 d10x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 31 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d11x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 ay ie lm high.eq d3x1 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d4x0 d5x0)
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d6x0)
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d1x0 d2x0 d5x0 d8x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f7 fg73k6 12 h.q.hv.1 ya hg ie lm d5x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d2x0 d3x1 d7x0 d8x0 d9x0
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f8 fg73k7 13 h.q.he.1 high.eq high.w5 d0x0 d1x0 d3x3 d7x0 d8x0 d10x0)
            ·rcases step53 w (88) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f7 fg73k6 13 h.q.hv.1 ie d3x3 d6x0 d7x0 d8x0 d10x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 4 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0 d11x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f8 fg73k7 14 h.q.hv.1 h.bi ie d3x3 d6x0 d7x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 5 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 6 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0
            ·rcases step53 w (88) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 7 ζ h.q.hc h.pay.pole.1 ut ay hg ie d0x0 d2x0 d5x0 d7x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 4 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0 d11x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay hg ie d0x0 d2x0 d5x0 d7x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 5 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 ay ie lm high.eq d3x1 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d4x0 d5x0)
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d6x0)
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d1x0 d2x0 d5x0 d8x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f7 fg73k6 12 h.q.hv.1 ya hg ie lm d5x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d2x0 d3x1 d7x0 d8x0 d9x0
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 11 h.q.hv.1 ie high.eq high.w5 d0x0 d1x0 d3x3 d7x0 d8x0 d10x0)
            ·rcases step53 w (88) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f7 fg73k6 13 h.q.hv.1 ie d3x3 d6x0 d7x0 d8x0 d10x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 4 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0 d11x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f8 fg73k7 14 h.q.hv.1 h.bi ie d3x3 d6x0 d7x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 5 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 6 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0
            ·rcases step53 w (88) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 7 ζ h.q.hc h.pay.pole.1 ut ay hg ie d0x0 d2x0 d5x0 d7x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 4 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0 d11x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay hg ie d0x0 d2x0 d5x0 d7x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 5 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d6x0 d9x0 d10x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d1x0 d2x0 d2x1 d2x5
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn ya lm high.eq high.w2 d1x0 d1x1
   ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f6 fg73k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d1x0 d2x0)
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 11 ζ h.q.he.2 h.q.hi h.b0 h.so av ay lm high.eq d1x0 d1x1 d2x0 d3x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 12 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so un ut yn high.eq d1x0 d1x1 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 13 ζ h.q.hi h.bi av yn lm high.eq d1x0 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 14 ζ h.q.hi h.q.ha h.b0 h.so h.pay.pole.1 ut yn high.eq d1x0 d1x1 d3x0 d6x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 15 ζ h.q.hi h.bi h.pay.pole.1 ut yn high.eq d1x0 d1x1 d2x0 d3x0 d4x0 d5x0 d7x0
        ·rcases step53 w (256) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 16 ζ h.q.hi h.bi h.pay.pole.1 ut yn high.eq d1x0 d1x1 d2x0 d3x0 d5x0 d6x2 d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 14 high.eq high.w5 d1x0 d2x0 d3x0 d4x0 d6x1 d7x0)
        ·exact False.elim (WidePrice73.f7 fg73k6 15 h.q.hv.1 ie lm high.eq d4x0 d6x1)
        ·exact False.elim (WidePrice73.f7 fg73k6 15 h.q.hv.1 ie lm high.eq d4x0 d6x1)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d4x1 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 17 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut high.eq d1x0 d1x1 d4x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 18 ζ h.b0 h.so h.pay.pole.1 ut ie high.eq d1x0 d1x1 d3x0 d4x1 d4x2 d5x0 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d4x1 d5x0)
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 k (128) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f9 fg73k8 12 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d1x0 d4x1 d4x2 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (64) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f5 fg73k4 15 h.q.he.2 lm d1x0 d4x1 d6x0 d8x0)
          ·rcases step53 w (258) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 19 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d1x0 d1x1 d3x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 20 ζ h.q.he.2 h.b0 h.so h.pay.pole.1 ut ay high.eq high.w5 d1x0 d1x1 d3x0 d6x0 d9x0
        ·rcases step53 k (127) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f9 fg73k8 13 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d1x0 d4x2 d7x0 d8x0)
          ·exact False.elim (WidePrice73.f7 fg73k6 16 h.q.hv.1 h.q.hv.2 h.b0 h.so ie d2x0 d7x0 d8x0)
         ·rcases step53 r (129) with d8x0|d8x0
          ·rcases step53 w (257) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 21 ζ h.q.he.2 h.bi h.pay.pole.1 ut d1x0 d1x1 d2x0 d3x0 d5x0 d6x0 d7x0 d9x0
           ·exact False.elim (WidePrice73.f7 fg73k6 17 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d8x0 d9x0)
          ·rcases splitGap53 h.q.hp (by decide) (64) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f2 fg73k1 8 h.q.he.2 d8x0 d9x0)
           ·rcases step53 w (259) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 22 ζ h.q.he.2 h.so h.pay.pole.1 ut ay high.eq d1x0 d1x1 d3x0 d6x0 d7x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 23 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay high.eq high.w5 d1x0 d1x1 d10x0
     ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f7 fg73k6 18 h.q.he.2 h.q.hv.2 high.eq high.w2 d1x0 d3x0 d3x1 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 24 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 yn high.eq d1x0 d1x1 d3x0 d3x1 d3x5 d4x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 25 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn cm lm high.eq high.w2 d1x1

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70A32u457w1:Rules53 .a 32 ⟨8002633,16322330,-25704523,6426356,6426506,-12852262,-1576027,1375455,3240322,28455583,0,5000000000,-6166884,1555351,569652,0,259222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 0 ζ h.q.hc h.b0 h.so h.cz re un ut ue yn ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 1 ζ h.q.hc h.b0 h.so re un ut ue yn ezr erz z0x0 z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 un ut yn ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 6 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz av uk ay az z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 6 ζ h.q.hc h.q.hL h.q.hK h.b0 h.cz h.pay.pole.1 ut yn z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ez z0x0 z0x2 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 yn z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz un ut yn z0x0 z0x2 d0x0 d1x0 d1x1 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f5 fg73k4 16 z0x0 d1x1 d2x0 ve d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 yn z0x0 z0x2 d1x0 d2x0 d2x5 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so un ut yn ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 0 ζ h.q.hL h.q.hi h.q.hK h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 1 ζ h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 2 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 3 ζ h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 4 ζ h.q.hi h.b0 h.cz un ut yn cm hg ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 5 ζ h.q.hL h.q.hi h.b0 h.cz un ut uv yn cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 0 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 2 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 4 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut yn hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 6 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz un ut yn cm ie hk rv lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 1 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn ie hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 8 ζ h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut yn ie hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 9 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut yn hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn cm ie hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 16 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 7 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 9 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f9 fg73k8 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (WidePrice73.f9 fg73k8 15 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 7 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut ie g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d2x0 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 15 ζ h.q.hc h.q.hi h.b0 h.cz av yn ay ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pole.1 un av yn hg lm high.eq wax0 wax1 wax2 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 17 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 18 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d2x5
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 19 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 20 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 20 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 23 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 24 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 25 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y

theorem certJoin70A32u457w2:Rules53 .a 32 ⟨7844588,16200099,-25212982,6303470,6303620,-12606491,-1540868,1178919,3195229,27570969,0,5000000000,-6047606,1533706,553360,0,255614⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 16 ζ h.q.hc h.b0 h.so h.cz re un ut ue yn ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 17 ζ h.q.hc h.b0 h.so re un ut ue yn ezr erz z0x0 z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 un ut yn ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 20 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 6 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz av uk ay az z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 22 ζ h.q.hc h.q.hL h.q.hK h.b0 h.cz h.pay.pole.1 ut yn z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 23 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ez z0x0 z0x2 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 27 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 yn z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 28 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz un ut yn z0x0 z0x2 d0x0 d1x0 d1x1 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f5 fg73k4 16 z0x0 d1x1 d2x0 ve d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 yn z0x0 z0x2 d1x0 d2x0 d2x5 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 30 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so un ut yn ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 31 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 26 ζ h.q.hL h.q.hi h.q.hK h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 27 ζ h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 28 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 29 ζ h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 30 ζ h.q.hi h.b0 h.cz un ut yn cm hg ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k21 31 ζ h.q.hL h.q.hi h.b0 h.cz un ut uv yn cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 11 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 13 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 15 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 16 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut yn hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 17 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz un ut yn cm ie hk rv lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 1 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 18 ζ h.q.hi h.q.hs h.b0 h.so h.cz un ut yn ie hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 19 ζ h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut yn ie hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 20 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut yn hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 21 ζ h.q.hi h.q.hs h.b0 h.so h.cz un ut yn cm ie hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 16 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 1 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 3 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f9 fg73k8 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (WidePrice73.f9 fg73k8 15 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 7 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut ie g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 7 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d2x0 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 9 ζ h.q.hc h.q.hi h.b0 h.cz av yn ay ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pole.1 un av yn hg lm high.eq wax0 wax1 wax2 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 12 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d2x5
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 13 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 17 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 18 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 19 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y

theorem certJoin70A32u467:Rules53 .a 32 ⟨150000450,94397333,-142556882,35639446,35639596,-50427410,-8932888,14147025,17324501,150000050,0,5000000000,-34253239,8315757,3365987,0,1385956⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut yn ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut yn ezr erz z0x0 z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut yn ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi un ut yn ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut yn ezr erz z0x0 z0x1
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f6 fg73k5 6 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz av uk ay az z0x0 z0x2 d1x0 d2x0 d3x0
      ·rcases step53 r (8) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 6 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pole.1 ut yn z0x0 z0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn z0x0 z0x2 d0x0 d2x0 d2x3 d2x5 ve
   ·rcases splitGap53 h.q.hp (by decide) (4) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k5 6 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut yn z0x0 z0x2 d0x0 d0x1 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact False.elim (WidePrice73.f5 fg73k4 17 z0x0 d0x1 d1x0 d2x0 ve)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv yn z0x0 z0x2 d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 12 ζ h.q.hc h.q.hL h.q.hi h.bi un ut uv yn ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv yn ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 20 ζ h.q.hL h.q.hi h.q.hK h.bi h.so h.cz un ut uv yn cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 21 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 22 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 23 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 24 ζ h.q.he.1 h.q.hi h.bi h.cz un ut yn cm hg ie ef gr z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 25 ζ h.q.hL h.q.hi h.bi h.cz un ut uv yn cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 26 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut yn ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 28 ζ h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.so h.cz un ut yn cm ie hs lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 1 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 29 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz un ut yn ie hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 30 ζ h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn ie hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k26 31 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut yn ie hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 0 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut yn cm ie hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 16 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 27 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz un ut yn ya hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ya hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 29 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz un ut yn ya hg ie la high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f9 fg73k8 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (WidePrice73.f9 fg73k8 15 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 30 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut yn hg la high.eq wax0 wax2 d0x0 d1x0 d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 7 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ie g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 1 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d2x0 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 3 ζ h.q.hc h.q.hi h.bi h.cz av yn ay ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut yn ya hg high.eq high.w2 wax0 wax1 wax2 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut yn ay ie high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut yn ay high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 10 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 11 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 12 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut av yn ie lm la high.eq g0x0 g0x1 y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70A64u735w1:Rules53 .a 64 ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 14 ζ h.q.hc h.q.hi h.b0 h.so h.cz re un ut yn ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 15 ζ h.q.hc h.q.hi h.b0 h.so re un ut yn ezr erz z0x0 z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 un ut yn ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz av uk ay az z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 20 ζ h.q.hc h.q.hL h.q.hK h.b0 h.cz h.pay.pole.1 ut yn z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 21 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ez z0x0 z0x2 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ay z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 25 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 yn z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 26 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz un ut yn z0x0 z0x2 d0x0 d1x0 d1x1 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (8) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f5 fg73k4 18 z0x0 d1x1 d2x0 ve d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 yn z0x0 z0x2 d1x0 d2x0 d2x5 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 28 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so un ut yn ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 29 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 13 ζ h.q.hL h.q.hi h.q.hK h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 14 ζ h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 15 ζ h.q.hL h.q.hi h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 16 ζ h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 17 ζ h.q.hi h.b0 h.so h.cz un ut yn cm ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 18 ζ h.q.hL h.q.hi h.b0 h.cz un ut uv yn cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 1 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 2 ζ h.q.hc h.q.hi h.b0 h.so h.cz un ut uv yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 3 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz un ut uv yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 5 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz un ut uv yn hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 19 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut yn hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 7 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz un ut yn cm ie hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 8 ζ h.q.hi h.b0 h.so h.cz un ut uv yn cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 9 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut yn hk rv g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 10 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut yn hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 11 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn cm ie hk rv y d0x0 d1x0 d2x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 17 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 18 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 20 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 22 ζ h.q.hc h.q.he.1 h.q.ha h.b0 h.so h.cz un ut av yn hg ie high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 19 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 w (83) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 23 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz un ut yn g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 19 h.q.he.2 h.q.hv.1 h.b0 h.so wax0 d0x0 d3x0 d4x0)
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 24 ζ h.q.hc h.q.hL h.b0 h.so h.cz av ay ie high.eq g0x0 wax0 wax2 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 25 ζ h.q.hc h.q.hL h.b0 h.cz un ut yn ie high.eq g0x0 wax0 wax2 d1x0 d2x0 d4x0 d5x0
         ·exact False.elim (WidePrice73.f9 fg73k8 16 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d5x1)
         ·exact False.elim (WidePrice73.f9 fg73k8 17 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d0x0 d5x2)
      ·exact False.elim (WidePrice73.f6 fg73k5 9 h.q.he.2 hg high.eq wax0 d0x0 d2x1 d2x3)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut ay ie high.eq g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ie g0x0 wax0 wax2 d0x0 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 28 ζ h.q.hc h.q.hi h.b0 h.cz av yn ay ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k6 20 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 29 ζ h.q.hc h.b0 h.cz h.pay.pole.1 ut av yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 30 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 31 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact False.elim (WidePrice73.f6 fg73k5 10 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 3 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 4 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 5 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y

theorem certJoin70A64u735w2:Rules53 .a 64 ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz re un ut ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 1 ζ h.q.hc h.q.hi h.b0 h.so re un ut ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.b0 h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.b0 un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.b0 h.cz un ut ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz uk z0x0 z0x1 z0x2 d0x0 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases step53 r (16) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d0x0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x0 d2x1 d3x0 d4x0
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d4x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f5 fg73k4 19 h.q.hv.1 h.b0 h.so d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 8 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pole.1 ut ez kz z0x0 z0x1 z0x2 d0x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 d1x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·rcases splitGap53 h.q.hp (by decide) (8) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f5 fg73k4 20 z0x0 d1x0 ve d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so un ut ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 1 ζ h.q.hX h.q.hi h.b0 h.so h.cz un ut uv cm ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 2 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 3 ζ h.q.hc h.q.hr h.q.hs h.b0 h.cz re un ut ue hk g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 9 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k27 15 ζ h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av cm hk hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 12 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz re un ut hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 14 ζ h.q.hr h.q.hs h.b0 h.cz re un ut ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 9 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 15 ζ h.q.hi h.b0 h.so h.cz h.pay.pole.1 ie hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 16 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz re un ut cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 17 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 18 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 19 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
    ·exact False.elim (WidePrice73.f9 fg73k8 18 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (44) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 19 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d2x0)
      ·rcases step53 w (83) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut g0x0 wax0 wax1 wax2 d3x0 d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz av high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 21 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz un ut high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d5x1 d6x0)
          ·rcases step53 r (45) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f8 fg73k7 20 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d5x1 d7x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 7 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.pole.1 ut g0x0 wax0 wax1 wax2 d1x0 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ut hg high.eq wax0 wax1 wax2 d4x0 d5x2
     ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 11 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 23 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 24 ζ h.q.hc h.q.hX h.q.he.1 h.b0 h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f7 fg73k6 20 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 25 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 27 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 28 ζ h.q.hc h.q.hX h.q.he.1 h.b0 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 28 ζ h.q.hc h.q.hX h.q.he.1 h.b0 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x4 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k6 21 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 29 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 12 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2)
     ·exact False.elim (WidePrice73.f6 fg73k5 13 ie high.w2 d0x0 d0x1 d1x1)
     ·exact False.elim (WidePrice73.f6 fg73k5 13 ie high.w2 d0x0 d0x1 d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ie high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut av lm high.eq high.w2 g0x0 g0x1 y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
