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
private noncomputable def fg73r0:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def fg73r1:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fg73r2:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r4:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def fg73r5:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fg73r6:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r7:FQ.R:=.le (.add (.mul (4) (.k 0)) (.k 4)) (.v 0)
private noncomputable def fg73r8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r9:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r10:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fg73r11:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r12:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r13:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r14:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fg73r15:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r16:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def fg73r17:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fg73r18:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 0)
private noncomputable def fg73r19:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 2))
private noncomputable def fg73r20:FQ.R:=.le (.add (.mul (4) (.k 1)) (.k 4)) (.v 0)
private noncomputable def fg73r21:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 3))
private noncomputable def fg73r22:FQ.R:=.le (.add (.mul (4) (.k 2)) (.k 4)) (.v 0)
private noncomputable def fg73r23:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 5))
private noncomputable def fg73r24:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r25:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def fg73r26:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r27:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r28:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r29:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r30:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def fg73r31:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r32:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r33:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r34:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 2))
private noncomputable def fg73r35:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 3)) (.v 2))) (.mul (128) (.k 0))
private noncomputable def fg73r36:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def fg73r37:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r38:FQ.R:=.le (.k 32) (.v 0)
private noncomputable def fg73r39:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def fg73r40:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 32))
private noncomputable def fg73r41:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def fg73r42:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 4)
private noncomputable def fg73r43:FQ.R:=.le (.v 3) (.k 23)
private noncomputable def fg73r44:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def fg73r45:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def fg73r46:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def fg73r47:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r48:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def fg73r49:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def fg73r50:FQ.R:=.le (.v 4) (.k 69)
private noncomputable def fg73r51:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fg73r52:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r53:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def fg73r54:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 0)) (.v 3)) (.k 0)
private noncomputable def fg73r55:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 4)
private noncomputable def fg73r56:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fg73r57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 32))
private noncomputable def fg73r58:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def fg73r59:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r60:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def fg73r61:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 4))
private noncomputable def fg73r62:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r63:FQ.R:=.le (.v 2) (.add (.v 3) (.v 0))
private noncomputable def fg73r64:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r65:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def fg73r66:FQ.R:=.le (.mul (128) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def fg73r67:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def fg73r68:FQ.R:=.eq (.v 2) (.k 128)
private noncomputable def fg73r69:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 0))
private noncomputable def fg73r70:FQ.R:=.le (.v 3) (.mul (4) (.k 1))
private noncomputable def fg73r71:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r72:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def fg73r73:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def fg73r74:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r75:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r76:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r77:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def fg73r78:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def fg73r79:FQ.R:=.le (.sub (.sub (.mul (2) (.v 1)) (.v 2)) (.mul (6) (.v 3))) (.mul (4) (.v 4))
private noncomputable def fg73r80:FQ.R:=.le (.v 5) (.v 2)
private noncomputable def fg73r81:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def fg73r82:FQ.R:=.eq (.v 4) (.sub (.v 2) (.v 1))
private noncomputable def fg73r83:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r84:FQ.R:=.le (.v 4) (.neg (.k 1))
private noncomputable def fg73r85:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def fg73r86:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def fg73r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def fg73r88:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def fg73r89:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r90:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r91:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r92:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r93:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r94:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r95:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def fg73r96:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fg73r97:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def fg73r98:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 4)) (.k 1)) (.v 0)) (.v 1)) (.k 0)
private noncomputable def fg73r99:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r100:FQ.R:=.le (.v 4) (.k 86)
private noncomputable def fg73r101:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r102:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def fg73r103:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r104:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def fg73r105:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def fg73r106:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 64))
private noncomputable def fg73r107:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r108:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r109:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r110:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fg73r111:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r112:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def fg73r113:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (-2) (.k 64))
private noncomputable def fg73r114:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def fg73r115:FQ.R:=.le (.sub (.v 1) (.v 2)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 4)))
private noncomputable def fg73r116:FQ.R:=.le (.add (.add (.v 5) (.v 4)) (.v 0)) (.k 1)
private noncomputable def fg73r117:FQ.R:=.le (.mul (2) (.add (.k 33) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r118:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 16))
private noncomputable def fg73r119:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def fg73r120:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fg73r121:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 2)) (.k 1)) (.v 5)) (.v 0)) (.k 0)
private noncomputable def fg73r122:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fg73r123:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r124:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def fg73r125:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def fg73r126:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r127:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 2))
private noncomputable def fg73r128:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r129:FQ.R:=.eq (.v 5) (.mul (3) (.k 128))
private noncomputable def fg73r130:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 127))
private noncomputable def fg73r131:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def fg73r132:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (128) (.k 2))
private noncomputable def fg73r133:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 51))
private noncomputable def fg73r134:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r135:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def fg73r136:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def fg73r137:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r138:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 42))
private noncomputable def fg73r139:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def fg73r140:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fg73r141:FQ.R:=.le (.v 2) (.k 87)
private noncomputable def fg73r142:FQ.R:=.le (.add (.mul (4) (.k 0)) (.k 4)) (.v 3)
private noncomputable def fg73r143:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 43))
private noncomputable def fg73r144:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r145:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r146:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r147:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fg73r148:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def fg73r149:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def fg73r150:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def fg73r151:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def fg73r152:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def fg73r153:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r154:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r155:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r156:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r157:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r158:FQ.R:=.le (.v 5) (.mul (4) (.k 0))
private noncomputable def fg73r159:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r160:FQ.R:=.le (.k 64) (.v 2)
private noncomputable def fg73r161:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def fg73r162:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 3))) (.v 0))
private noncomputable def fg73r163:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 0)) (.v 5)) (.k 0)
private noncomputable def fg73r164:FQ.R:=.le (.v 6) (.k 86)
private noncomputable def fg73r165:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def fg73r166:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fg73r167:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 6)
private noncomputable def fg73r168:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r169:FQ.R:=.le (.sub (.v 2) (.v 3)) (.v 2)
private noncomputable def fg73r170:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def fg73r171:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r172:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r173:FQ.R:=.le (.v 6) (.k 44)
private noncomputable def fg73r174:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def fg73r175:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def fg73r176:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def fg73r177:FQ.R:=.le (.v 6) (.k 69)
private noncomputable def fg73r178:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def fg73r179:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def fg73r180:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def fg73r181:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fg73r182:FQ.R:=.le (.v 4) (.k 43)
private noncomputable def fg73r183:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def fg73r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 4))) (.mul (7) (.k 64))
private noncomputable def fg73r185:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def fg73r186:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 6)
private noncomputable def fg73r187:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 6))
private noncomputable def fg73r188:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 6))) (.mul (2) (.v 3))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def fg73r189:FQ.R:=.le (.add (.mul (4) (.k 1)) (.k 4)) (.v 5)
private noncomputable def fg73r190:FQ.R:=.le (.v 6) (.k 89)
private noncomputable def fg73r191:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r192:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def fg73r193:FQ.R:=.eq (.v 4) (.mul (3) (.k 128))
private noncomputable def fg73r194:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 128))
private noncomputable def fg73r195:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def fg73r196:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 5)) (.v 3)) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def fg73r197:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r198:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r199:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r200:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r201:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r202:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fg73r203:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r204:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r205:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def fg73r206:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def fg73r207:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fg73r208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def fg73r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def fg73r210:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def fg73r211:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def fg73r212:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def fg73r213:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def fg73r214:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r215:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def fg73r216:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r217:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def fg73r218:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def fg73r219:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def fg73r220:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def fg73r221:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r222:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fg73r223:FQ.R:=.eq (.v 3) (.sub (.v 6) (.v 4))
private noncomputable def fg73r224:FQ.R:=.le (.v 7) (.mul (3) (.k 64))
private noncomputable def fg73r225:FQ.R:=.le (.sub (.mul (4) (.v 5)) (.mul (2) (.add (.v 6) (.v 1)))) (.v 7)
private noncomputable def fg73r226:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fg73r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def fg73r228:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def fg73r229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 64))
private noncomputable def fg73r230:FQ.R:=.le (.v 7) (.k 52)
private noncomputable def fg73r231:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 5)
private noncomputable def fg73r232:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 6))
private noncomputable def fg73r233:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r234:FQ.R:=.eq (.v 7) (.mul (3) (.k 64))
private noncomputable def fg73r235:FQ.R:=.le (.mul (4) (.k 64)) (.v 7)
private noncomputable def fg73r236:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def fg73r237:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 3))
private noncomputable def fg73r238:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.v 4))
private noncomputable def fg73r239:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (7) (.v 2))) (.mul (2) (.v 7)))
private noncomputable def fg73r240:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5)))
private noncomputable def fg73r241:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fg73r242:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 7)
private noncomputable def fg73r243:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r244:FQ.R:=.le (.sub (.v 3) (.v 4)) (.v 3)
private noncomputable def fg73r245:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 7))
private noncomputable def fg73r246:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r247:FQ.R:=.le (.sub (.v 7) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r248:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r249:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def fg73r250:FQ.R:=.le (.v 7) (.k 69)
private noncomputable def fg73r251:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 1)) (.v 5)))
private noncomputable def fg73r252:FQ.R:=.le (.v 6) (.k 106)
private noncomputable def fg73r253:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.v 6))
private noncomputable def fg73r254:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.add (.mul (4) (.v 1)) (.mul (4) (.v 6))) (.mul (7) (.v 2))) (.mul (2) (.v 7)))
private noncomputable def fg73r255:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 6) (.v 3))
private noncomputable def fg73r256:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 5)
private noncomputable def fg73r257:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fg73r258:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 5)))
private noncomputable def fg73r259:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def fg73r260:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 2))
private noncomputable def fg73r261:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.add (.mul (4) (.v 6)) (.mul (4) (.v 4))) (.mul (7) (.v 1))) (.mul (2) (.v 7)))
private noncomputable def fg73r262:FQ.R:=.le (.v 3) (.k 107)
private noncomputable def fg73r263:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r264:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r265:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fg73r266:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def fg73r267:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def fg73r268:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def fg73r269:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r270:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def fg73r271:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def fg73r272:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def fg73r273:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def fg73r274:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r275:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r276:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r277:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 11))
private noncomputable def fg73r278:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def fg73r279:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fg73r280:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def fg73r281:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def fg73r282:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def fg73r283:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def fg73r284:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def fg73r285:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r286:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (128) (.k 2))
private noncomputable def fg73r287:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 50))
private noncomputable def fg73r288:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (128) (.k 2))
private noncomputable def fg73r289:FQ.R:=.le (.v 8) (.k 102)
private noncomputable def fg73r290:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r291:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 6)) (.v 3)))
private noncomputable def fg73r292:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def fg73r293:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fg73r294:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (7) (.v 1))) (.mul (2) (.v 8)))
private noncomputable def fg73r295:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def fg73r296:FQ.R:=.le (.v 5) (.k 5)
private noncomputable def fg73r297:FQ.R:=.le (.v 7) (.k 107)
private noncomputable def fg73r298:FQ.R:=.le (.add (.v 2) (.v 1)) (.v 0)
private noncomputable def fg73r299:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (35) (.v 0))) (.k 25)) (.mul (21) (.v 2))) (.v 8)
private noncomputable def fg73r300:FQ.R:=.le (.v 8) (.k 810)
private noncomputable def fg73r301:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 6)
private noncomputable def fg73r302:FQ.R:=.le (.v 5) (.mul (4) (.k 2))
private noncomputable def fg73r303:FQ.R:=.le (.add (.v 5) (.v 1)) (.v 0)
private noncomputable def fg73r304:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 7))
private noncomputable def fg73r305:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 7)) (.v 6))) (.mul (6) (.k 64))
private noncomputable def fg73r306:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 6))) (.v 2)) (.v 0))) (.mul (35) (.v 0))) (.k 25)) (.mul (21) (.v 5))) (.v 9)
private noncomputable def fg73r307:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r308:FQ.R:=.le (.v 9) (.k 391)
private noncomputable def fg73r309:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 2))) (.mul (35) (.v 2))) (.k 25)) (.mul (21) (.v 1))) (.v 9)
private noncomputable def fg73r310:FQ.R:=.le (.v 9) (.k 821)
private noncomputable def fg73r311:FQ.R:=.le (.v 9) (.k 827)
private noncomputable def fg73r312:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1008817) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-1793259) (.v 2))) (.mul (484840) (.v 3))) (.mul (412390) (.sub (.v 4) (.v 5)))) (.mul (3466807) (.v 6))) (.mul (-523727) (.sub (.v 7) (.v 5)))) (.mul (370137) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (150826) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r313:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r314:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r315:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r316:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r317:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r318:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def fg73r319:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fg73r320:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fg73r321:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r322:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r323:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r324:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r325:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r326:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r327:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r328:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def fg73r329:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r330:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fg73r331:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r332:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r333:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def fg73r334:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r335:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r336:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def fg73r337:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r338:FQ.R:=.le (.k 64) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r339:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r340:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r341:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (83707998) (.sub (.v 0) (.v 1))) (.mul (72780253) (.v 1))) (.mul (-135474716) (.v 2))) (.mul (39326998) (.v 3))) (.mul (28410960) (.sub (.v 4) (.v 5)))) (.mul (-9290281) (.v 6))) (.mul (-38604974) (.sub (.v 7) (.v 5)))) (.mul (-2887888) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (9472589) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r342:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r343:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r344:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r345:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r346:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def fg73r347:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (430872275) (.sub (.v 0) (.v 1))) (.mul (443132935) (.v 1))) (.mul (-499999900) (.v 2))) (.mul (215316931) (.v 3))) (.mul (160710009) (.sub (.v 4) (.v 5)))) (.mul (-277103578) (.v 6))) (.mul (-215555093) (.sub (.v 7) (.v 5)))) (.mul (2692026) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (55083846) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r348:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r349:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r350:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def fg73r351:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r352:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r353:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def fg73r354:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r355:FQ.R:=.le (.k 128) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r356:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r357:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000450) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9438278) (.v 2))) (.mul (3809261) (.v 3))) (.mul (3991601) (.sub (.v 4) (.v 5)))) (.mul (-7800262) (.v 6))) (.mul (-1722341) (.sub (.v 7) (.v 5)))) (.mul (1071348) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (243760) (.v 11))) (.mul (59517) (.v 12))) (.k 0)
private noncomputable def fg73r358:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r359:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r360:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r361:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r362:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r363:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r364:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r365:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fg73r366:FQ.R:=.le (.k 32) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r367:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fg73r368:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r369:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fg73r370:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.neg (.k 2)))
private noncomputable def fg73r371:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r372:FQ.R:=.le (.mul (32) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r373:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def fg73r374:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def fg73r375:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fg73r376:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34911842) (.sub (.v 0) (.v 1))) (.mul (2456046) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (7186716) (.v 3))) (.mul (8130290) (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-3117082) (.sub (.v 7) (.v 5)))) (.mul (2145535) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (478639) (.v 11))) (.mul (119194) (.v 12))) (.k 0)
private noncomputable def fg73r377:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r378:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r379:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r380:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34911842) (.sub (.v 0) (.v 1))) (.mul (2456046) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (6982769) (.v 3))) (.mul (8334237) (.sub (.v 4) (.v 5)))) (.mul (-5032273) (.v 6))) (.mul (-2950296) (.sub (.v 7) (.v 5)))) (.mul (2585462) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (336105) (.v 11))) (.mul (143634) (.v 12))) (.k 0)
private noncomputable def fg73r381:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fg73r382:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r383:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def fg73r384:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r385:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r386:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r387:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r388:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r389:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1008817) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-1793259) (.v 2))) (.mul (484840) (.v 3))) (.mul (412390) (.sub (.v 4) (.v 5)))) (.mul (3466807) (.v 6))) (.mul (-523727) (.sub (.v 7) (.v 5)))) (.mul (370137) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (150826) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r390:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fg73r391:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r392:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fg73r393:FQ.R:=.le (.sub (.v 12) (.k 64)) (.v 11)
private noncomputable def fg73r394:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fg73r395:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 8)) (.v 4))
private noncomputable def fg73r396:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def fg73r397:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def fg73r398:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r399:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def fg73r400:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def fg73r401:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def fg73r402:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r403:FQ.R:=.eq (.v 12) (.mul (2) (.k 64))
private noncomputable def fg73r404:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fg73r405:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fg73r406:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r407:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r408:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def fg73r409:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r410:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r411:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r412:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r413:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r414:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (7) (.v 0))) (.mul (2) (.v 10)))
private noncomputable def fg73r415:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r416:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fg73r417:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fg73r418:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fg73r419:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fg73r420:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fg73r421:FQ.R:=.le (.v 8) (.mul (4) (.k 0))
private noncomputable def fg73r422:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r423:FQ.R:=.le (.add (.mul (4) (.k 0)) (.k 4)) (.v 8)
private noncomputable def fg73r424:FQ.R:=.eq (.v 12) (.mul (3) (.k 64))
private noncomputable def fg73r425:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 11))
private noncomputable def fg73r426:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def fg73r427:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (22557412) (.sub (.v 0) (.v 1))) (.mul (6278831) (.v 1))) (.mul (-25316356) (.v 2))) (.mul (5656995) (.v 3))) (.mul (7001783) (.sub (.v 4) (.v 5)))) (.mul (-4221496) (.v 6))) (.mul (-2346552) (.sub (.v 7) (.v 5)))) (.mul (2155822) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (309362) (.v 11))) (.mul (119765) (.v 12))) (.k 0)
private noncomputable def fg73r428:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (275626986) (.sub (.v 0) (.v 1))) (.mul (87813618) (.v 1))) (.mul (-134840195) (.v 2))) (.mul (33710274) (.v 3))) (.mul (33710424) (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-5769009) (.sub (.v 7) (.v 5)))) (.mul (19752046) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (9480978) (.v 10))) (.mul (2106880) (.v 11))) (.mul (1580160) (.v 12))) (.k 0)
private noncomputable def fg73r429:FQ.R:=.le (.k 32) (.v 10)
private noncomputable def fg73r430:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def fg73r431:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fg73r432:FQ.R:=.le (.mul (-4) (.k 32)) (.v 12)
private noncomputable def fg73r433:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r434:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fg73r435:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r436:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r437:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r438:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fg73r439:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r440:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (83707998) (.sub (.v 0) (.v 1))) (.mul (72780253) (.v 1))) (.mul (-135474716) (.v 2))) (.mul (39326998) (.v 3))) (.mul (28410960) (.sub (.v 4) (.v 5)))) (.mul (-9290281) (.v 6))) (.mul (-38604974) (.sub (.v 7) (.v 5)))) (.mul (-2887888) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (9472589) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r441:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fg73r442:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r443:FQ.R:=.le (.v 8) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r444:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fg73r445:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fg73r446:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fg73r447:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 0))
private noncomputable def fg73r448:FQ.R:=.le (.mul (128) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r449:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1))
private noncomputable def fg73r450:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r451:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fg73r452:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fg73r453:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 2))
private noncomputable def fg73r454:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r455:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 11)
private noncomputable def fg73r456:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 2))
private noncomputable def fg73r457:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r458:FQ.R:=.le (.v 3) (.k 76)
private noncomputable def fg73r459:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 3)
private noncomputable def fg73r460:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r461:FQ.R:=.eq (.v 12) (.k 128)
private noncomputable def fg73r462:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fg73r463:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def fg73r464:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r465:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r466:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r467:FQ.R:=.le (.v 8) (.mul (4) (.k 2))
private noncomputable def fg73r468:FQ.R:=.le (.add (.mul (4) (.k 2)) (.k 4)) (.v 8)
private noncomputable def fg73r469:FQ.R:=.le (.add (.k 107) (.k 1)) (.v 3)
private noncomputable def fg73r470:FQ.R:=.eq (.v 12) (.mul (2) (.k 128))
private noncomputable def fg73r471:FQ.R:=.eq (.v 12) (.mul (3) (.k 128))
private noncomputable def fg73r472:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r473:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r474:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r475:FQ.R:=.le (.mul (2) (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r476:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (430872275) (.sub (.v 0) (.v 1))) (.mul (443132935) (.v 1))) (.mul (-499999900) (.v 2))) (.mul (215316931) (.v 3))) (.mul (160710009) (.sub (.v 4) (.v 5)))) (.mul (-277103578) (.v 6))) (.mul (-215555093) (.sub (.v 7) (.v 5)))) (.mul (2692026) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (55083846) (.v 11))) (.mul (340104832) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r477:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r478:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fg73r479:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 51))
private noncomputable def fg73r480:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r481:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r482:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fg73r483:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 4)
private noncomputable def fg73r484:FQ.R:=.le (.add (.mul (4) (.k 1)) (.k 4)) (.v 8)
private noncomputable def fg73r485:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r486:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r487:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 4)
private noncomputable def fg73r488:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def fg73r489:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r490:FQ.R:=.le (.v 8) (.k 5)
private noncomputable def fg73r491:FQ.R:=.le (.mul (2) (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r492:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r493:FQ.R:=.le (.add (.sub (.v 13) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r494:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 13))
private noncomputable def fg73r495:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul (2) (.v 7)))
private noncomputable def fg73r496:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def fg73r497:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000450) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9438278) (.v 2))) (.mul (3809261) (.v 3))) (.mul (3991601) (.sub (.v 4) (.v 5)))) (.mul (-7800262) (.v 6))) (.mul (-1722341) (.sub (.v 7) (.v 5)))) (.mul (1071348) (.v 8))) (.mul (10200682) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-2760486) (.v 10))) (.mul (20) (.v 11))) (.mul (243760) (.v 12))) (.mul (59517) (.v 13))) (.k 0)
private noncomputable def fg73r498:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fg73r499:FQ.R:=.le (.sub (.v 10) (.k 32)) (.v 8)
private noncomputable def fg73r500:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 13)
private noncomputable def fg73r501:FQ.R:=.le (.sub (.add (.mul (2) (.v 10)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r502:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r503:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fg73r504:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r505:FQ.R:=.le (.mul (-15) (.k 32)) (.v 13)
private noncomputable def fg73r506:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r507:FQ.R:=.eq (.v 10) (.k 32)
private noncomputable def fg73r508:FQ.R:=.le (.mul (2) (.k 32)) (.v 12)
private noncomputable def fg73r509:FQ.R:=.le (.mul (6) (.k 32)) (.v 13)
private noncomputable def fg73r510:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 7)
private noncomputable def fg73r511:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r512:FQ.R:=.le (.mul (4) (.k 32)) (.v 12)
private noncomputable def fg73r513:FQ.R:=.le (.mul (30) (.k 32)) (.v 13)
private noncomputable def fg73r514:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def fg73r515:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def fg73r516:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 3)
private noncomputable def fg73r517:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 4)
private noncomputable def fg73r518:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r519:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 13)
private noncomputable def fg73r520:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34911842) (.sub (.v 0) (.v 1))) (.mul (2456046) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (7186716) (.v 3))) (.mul (8130290) (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-3117082) (.sub (.v 7) (.v 5)))) (.mul (2145535) (.v 8))) (.mul (10779273) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-5490316) (.v 10))) (.mul (20) (.v 11))) (.mul (478639) (.v 12))) (.mul (119194) (.v 13))) (.k 0)
private noncomputable def fg73r521:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 7))
private noncomputable def fg73r522:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r523:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fg73r524:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r525:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34911842) (.sub (.v 0) (.v 1))) (.mul (2456046) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (6982769) (.v 3))) (.mul (8334237) (.sub (.v 4) (.v 5)))) (.mul (-5032273) (.v 6))) (.mul (-2950296) (.sub (.v 7) (.v 5)))) (.mul (2585462) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-5653392) (.v 10))) (.mul (20) (.v 11))) (.mul (336105) (.v 12))) (.mul (143634) (.v 13))) (.k 0)
private noncomputable def fg73r526:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fg73r527:FQ.R:=.le (.sub (.v 10) (.k 64)) (.v 8)
private noncomputable def fg73r528:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fg73r529:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 13)
private noncomputable def fg73r530:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fg73r531:FQ.R:=.le (.mul (-15) (.k 64)) (.v 13)
private noncomputable def fg73r532:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fg73r533:FQ.R:=.le (.mul (2) (.k 64)) (.v 12)
private noncomputable def fg73r534:FQ.R:=.le (.mul (6) (.k 64)) (.v 13)
private noncomputable def fg73r535:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r536:FQ.R:=.le (.mul (4) (.k 64)) (.v 12)
private noncomputable def fg73r537:FQ.R:=.le (.mul (30) (.k 64)) (.v 13)
private noncomputable def fg73r538:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def fg73r539:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fg73r540:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r541:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31204381) (.sub (.v 0) (.v 1))) (.mul (15602316) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6043689) (.v 3))) (.mul (6241874) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3962981) (.sub (.v 7) (.v 5)))) (.mul (594662) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (681746) (.v 10))) (.mul (123867) (.v 11))) (.mul (247734) (.v 12))) (.mul (297179) (.v 13))) (.k 0)
private noncomputable def fg73r542:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r543:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31204381) (.sub (.v 0) (.v 1))) (.mul (15602316) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6043698) (.v 3))) (.mul (6241864) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3963022) (.sub (.v 7) (.v 5)))) (.mul (594707) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (742901) (.v 10))) (.mul (123862) (.v 11))) (.mul (247752) (.v 12))) (.mul (297170) (.v 13))) (.k 0)
private noncomputable def fg73r544:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (87223937) (.v 1))) (.mul (-134840195) (.v 2))) (.mul (33166563) (.v 3))) (.mul (34254135) (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-21748435) (.sub (.v 7) (.v 5)))) (.mul (3262315) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (3742280) (.v 10))) (.mul (679639) (.v 11))) (.mul (1359277) (.v 12))) (.mul (1631133) (.v 13))) (.k 0)
private noncomputable def fg73r545:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (87223937) (.v 1))) (.mul (-134840195) (.v 2))) (.mul (33166565) (.v 3))) (.mul (34254132) (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-21748423) (.sub (.v 7) (.v 5)))) (.mul (150000050) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (387933) (.v 10))) (.mul (679645) (.v 11))) (.mul (1359275) (.v 12))) (.mul (1631132) (.v 13))) (.k 0)
private noncomputable def fg73r546:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 13)
private noncomputable def fg73r547:FQ.R:=.le (.v 13) (.k 403)
private noncomputable def fg73r548:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (22557412) (.sub (.v 0) (.v 1))) (.mul (6278831) (.v 1))) (.mul (-25316356) (.v 2))) (.mul (5656995) (.v 3))) (.mul (7001783) (.sub (.v 4) (.v 5)))) (.mul (-4221496) (.v 6))) (.mul (-2346552) (.sub (.v 7) (.v 5)))) (.mul (2155822) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-4830350) (.v 10))) (.mul (20) (.v 11))) (.mul (309362) (.v 12))) (.mul (119765) (.v 13))) (.k 0)
private noncomputable def fg73r549:FQ.R:=.le (.v 3) (.k 12)
private noncomputable def fg73r550:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 3)
private noncomputable def fg73r551:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r552:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r553:FQ.R:=.le (.mul (-9) (.k 64)) (.v 13)
private noncomputable def fg73r554:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r555:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (275626986) (.sub (.v 0) (.v 1))) (.mul (87813618) (.v 1))) (.mul (-134840195) (.v 2))) (.mul (33710274) (.v 3))) (.mul (33710424) (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-5769009) (.sub (.v 7) (.v 5)))) (.mul (19752046) (.v 8))) (.mul (23182935) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-32129864) (.v 10))) (.mul (9480978) (.v 11))) (.mul (2106880) (.v 12))) (.mul (1580160) (.v 13))) (.k 0)
private noncomputable def fg73r556:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r557:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r558:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fg73r559:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def fg73r560:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r561:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r562:FQ.R:=.le (.mul (7) (.k 32)) (.v 13)
private noncomputable def fg73r563:FQ.R:=.le (.mul (15) (.k 32)) (.v 13)
private noncomputable def fg73r564:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fg73r565:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r566:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r567:FQ.R:=.le (.v 13) (.k 810)
private noncomputable def fg73r568:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 13))
private noncomputable def fg73r569:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def fg73r570:FQ.R:=.le (.v 13) (.k 373)
private noncomputable def fg73r571:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fg73r572:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul (2) (.k 0))
private noncomputable def fg73r573:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r574:FQ.R:=.le (.add (.v 14) (.mul (2) (.v 10))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r575:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r576:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def fg73r577:FQ.R:=.le (.mul (-10) (.k 32)) (.v 13)
private noncomputable def fg73r578:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r579:FQ.R:=.le (.v 14) (.mul (2) (.k 32))
private noncomputable def fg73r580:FQ.R:=.le (.v 14) (.mul (3) (.k 32))
private noncomputable def fg73r581:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def fg73r582:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 12)
private noncomputable def fg73r583:FQ.R:=.le (.mul (2) (.k 32)) (.v 10)
private noncomputable def fg73r584:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 14))) (.v 13)
private noncomputable def fg73r585:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r586:FQ.R:=.eq (.v 10) (.mul (3) (.k 32))
private noncomputable def fg73r587:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r588:FQ.R:=.le (.v 14) (.sub (.mul (4) (.v 10)) (.k 32))
private noncomputable def fg73r589:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def fg73r590:FQ.R:=.le (.mul (4) (.v 10)) (.v 14)
private noncomputable def fg73r591:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def fg73r592:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fg73r593:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def fg73r594:FQ.R:=.le (.mul (0) (.k 32)) (.v 13)
private noncomputable def fg73r595:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def fg73r596:FQ.R:=.le (.mul (-13) (.k 32)) (.v 13)
private noncomputable def fg73r597:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def fg73r598:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fg73r599:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fg73r600:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def fg73r601:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fg73r602:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r603:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fg73r604:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def fg73r605:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def fg73r606:FQ.R:=.le (.mul (-9) (.k 32)) (.v 13)
private noncomputable def fg73r607:FQ.R:=.eq (.v 10) (.mul (2) (.k 32))
private noncomputable def fg73r608:FQ.R:=.le (.mul (4) (.k 32)) (.v 10)
private noncomputable def fg73r609:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fg73r610:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fg73r611:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (32402856) (.sub (.v 0) (.v 1))) (.mul (16200099) (.v 1))) (.mul (-25212982) (.v 2))) (.mul (5595685) (.v 3))) (.mul (7011406) (.sub (.v 4) (.v 5)))) (.mul (6939190) (.v 6))) (.mul (-2429754) (.sub (.v 7) (.v 5)))) (.mul (1178919) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2153049) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (20) (.v 12))) (.mul (322372) (.v 13))) (.mul (119611) (.v 14))) (.k 0)
private noncomputable def fg73r612:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fg73r613:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r614:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r615:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def fg73r616:FQ.R:=.le (.mul (-10) (.k 64)) (.v 13)
private noncomputable def fg73r617:FQ.R:=.le (.v 14) (.mul (2) (.k 64))
private noncomputable def fg73r618:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fg73r619:FQ.R:=.le (.v 14) (.mul (3) (.k 64))
private noncomputable def fg73r620:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 15))
private noncomputable def fg73r621:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fg73r622:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 12)
private noncomputable def fg73r623:FQ.R:=.le (.mul (2) (.k 64)) (.v 10)
private noncomputable def fg73r624:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 14))) (.v 13)
private noncomputable def fg73r625:FQ.R:=.le (.v 14) (.sub (.mul (4) (.v 10)) (.k 64))
private noncomputable def fg73r626:FQ.R:=.eq (.v 10) (.mul (3) (.k 64))
private noncomputable def fg73r627:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def fg73r628:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def fg73r629:FQ.R:=.le (.mul (0) (.k 64)) (.v 13)
private noncomputable def fg73r630:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def fg73r631:FQ.R:=.le (.mul (-13) (.k 64)) (.v 13)
private noncomputable def fg73r632:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def fg73r633:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r634:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fg73r635:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fg73r636:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fg73r637:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fg73r638:FQ.R:=.eq (.v 10) (.mul (2) (.k 64))
private noncomputable def fg73r639:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fg73r640:FQ.R:=.le (.mul (4) (.k 64)) (.v 10)
private noncomputable def fg73r641:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fg73r642:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fg73r643:FQ.R:=.le (.mul (0) (.v 14)) (.v 13)
private noncomputable def fg73r644:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fg73r645:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fg73r646:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fg73r647:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fg73r648:FQ.R:=.le (.mul (2) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r649:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fg73r650:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fg73r651:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fg73r652:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fg73r653:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fg73r654:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r655:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34805262) (.sub (.v 0) (.v 1))) (.mul (2399847) (.v 1))) (.mul (-30426064) (.v 2))) (.mul (7331990) (.v 3))) (.mul (7881642) (.sub (.v 4) (.v 5)))) (.mul (-15213032) (.v 6))) (.mul (-4595526) (.sub (.v 7) (.v 5)))) (.mul (2357837) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1054845) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (20) (.v 12))) (.mul (586583) (.v 13))) (.mul (237155) (.v 14))) (.k 0)
private noncomputable def fg73r656:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def fg73r657:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fg73r658:FQ.R:=.le (.mul (-8) (.k 32)) (.v 14)
private noncomputable def fg73r659:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def fg73r660:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r661:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r662:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fg73r663:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fg73r664:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 14))) (.v 13)
private noncomputable def fg73r665:FQ.R:=.le (.mul (3) (.k 32)) (.v 13)
private noncomputable def fg73r666:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fg73r667:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (69400428) (.sub (.v 0) (.v 1))) (.mul (29696908) (.v 1))) (.mul (-38972872) (.v 2))) (.mul (7330552) (.v 3))) (.mul (24161883) (.sub (.v 4) (.v 5)))) (.mul (-11020369) (.v 6))) (.mul (-10233386) (.sub (.v 7) (.v 5)))) (.mul (-6120820) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3328937) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (1597886) (.v 12))) (.mul (765644) (.v 13))) (.mul (266311) (.v 14))) (.k 0)
private noncomputable def fg73r668:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fg73r669:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r670:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fg73r671:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r672:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r673:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fg73r674:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r675:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fg73r676:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r677:FQ.R:=.le (.v 15) (.mul (2) (.k 32))
private noncomputable def fg73r678:FQ.R:=.le (.v 15) (.mul (3) (.k 32))
private noncomputable def fg73r679:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 12)
private noncomputable def fg73r680:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 15))) (.v 13)
private noncomputable def fg73r681:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fg73r682:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fg73r683:FQ.R:=.le (.v 3) (.k 20)
private noncomputable def fg73r684:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (32402856) (.sub (.v 0) (.v 1))) (.mul (16200099) (.v 1))) (.mul (-25212982) (.v 2))) (.mul (5595685) (.v 3))) (.mul (7011406) (.sub (.v 4) (.v 5)))) (.mul (6939190) (.v 6))) (.mul (-2429754) (.sub (.v 7) (.v 5)))) (.mul (1178919) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2153049) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-4877768) (.v 12))) (.mul (20) (.v 13))) (.mul (322372) (.v 14))) (.mul (119611) (.v 15))) (.k 0)
private noncomputable def fg73r685:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def fg73r686:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def fg73r687:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r688:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 12))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r689:FQ.R:=.le (.sub (.add (.mul (2) (.v 12)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r690:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def fg73r691:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def fg73r692:FQ.R:=.le (.mul (2) (.k 64)) (.v 14)
private noncomputable def fg73r693:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def fg73r694:FQ.R:=.le (.mul (4) (.k 64)) (.v 14)
private noncomputable def fg73r695:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def fg73r696:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def fg73r697:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def fg73r698:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fg73r699:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fg73r700:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fg73r701:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fg73r702:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def fg73r703:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def fg73r704:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def fg73r705:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fg73r706:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fg73r707:FQ.R:=.le (.v 15) (.mul (2) (.k 64))
private noncomputable def fg73r708:FQ.R:=.le (.v 15) (.mul (3) (.k 64))
private noncomputable def fg73r709:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 12)
private noncomputable def fg73r710:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 15))) (.v 13)
private noncomputable def fg73r711:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fg73r712:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fg73r713:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31204381) (.sub (.v 0) (.v 1))) (.mul (15602316) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6043689) (.v 3))) (.mul (6241874) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3962981) (.sub (.v 7) (.v 5)))) (.mul (594662) (.v 8))) (.mul (15672942) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-3021694) (.v 10))) (.mul (681746) (.v 11))) (.mul (123867) (.v 12))) (.mul (247734) (.v 13))) (.mul (297179) (.v 14))) (.k 0)
private noncomputable def fg73r714:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def fg73r715:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def fg73r716:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def fg73r717:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def fg73r718:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r719:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 15)
private noncomputable def fg73r720:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def fg73r721:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def fg73r722:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 8)
private noncomputable def fg73r723:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r724:FQ.R:=.le (.mul (3) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r725:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def fg73r726:FQ.R:=.le (.mul (4) (.v 15)) (.v 12)
private noncomputable def fg73r727:FQ.R:=.le (.mul (3) (.v 15)) (.v 13)
private noncomputable def fg73r728:FQ.R:=.le (.mul (6) (.v 15)) (.v 14)
private noncomputable def fg73r729:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def fg73r730:FQ.R:=.le (.mul (0) (.v 15)) (.v 14)
private noncomputable def fg73r731:FQ.R:=.le (.mul (7) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r732:FQ.R:=.le (.mul (8) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r733:FQ.R:=.eq (.v 10) (.mul (2) (.v 15))
private noncomputable def fg73r734:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def fg73r735:FQ.R:=.le (.mul (11) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r736:FQ.R:=.eq (.v 10) (.mul (3) (.v 15))
private noncomputable def fg73r737:FQ.R:=.le (.mul (17) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r738:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31204381) (.sub (.v 0) (.v 1))) (.mul (15602316) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6043698) (.v 3))) (.mul (6241864) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3963022) (.sub (.v 7) (.v 5)))) (.mul (594707) (.v 8))) (.mul (18403019) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-3021671) (.v 10))) (.mul (742901) (.v 11))) (.mul (123862) (.v 12))) (.mul (247752) (.v 13))) (.mul (297170) (.v 14))) (.k 0)
private noncomputable def fg73r739:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def fg73r740:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (87223937) (.v 1))) (.mul (-134840195) (.v 2))) (.mul (33166563) (.v 3))) (.mul (34254135) (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-21748435) (.sub (.v 7) (.v 5)))) (.mul (3262315) (.v 8))) (.mul (85906367) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-16583131) (.v 10))) (.mul (3742280) (.v 11))) (.mul (679639) (.v 12))) (.mul (1359277) (.v 13))) (.mul (1631133) (.v 14))) (.k 0)
private noncomputable def fg73r741:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150000450) (.sub (.v 0) (.v 1))) (.mul (87223937) (.v 1))) (.mul (-134840195) (.v 2))) (.mul (33166565) (.v 3))) (.mul (34254132) (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-21748423) (.sub (.v 7) (.v 5)))) (.mul (150000050) (.v 8))) (.mul (85907344) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-16583148) (.v 10))) (.mul (387933) (.v 11))) (.mul (679645) (.v 12))) (.mul (1359275) (.v 13))) (.mul (1631132) (.v 14))) (.k 0)
private noncomputable def fg73r742:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34805262) (.sub (.v 0) (.v 1))) (.mul (2399847) (.v 1))) (.mul (-30426064) (.v 2))) (.mul (7331990) (.v 3))) (.mul (7881642) (.sub (.v 4) (.v 5)))) (.mul (-15213032) (.v 6))) (.mul (-4595526) (.sub (.v 7) (.v 5)))) (.mul (2357837) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1054845) (.v 11))) (.mul (35141889) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-4480678) (.v 12))) (.mul (20) (.v 13))) (.mul (586583) (.v 14))) (.mul (237155) (.v 15))) (.k 0)
private noncomputable def fg73r743:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def fg73r744:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fg73r745:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fg73r746:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r747:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fg73r748:FQ.R:=.le (.mul (-12) (.k 32)) (.v 15)
private noncomputable def fg73r749:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 17))
private noncomputable def fg73r750:FQ.R:=.le (.mul (2) (.add (.k 17) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r751:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 15)
private noncomputable def fg73r752:FQ.R:=.le (.mul (5) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r753:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def fg73r754:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fg73r755:FQ.R:=.le (.mul (4) (.k 32)) (.v 14)
private noncomputable def fg73r756:FQ.R:=.le (.mul (9) (.k 32)) (.v 15)
private noncomputable def fg73r757:FQ.R:=.le (.mul (-9) (.k 32)) (.v 15)
private noncomputable def fg73r758:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def fg73r759:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def fg73r760:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 14))
private noncomputable def fg73r761:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fg73r762:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r763:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def fg73r764:FQ.R:=.le (.v 4) (.k 25)
private noncomputable def fg73r765:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fg73r766:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def fg73r767:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fg73r768:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fg73r769:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fg73r770:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fg73r771:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def fg73r772:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r773:FQ.R:=.le (.mul (-8) (.k 32)) (.v 15)
private noncomputable def fg73r774:FQ.R:=.eq (.v 12) (.mul (2) (.k 32))
private noncomputable def fg73r775:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 32))
private noncomputable def fg73r776:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 32))
private noncomputable def fg73r777:FQ.R:=.le (.mul (11) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r778:FQ.R:=.eq (.v 12) (.mul (3) (.k 32))
private noncomputable def fg73r779:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 32))
private noncomputable def fg73r780:FQ.R:=.le (.mul (17) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r781:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def fg73r782:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (86774549) (.sub (.v 0) (.v 1))) (.mul (38383218) (.v 1))) (.mul (-47500848) (.v 2))) (.mul (14066687) (.v 3))) (.mul (24316731) (.sub (.v 4) (.v 5)))) (.mul (-27838845) (.v 6))) (.mul (-13772407) (.sub (.v 7) (.v 5)))) (.mul (-5271987) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1649294) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (20) (.v 12))) (.mul (574557) (.v 13))) (.mul (460158) (.v 14))) (.mul (673916) (.v 15))) (.k 0)
private noncomputable def fg73r783:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r784:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fg73r785:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r786:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 3)))
private noncomputable def fg73r787:FQ.R:=.le (.mul (64) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r788:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 33))
private noncomputable def fg73r789:FQ.R:=.le (.mul (2) (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r790:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r791:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (69400428) (.sub (.v 0) (.v 1))) (.mul (29696908) (.v 1))) (.mul (-38972872) (.v 2))) (.mul (7330552) (.v 3))) (.mul (24161883) (.sub (.v 4) (.v 5)))) (.mul (-11020369) (.v 6))) (.mul (-10233386) (.sub (.v 7) (.v 5)))) (.mul (-6120820) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3328937) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-7057190) (.v 12))) (.mul (1597886) (.v 13))) (.mul (765644) (.v 14))) (.mul (266311) (.v 15))) (.k 0)
private noncomputable def fg73r792:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r793:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r794:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r795:FQ.R:=.le (.mul (7) (.k 64)) (.v 15)
private noncomputable def fg73r796:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 7)
private noncomputable def fg73r797:FQ.R:=.le (.mul (15) (.k 64)) (.v 15)
private noncomputable def fg73r798:FQ.R:=.le (.mul (3) (.k 64)) (.v 15)
private noncomputable def fg73r799:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fg73r800:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fg73r801:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def fg73r802:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r803:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r804:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def fg73r805:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def fg73r806:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 14)
private noncomputable def fg73r807:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def fg73r808:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 12)) (.k 64))
private noncomputable def fg73r809:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def fg73r810:FQ.R:=.le (.mul (4) (.v 12)) (.v 16)
private noncomputable def fg73r811:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r812:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fg73r813:FQ.R:=.le (.sub (.v 16) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r814:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def fg73r815:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def fg73r816:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r817:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def fg73r818:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def fg73r819:FQ.R:=.le (.mul (1) (.v 15)) (.v 14)
private noncomputable def fg73r820:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 12)
private noncomputable def fg73r821:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def fg73r822:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def fg73r823:FQ.R:=.le (.add (.mul (-2) (.v 15)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def fg73r824:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r825:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 16)) (.v 4))
private noncomputable def fg73r826:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 15))
private noncomputable def fg73r827:FQ.R:=.le (.mul (-3) (.v 15)) (.v 14)
private noncomputable def fg73r828:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r829:FQ.R:=.le (.k 128) (.v 16)
private noncomputable def fg73r830:FQ.R:=.le (.v 16) (.v 10)
private noncomputable def fg73r831:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def fg73r832:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 16))
private noncomputable def fg73r833:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def fg73r834:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def fg73r835:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 15))
private noncomputable def fg73r836:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fg73r837:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r838:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r839:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r840:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fg73r841:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.v 15))
private noncomputable def fg73r842:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.v 15))
private noncomputable def fg73r843:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.v 15))
private noncomputable def fg73r844:FQ.R:=.le (.sub (.v 10) (.v 16)) (.v 8)
private noncomputable def fg73r845:FQ.R:=.eq (.v 10) (.mul (3) (.v 16))
private noncomputable def fg73r846:FQ.R:=.le (.mul (4) (.v 15)) (.v 8)
private noncomputable def fg73r847:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 15))
private noncomputable def fg73r848:FQ.R:=.le (.neg (.v 15)) (.v 13)
private noncomputable def fg73r849:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.v 15))
private noncomputable def fg73r850:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fg73r851:FQ.R:=.le (.mul (-5) (.k 32)) (.v 15)
private noncomputable def fg73r852:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def fg73r853:FQ.R:=.le (.mul (2) (.k 32)) (.v 14)
private noncomputable def fg73r854:FQ.R:=.le (.mul (2) (.k 32)) (.v 15)
private noncomputable def fg73r855:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def fg73r856:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 14)
private noncomputable def fg73r857:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 16))) (.v 15)
private noncomputable def fg73r858:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (86774549) (.sub (.v 0) (.v 1))) (.mul (38383218) (.v 1))) (.mul (-47500848) (.v 2))) (.mul (14066687) (.v 3))) (.mul (24316731) (.sub (.v 4) (.v 5)))) (.mul (-27838845) (.v 6))) (.mul (-13772407) (.sub (.v 7) (.v 5)))) (.mul (-5271987) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1649294) (.v 11))) (.mul (16911715) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-7722151) (.v 12))) (.mul (20) (.v 13))) (.mul (574557) (.v 14))) (.mul (460158) (.v 15))) (.mul (673916) (.v 16))) (.k 0)
private noncomputable def fg73r859:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r860:FQ.R:=.le (.mul (-6) (.k 64)) (.v 16)
private noncomputable def fg73r861:FQ.R:=.le (.mul (6) (.k 64)) (.v 16)
private noncomputable def fg73r862:FQ.R:=.le (.mul (-3) (.k 64)) (.v 16)
private noncomputable def fg73r863:FQ.R:=.le (.neg (.k 64)) (.v 15)
private noncomputable def fg73r864:FQ.R:=.le (.mul (-2) (.k 64)) (.v 16)
private noncomputable def fg73r865:FQ.R:=.le (.mul (0) (.k 64)) (.v 16)
private noncomputable def fg73r866:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fg73r867:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 64))
private noncomputable def fg73r868:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r869:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 2))
private noncomputable def fg73r870:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 64))
private noncomputable def fg73r871:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 64))
private noncomputable def fg73r872:FQ.R:=.le (.mul (11) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r873:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 64))
private noncomputable def fg73r874:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 64))
private noncomputable def fg73r875:FQ.R:=.le (.mul (17) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r876:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fg73r877:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def fg73r878:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 16)
private noncomputable def fg73r879:FQ.R:=.le (.v 16) (.k 391)
private noncomputable def fg73r880:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def fg73r881:FQ.R:=.le (.mul (-4) (.v 16)) (.v 14)
private noncomputable def fg73r882:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r883:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 13)
private noncomputable def fg73r884:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def fg73r885:FQ.R:=.le (.mul (2) (.v 16)) (.v 12)
private noncomputable def fg73r886:FQ.R:=.le (.mul (1) (.v 16)) (.v 14)
private noncomputable def fg73r887:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 12)
private noncomputable def fg73r888:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def fg73r889:FQ.R:=.le (.mul (6) (.v 16)) (.v 14)
private noncomputable def fg73r890:FQ.R:=.le (.mul (2) (.v 16)) (.v 10)
private noncomputable def fg73r891:FQ.R:=.le (.add (.mul (-2) (.v 16)) (.mul (2) (.v 17))) (.v 14)
private noncomputable def fg73r892:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fg73r893:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fg73r894:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def fg73r895:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fg73r896:FQ.R:=.le (.mul (-4) (.k 64)) (.v 16)
private noncomputable def fg73r897:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r898:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r899:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def fg73r900:FQ.R:=.le (.mul (1) (.k 64)) (.v 16)
private noncomputable def fg73r901:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def fg73r902:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fg73r903:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 14)
private noncomputable def fg73r904:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 15)
private noncomputable def fg73r905:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r906:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 17)
private noncomputable def fg73r907:FQ.R:=.le (.v 17) (.k 1031)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩,⟨[fg73r4,fg73r5],[1,1]⟩,⟨[fg73r6,fg73r2],[1,1]⟩,⟨[fg73r7,fg73r8],[1,1]⟩,⟨[fg73r7,fg73r3],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r9,fg73r10,fg73r11],[1,1,1]⟩,⟨[fg73r9,fg73r2,fg73r11],[1,1,1]⟩,⟨[fg73r8,fg73r12,fg73r13],[1,1,1]⟩,⟨[fg73r14,fg73r15,fg73r3],[1,1,1]⟩,⟨[fg73r9,fg73r7,fg73r16],[1,1,1]⟩,⟨[fg73r14,fg73r3,fg73r15],[1,1,1]⟩,⟨[fg73r9,fg73r17,fg73r16],[1,1,1]⟩,⟨[fg73r9,fg73r18,fg73r19],[1,1,1]⟩,⟨[fg73r9,fg73r20,fg73r21],[1,1,1]⟩,⟨[fg73r9,fg73r22,fg73r23],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r24,fg73r25],[1,1]⟩,⟨[fg73r26,fg73r27,fg73r28,fg73r29],[2,1,1,3]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r8,fg73r30,fg73r31,fg73r32,fg73r33],[3,2,1,1,2]⟩,⟨[fg73r8,fg73r34,fg73r35,fg73r36,fg73r37],[2,1,1,3,2]⟩]
private theorem fg73k3:WidePrice73.allOkay73 4 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r38,fg73r39,fg73r40,fg73r41,fg73r42,fg73r43],[8,-4,1,4,4,8]⟩,⟨[fg73r26,fg73r44,fg73r45,fg73r46,fg73r47,fg73r48],[2,2,-1,1,1,4]⟩,⟨[fg73r26,fg73r44,fg73r45,fg73r49,fg73r50,fg73r51],[4,8,-4,1,4,8]⟩,⟨[fg73r26,fg73r52,fg73r53,fg73r54,fg73r55,fg73r56],[1,1,2,1,3,2]⟩,⟨[fg73r57,fg73r58,fg73r59,fg73r60,fg73r61],[1,4,-4,4,4]⟩,⟨[fg73r62,fg73r63,fg73r64,fg73r65,fg73r66],[2,2,-2,2,1]⟩,⟨[fg73r62,fg73r63,fg73r64,fg73r67,fg73r66],[2,2,-2,2,1]⟩,⟨[fg73r26,fg73r52,fg73r68,fg73r54,fg73r69,fg73r70],[4,1,2,1,3,2]⟩,⟨[fg73r8,fg73r71,fg73r72,fg73r73,fg73r74],[1,2,2,1,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 5 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r26,fg73r75,fg73r76,fg73r77,fg73r78],[4,4,4,1,4]⟩,⟨[fg73r26,fg73r79,fg73r80,fg73r81,fg73r82,fg73r83,fg73r84],[6,1,6,6,-7,5,11]⟩,⟨[fg73r8,fg73r85,fg73r86,fg73r87,fg73r88,fg73r59,fg73r89],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r8,fg73r90,fg73r91,fg73r92,fg73r93,fg73r94],[2,1,1,1,-3,1]⟩,⟨[fg73r26,fg73r95,fg73r96,fg73r97,fg73r98,fg73r99,fg73r100],[1,1,4,-2,1,1,3]⟩,⟨[fg73r101,fg73r102,fg73r103,fg73r64,fg73r94],[1,1,1,-5,1]⟩,⟨[fg73r26,fg73r75,fg73r76,fg73r104,fg73r105],[4,4,4,1,4]⟩,⟨[fg73r8,fg73r44,fg73r86,fg73r106,fg73r107,fg73r59,fg73r89],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r8,fg73r90,fg73r108,fg73r109,fg73r110,fg73r111,fg73r112],[5,3,3,3,4,1,6]⟩,⟨[fg73r8,fg73r90,fg73r91,fg73r93,fg73r94,fg73r92],[2,1,1,-3,1,1]⟩,⟨[fg73r101,fg73r102,fg73r64,fg73r94,fg73r103],[1,1,-5,1,1]⟩,⟨[fg73r26,fg73r75,fg73r76,fg73r113,fg73r114],[4,4,4,1,4]⟩,⟨[fg73r26,fg73r115,fg73r116,fg73r117,fg73r118],[2,1,2,1,2]⟩,⟨[fg73r9,fg73r119,fg73r120,fg73r121,fg73r16,fg73r122,fg73r123],[2,1,2,1,2,4,3]⟩,⟨[fg73r26,fg73r75,fg73r76,fg73r124,fg73r78],[4,4,4,1,4]⟩,⟨[fg73r26,fg73r101,fg73r125,fg73r64,fg73r126,fg73r127,fg73r56],[1,1,-1,-1,1,1,3]⟩,⟨[fg73r8,fg73r90,fg73r108,fg73r109,fg73r128,fg73r129,fg73r130],[5,3,3,3,1,-4,6]⟩,⟨[fg73r8,fg73r131,fg73r86,fg73r59,fg73r89,fg73r132,fg73r133],[5,6,-3,-3,1,1,5]⟩,⟨[fg73r8,fg73r90,fg73r134,fg73r135,fg73r136,fg73r137,fg73r138],[19,6,8,2,3,3,12]⟩,⟨[fg73r8,fg73r131,fg73r139,fg73r136,fg73r137,fg73r140,fg73r141],[7,8,2,3,3,6,12]⟩,⟨[fg73r8,fg73r131,fg73r139,fg73r136,fg73r137,fg73r142,fg73r143],[19,8,2,3,3,6,12]⟩]
private theorem fg73k5:WidePrice73.allOkay73 6 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r26,fg73r144,fg73r145,fg73r96,fg73r146,fg73r147,fg73r148,fg73r149],[3,3,5,6,1,-1,1,9]⟩,⟨[fg73r8,fg73r150,fg73r96,fg73r151,fg73r152,fg73r153,fg73r154,fg73r94],[3,1,2,-1,1,3,-5,-1]⟩,⟨[fg73r26,fg73r155,fg73r156,fg73r157,fg73r158,fg73r159],[3,3,1,2,1,2]⟩,⟨[fg73r8,fg73r150,fg73r96,fg73r151,fg73r152,fg73r154,fg73r94,fg73r153],[3,1,2,-1,1,-5,-1,3]⟩,⟨[fg73r26,fg73r90,fg73r160,fg73r161,fg73r162,fg73r163,fg73r164],[1,3,4,3,1,3,3]⟩,⟨[fg73r8,fg73r90,fg73r108,fg73r165,fg73r157,fg73r166,fg73r167,fg73r168],[2,3,3,1,3,2,3,3]⟩,⟨[fg73r26,fg73r144,fg73r169,fg73r110,fg73r170,fg73r171,fg73r172,fg73r173],[3,2,3,4,1,1,3,6]⟩,⟨[fg73r26,fg73r144,fg73r155,fg73r174,fg73r166,fg73r175,fg73r176,fg73r177],[20,8,12,4,16,5,4,20]⟩,⟨[fg73r26,fg73r144,fg73r160,fg73r178,fg73r179,fg73r180,fg73r181,fg73r182],[6,1,2,5,2,3,3,3]⟩,⟨[fg73r26,fg73r183,fg73r96,fg73r97,fg73r184,fg73r98,fg73r185,fg73r186],[8,4,8,-4,3,8,4,12]⟩,⟨[fg73r26,fg73r144,fg73r134,fg73r178,fg73r187,fg73r188,fg73r189,fg73r190],[5,3,6,2,-5,1,5,9]⟩,⟨[fg73r8,fg73r150,fg73r191,fg73r192,fg73r154,fg73r94,fg73r193,fg73r194],[3,1,-1,1,-5,-1,-2,3]⟩,⟨[fg73r26,fg73r52,fg73r68,fg73r195,fg73r196,fg73r197,fg73r198,fg73r199],[8,3,6,1,3,4,6,9]⟩,⟨[fg73r26,fg73r52,fg73r68,fg73r195,fg73r196,fg73r197,fg73r200,fg73r70],[8,3,6,1,3,4,9,6]⟩,⟨[fg73r26,fg73r155,fg73r156,fg73r157,fg73r159,fg73r158],[3,3,1,2,2,1]⟩]
private theorem fg73k6:WidePrice73.allOkay73 7 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r202,fg73r203,fg73r204,fg73r205],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r202,fg73r203,fg73r204,fg73r206],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r207,fg73r203,fg73r204,fg73r208],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r207,fg73r203,fg73r204,fg73r209],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r8,fg73r210,fg73r211,fg73r53,fg73r212,fg73r213,fg73r214,fg73r215],[14,4,12,8,-3,6,6,12]⟩,⟨[fg73r26,fg73r183,fg73r216,fg73r217,fg73r218,fg73r219,fg73r220],[3,1,3,1,2,2,1]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r221,fg73r222,fg73r223,fg73r224,fg73r225,fg73r226],[16,8,2,2,4,-2,1,1,6]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r207,fg73r204,fg73r227,fg73r228],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r26,fg73r144,fg73r155,fg73r156,fg73r157,fg73r166,fg73r229,fg73r230],[12,8,4,4,12,8,-3,12]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r231,fg73r232,fg73r233,fg73r234],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r231,fg73r232,fg73r233,fg73r235],[14,6,1,2,2,5,-1,2,2]⟩,⟨[fg73r26,fg73r44,fg73r236,fg73r237,fg73r238,fg73r239,fg73r214,fg73r181,fg73r164],[16,16,16,3,-4,1,2,13,12]⟩,⟨[fg73r8,fg73r210,fg73r211,fg73r53,fg73r212,fg73r214,fg73r213,fg73r215],[14,4,12,8,-3,6,6,12]⟩,⟨[fg73r8,fg73r210,fg73r211,fg73r53,fg73r240,fg73r213,fg73r214,fg73r177],[14,4,12,8,3,6,6,12]⟩,⟨[fg73r26,fg73r183,fg73r216,fg73r217,fg73r218,fg73r241,fg73r242,fg73r185,fg73r243],[3,3,3,1,6,8,6,3,2]⟩,⟨[fg73r8,fg73r90,fg73r108,fg73r244,fg73r222,fg73r245,fg73r246,fg73r247,fg73r248],[7,5,5,5,6,-5,1,9,5]⟩,⟨[fg73r26,fg73r155,fg73r156,fg73r157,fg73r166,fg73r249,fg73r250,fg73r28],[12,12,4,12,8,3,12,8]⟩,⟨[fg73r8,fg73r210,fg73r211,fg73r251,fg73r68,fg73r213,fg73r214,fg73r252],[7,2,6,3,4,3,3,6]⟩,⟨[fg73r26,fg73r131,fg73r236,fg73r253,fg73r214,fg73r254,fg73r255,fg73r256,fg73r257],[7,6,7,-5,2,1,7,5,16]⟩,⟨[fg73r26,fg73r155,fg73r258,fg73r259,fg73r214,fg73r260,fg73r261,fg73r28,fg73r262],[14,14,5,8,4,2,2,12,10]⟩]
private theorem fg73k7:WidePrice73.allOkay73 8 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r8,fg73r90,fg73r108,fg73r109,fg73r263,fg73r264,fg73r265,fg73r266,fg73r267,fg73r268],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r26,fg73r90,fg73r145,fg73r269,fg73r202,fg73r270,fg73r271,fg73r272,fg73r273,fg73r274],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[fg73r8,fg73r90,fg73r145,fg73r275,fg73r202,fg73r276,fg73r272,fg73r277,fg73r278],[7,5,2,2,6,-3,1,1,3]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r279,fg73r280,fg73r281,fg73r282,fg73r283],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[fg73r26,fg73r144,fg73r145,fg73r109,fg73r201,fg73r279,fg73r280,fg73r281,fg73r282,fg73r284],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[fg73r8,fg73r90,fg73r108,fg73r109,fg73r263,fg73r264,fg73r285,fg73r266,fg73r286,fg73r287],[5,7,3,3,1,1,6,-3,1,5]⟩,⟨[fg73r26,fg73r90,fg73r145,fg73r269,fg73r279,fg73r270,fg73r271,fg73r288,fg73r289,fg73r290],[7,3,1,1,6,3,-3,1,8,3]⟩,⟨[fg73r26,fg73r155,fg73r191,fg73r291,fg73r292,fg73r293,fg73r294,fg73r295,fg73r296,fg73r297],[7,7,3,4,10,2,1,7,3,8]⟩,⟨[fg73r26,fg73r90,fg73r298,fg73r191,fg73r291,fg73r292,fg73r299,fg73r300,fg73r301,fg73r302],[19,21,21,60,20,120,1,1,100,55]⟩]
private theorem fg73k8:WidePrice73.allOkay73 9 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r26,fg73r90,fg73r169,fg73r110,fg73r303,fg73r304,fg73r305,fg73r306,fg73r307,fg73r308,fg73r164],[19,21,45,80,21,-40,-10,1,45,1,100]⟩,⟨[fg73r26,fg73r155,fg73r191,fg73r291,fg73r292,fg73r293,fg73r309,fg73r294,fg73r295,fg73r310,fg73r296],[1169,1169,365,320,1206,238,16,119,529,16,285]⟩,⟨[fg73r26,fg73r155,fg73r191,fg73r291,fg73r292,fg73r293,fg73r309,fg73r294,fg73r295,fg73r296,fg73r311],[1169,1169,365,320,1206,238,16,119,529,285,16]⟩]
private theorem fg73k9:WidePrice73.allOkay73 10 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r312,fg73r313,fg73r314,fg73r145,fg73r315,fg73r316,fg73r317,fg73r318,fg73r319,fg73r320,fg73r321,fg73r322,fg73r323],[3,452478,11074977,2198920,2016084,2016834,1008567,179233,931178,179233,674556,562614,15002220822]⟩,⟨[fg73r312,fg73r313,fg73r314,fg73r145,fg73r315,fg73r263,fg73r317,fg73r324,fg73r325,fg73r319,fg73r322,fg73r326],[2,301652,6933614,8514386,4033168,1794260,2016934,10000851611,628937,740274,-969480,4033668]⟩,⟨[fg73r312,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r325,fg73r319,fg73r322,fg73r327,fg73r28,fg73r243],[2,301652,6933614,700,2016934,10000851611,628937,740274,1047454,2017134,3586518,222674]⟩,⟨[fg73r312,fg73r313,fg73r314,fg73r316,fg73r317,fg73r324,fg73r325,fg73r320,fg73r322,fg73r328,fg73r327,fg73r28,fg73r329],[2,301652,6933614,2016584,350,10000851611,628937,740274,-433444,740274,1275810,3585118,1258224]⟩,⟨[fg73r312,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r319,fg73r322,fg73r328,fg73r154,fg73r330,fg73r137,fg73r331],[1,150826,3466807,350,1008467,5000740274,370137,-1493407,1008567,1793259,1008567,628937,1905797]⟩,⟨[fg73r312,fg73r313,fg73r314,fg73r315,fg73r316,fg73r317,fg73r324,fg73r325,fg73r319,fg73r320,fg73r322,fg73r332,fg73r333],[6,904956,20800842,3585118,4257193,1793609,30002554833,1886811,1550247,670575,4941077,4262899,2466737]⟩,⟨[fg73r312,fg73r313,fg73r314,fg73r315,fg73r316,fg73r334,fg73r325,fg73r319,fg73r320,fg73r335,fg73r336,fg73r337,fg73r338],[2,301652,7718656,2016434,2016934,20001703222,10001480548,628937,111337,785042,111337,1009418,484840]⟩,⟨[fg73r312,fg73r313,fg73r314,fg73r145,fg73r315,fg73r316,fg73r317,fg73r334,fg73r325,fg73r319,fg73r339,fg73r340],[1,150826,3466807,448377,896880,672278,336189,10000851611,5000740274,370137,224852,206195]⟩,⟨[fg73r341,fg73r313,fg73r26,fg73r342,fg73r90,fg73r317,fg73r343,fg73r334,fg73r325,fg73r335,fg73r337,fg73r28],[1,9472589,250,3693709,1348336,12276081,2887888,10004418238,4994224224,9290281,9651194,67789830]⟩,⟨[fg73r341,fg73r313,fg73r26,fg73r316,fg73r324,fg73r334,fg73r344,fg73r154,fg73r345,fg73r331,fg73r214,fg73r346],[1,9472589,33453255,10927745,4994224224,15969790,39326998,56820720,9290281,28410960,38604974,2887888]⟩,⟨[fg73r347,fg73r313,fg73r26,fg73r145,fg73r90,fg73r317,fg73r334,fg73r319,fg73r320,fg73r335,fg73r336,fg73r322,fg73r323],[2,110167692,502,504107960,123444682,98923362,98922064,649,5383403,554207156,5383403,-232787138,10010768104]⟩,⟨[fg73r347,fg73r313,fg73r26,fg73r145,fg73r90,fg73r324,fg73r334,fg73r319,fg73r321,fg73r339,fg73r322,fg73r214],[1,55083846,331948913,54207256,12260660,5005384052,603668188,2692026,277103578,98923362,-116393569,430872024]⟩,⟨[fg73r347,fg73r313,fg73r145,fg73r90,fg73r324,fg73r334,fg73r320,fg73r348,fg73r335,fg73r344,fg73r328,fg73r349,fg73r350],[1,55083846,710925357,12260660,5005384052,49461032,2692026,116393569,329256887,218008957,2692026,119085846,168546878]⟩,⟨[fg73r347,fg73r313,fg73r351,fg73r26,fg73r145,fg73r90,fg73r317,fg73r324,fg73r334,fg73r320,fg73r322,fg73r328,fg73r352],[1,55083846,183837944,2692277,70906764,154987326,142726666,5005384052,49461032,2692026,67444375,2692026,93265634]⟩,⟨[fg73r347,fg73r313,fg73r26,fg73r90,fg73r317,fg73r324,fg73r334,fg73r320,fg73r348,fg73r336,fg73r322,fg73r352,fg73r353],[6,330503076,604307858,672487222,598923262,30032304312,296766192,394231179,604306352,394231179,-94055062,1058315116,378079023]⟩,⟨[fg73r347,fg73r313,fg73r351,fg73r26,fg73r145,fg73r90,fg73r317,fg73r324,fg73r334,fg73r322,fg73r352,fg73r354],[1,55083846,188324654,251,74496132,155884668,143624008,5005384052,49461032,71931085,88778924,2692026]⟩,⟨[fg73r347,fg73r313,fg73r314,fg73r26,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r320,fg73r335,fg73r336,fg73r355],[2,110167692,2596,502,504107960,123443384,98922064,20120458272,10010768104,5384052,554209752,5384052,116394867]⟩,⟨[fg73r347,fg73r313,fg73r351,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r319,fg73r348,fg73r339,fg73r356],[2,110167692,376649810,326549610,311769336,287248016,20120458272,10010768104,5384052,177557346,177557848,160710009]⟩]
private theorem fg73k10:WidePrice73.allOkay73 12 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r357,fg73r358,fg73r145,fg73r315,fg73r316,fg73r317,fg73r324,fg73r359,fg73r348,fg73r321,fg73r322,fg73r313,fg73r360,fg73r361],[3,3214044,11681508,750,24468698,5531602,60,8935492,11061404,3403890,-364579,731280,178551,15000000000]⟩,⟨[fg73r357,fg73r358,fg73r145,fg73r315,fg73r263,fg73r317,fg73r324,fg73r362,fg73r359,fg73r363,fg73r322,fg73r313,fg73r360,fg73r326],[1,1071348,50561972,19999850,4469098,10000100,20,4998865370,7800262,1134630,-8277759,243760,59517,24468698]⟩,⟨[fg73r357,fg73r358,fg73r26,fg73r316,fg73r324,fg73r362,fg73r359,fg73r334,fg73r321,fg73r322,fg73r313,fg73r360,fg73r327,fg73r243],[1,1071348,350,10000100,20,5000000000,3081123,7169018,4719139,1722341,243760,59517,5531602,5531002]⟩,⟨[fg73r357,fg73r358,fg73r315,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r322,fg73r313,fg73r360,fg73r327,fg73r329,fg73r197],[3,3214044,9437578,25280986,4719314,60,14996596110,3403890,447709,731280,178551,2436864,11527094,23400786]⟩,⟨[fg73r357,fg73r358,fg73r145,fg73r316,fg73r324,fg73r362,fg73r363,fg73r348,fg73r335,fg73r322,fg73r313,fg73r360,fg73r329,fg73r364],[1,1071348,7156178,10000100,20,4998865370,1134630,5531252,5531602,-3809261,243760,59517,2269260,3262592]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r314,fg73r145,fg73r315,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r366,fg73r367],[4,4285392,975040,2400,46778792,22125008,40000400,80,40009077040,20000000000,9077040,22126408,1666649,238068]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r315,fg73r316,fg73r324,fg73r334,fg73r363,fg73r368,fg73r348,fg73r344,fg73r339,fg73r369,fg73r370],[4,4285392,975040,1000,40000400,80,40009773836,20000000000,18850876,31201048,3275532,9077040,238068,1372853]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r314,fg73r316,fg73r317,fg73r324,fg73r368,fg73r348,fg73r344,fg73r369,fg73r371,fg73r372,fg73r361],[12,12856176,2925120,3000,109530568,10470632,240,27231120,55904392,7736208,714204,37701752,5306879,60000000000]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r314,fg73r145,fg73r317,fg73r324,fg73r362,fg73r363,fg73r348,fg73r369,fg73r371,fg73r372,fg73r326],[4,4285392,975040,97875792,202247888,40000400,80,19995461480,4538520,79999400,238068,49077440,10896507,97874792]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r315,fg73r316,fg73r324,fg73r362,fg73r344,fg73r339,fg73r369,fg73r371,fg73r154,fg73r137,fg73r345],[1,1071348,243760,6427659,10000100,20,5000000000,5531602,896407,59517,1372853,-8052585,2269260,6427409]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r315,fg73r316,fg73r324,fg73r362,fg73r363,fg73r344,fg73r369,fg73r371,fg73r372,fg73r327,fg73r373],[12,12856176,2925120,37750312,120001200,240,59986384440,13615560,37754512,714204,93603144,2689221,28624712,66372024]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r90,fg73r316,fg73r324,fg73r362,fg73r363,fg73r348,fg73r344,fg73r369,fg73r372,fg73r374,fg73r214],[4,4285392,975040,27926416,67926816,80,19995461480,4538520,31201048,3276032,238068,5609001,27927416,18850376]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r145,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r348,fg73r375,fg73r369,fg73r374,fg73r349],[4,4285392,975040,55852832,24399176,15601224,80,19995461480,4538520,31201048,1372603,238068,1000,24677264]⟩,⟨[fg73r376,fg73r358,fg73r316,fg73r317,fg73r324,fg73r359,fg73r334,fg73r348,fg73r321,fg73r335,fg73r322,fg73r313,fg73r360,fg73r361],[6,12873210,179038072,15696704,120,15698507,30075642,31389808,30077445,14732676,-11726888,2871834,715164,30000000000]⟩,⟨[fg73r376,fg73r358,fg73r314,fg73r145,fg73r263,fg73r317,fg73r324,fg73r362,fg73r363,fg73r348,fg73r322,fg73r313,fg73r360,fg73r326],[1,2145535,47139140,161645919,37469004,32455796,20,4997493396,2506604,62455546,-29338714,478639,119194,87063590]⟩,⟨[fg73r376,fg73r358,fg73r26,fg73r316,fg73r324,fg73r362,fg73r359,fg73r334,fg73r321,fg73r322,fg73r313,fg73r360,fg73r243,fg73r327],[2,4291070,4912092,64911592,40,10000000000,1,51239206,30632811,6234164,957278,238388,20606396,20607596]⟩,⟨[fg73r376,fg73r358,fg73r315,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r322,fg73r313,fg73r360,fg73r329,fg73r28,fg73r197],[3,6436605,13239458,87063590,10303798,60,14992480188,7519812,-952552,1435917,357582,25343422,37443783,45949218]⟩,⟨[fg73r376,fg73r358,fg73r316,fg73r324,fg73r362,fg73r363,fg73r348,fg73r335,fg73r322,fg73r313,fg73r360,fg73r329,fg73r28,fg73r364],[1,2145535,32455796,20,4997493396,2506604,7847752,10303798,-7186716,478639,119194,5013208,2177463,2835144]⟩,⟨[fg73r376,fg73r358,fg73r365,fg73r314,fg73r145,fg73r315,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r366,fg73r367],[1,2145535,478639,600,7848953,7847752,32455796,20,10005013208,5000000000,5013208,10303798,723933,119194]⟩,⟨[fg73r376,fg73r358,fg73r365,fg73r351,fg73r316,fg73r324,fg73r334,fg73r363,fg73r368,fg73r348,fg73r344,fg73r339,fg73r369,fg73r370],[2,4291070,957278,4910892,64911592,40,19992809329,10000000000,2835745,25721920,17771851,10026416,238388,1442877]⟩,⟨[fg73r376,fg73r358,fg73r365,fg73r351,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r348,fg73r369,fg73r371,fg73r372,fg73r28],[3,6436605,1435917,7366338,87063590,10303798,60,29984960376,15000000000,13239458,357582,25343422,4171540,37443783]⟩,⟨[fg73r376,fg73r358,fg73r365,fg73r26,fg73r316,fg73r324,fg73r362,fg73r375,fg73r369,fg73r154,fg73r377,fg73r137,fg73r345,fg73r378],[2,4291070,957278,4912092,64911592,40,10000000000,1442877,238388,61265622,15317006,10026416,30632812,25343422]⟩,⟨[fg73r376,fg73r358,fg73r365,fg73r315,fg73r316,fg73r324,fg73r362,fg73r344,fg73r375,fg73r369,fg73r154,fg73r137,fg73r345,fg73r379],[2,4291070,957278,15695504,64911592,40,10000000000,20607596,1442877,238388,-5671490,10026416,30632812,10026416]⟩,⟨[fg73r380,fg73r358,fg73r314,fg73r315,fg73r263,fg73r316,fg73r317,fg73r324,fg73r334,fg73r321,fg73r322,fg73r313,fg73r360,fg73r361],[6,15512772,9474543,24995984,12501595,174868646,19866130,120,47032716,39668181,-2164354,2016630,861804,30000000000]⟩,⟨[fg73r380,fg73r358,fg73r145,fg73r315,fg73r263,fg73r317,fg73r324,fg73r362,fg73r359,fg73r363,fg73r322,fg73r313,fg73r360,fg73r326],[2,5170924,323291838,124911092,65614928,64911592,40,9994616059,10064546,5383941,-59011000,672210,287268,174868646]⟩,⟨[fg73r380,fg73r358,fg73r263,fg73r316,fg73r324,fg73r362,fg73r359,fg73r363,fg73r335,fg73r322,fg73r313,fg73r360,fg73r327,fg73r28],[2,5170924,5615428,64911592,40,9994616059,5152454,5383941,4912092,988500,672210,287268,14954038,51441438]⟩,⟨[fg73r380,fg73r358,fg73r381,fg73r314,fg73r315,fg73r263,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r382,fg73r367],[4,10341848,1344420,26182492,29908076,14956440,129823184,80,39991622884,20000000000,6579324,39732260,1811945,574536]⟩,⟨[fg73r380,fg73r358,fg73r381,fg73r315,fg73r316,fg73r324,fg73r334,fg73r363,fg73r368,fg73r348,fg73r344,fg73r339,fg73r369,fg73r383],[4,10341848,1344420,31314748,129823184,80,39982652794,20000000000,4188558,20129092,35543702,21535764,574536,2014341]⟩,⟨[fg73r380,fg73r358,fg73r381,fg73r315,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r348,fg73r369,fg73r384,fg73r385,fg73r378],[2,5170924,672210,15657374,53881973,11029619,40,19989232118,10000000000,1489772,287268,8574774,1136523,13222727]⟩,⟨[fg73r380,fg73r358,fg73r381,fg73r26,fg73r316,fg73r324,fg73r334,fg73r363,fg73r386,fg73r348,fg73r387,fg73r369,fg73r388,fg73r379],[4,10341848,1344420,29953276,129823184,80,40019598364,20000000000,41134128,20129092,2014341,574536,39732260,61268024]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r263,fg73r316,fg73r317,fg73r334,fg73r325,fg73r319,fg73r390,fg73r391,fg73r337],[1,150826,2643278,57782,131083,766047,242420,10000851611,5000740274,370137,50,823579,281307]⟩,⟨[fg73r389,fg73r145,fg73r317,fg73r334,fg73r325,fg73r319,fg73r392,fg73r393,fg73r390,fg73r391,fg73r394,fg73r395,fg73r396,fg73r397],[8,23939954,4695206,80006812888,40005922192,12350708,9389612,1206608,23358762,12760142,1686265,-11075877,4442111,16660979]⟩]
private theorem fg73k11:WidePrice73.allOkay73 13 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r389,fg73r313,fg73r314,fg73r145,fg73r317,fg73r334,fg73r325,fg73r319,fg73r390,fg73r391,fg73r394,fg73r395,fg73r398,fg73r399],[1,150826,2347403,2802973,523727,10000851611,5000740274,370137,484790,1531844,242370,-242370,170020,1047354]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r334,fg73r325,fg73r320,fg73r391,fg73r395,fg73r396,fg73r398,fg73r400,fg73r401],[1,150826,2302535,1793609,1008467,10000851611,5000740274,370137,1793259,370137,76795,628937,740224,638430]⟩,⟨[fg73r389,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r319,fg73r391,fg73r394,fg73r402,fg73r395,fg73r396,fg73r403,fg73r404],[6,49988643,7042209,4809685,60005109666,30004441644,2220822,24942805,4141663,16660979,-4141663,7496828,-9188582,-904956]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r318,fg73r319,fg73r320,fg73r391,fg73r405,fg73r395,fg73r406,fg73r400,fg73r323],[6,904956,13205259,3786389,6050802,1257874,628937,1591885,9501680,1905797,6051402,1454520,4479316,30004441644]⟩,⟨[fg73r389,fg73r313,fg73r145,fg73r316,fg73r324,fg73r325,fg73r319,fg73r392,fg73r390,fg73r391,fg73r395,fg73r407,fg73r406,fg73r408],[2,301652,9845292,2016934,10000851611,628937,1409642,669368,1338836,2685802,-669368,2686502,484840,4247912]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r325,fg73r319,fg73r391,fg73r395,fg73r406,fg73r400,fg73r409,fg73r410],[2,301652,7158790,3587218,2016934,10000851611,628937,740274,3586518,2017134,484840,4034168,3811594,2017134]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r325,fg73r391,fg73r395,fg73r406,fg73r400,fg73r411,fg73r409,fg73r412],[2,301652,3124522,3587218,2016934,10000851611,628937,3586518,1008567,484840,2017034,1008567,785893,740274]⟩,⟨[fg73r389,fg73r313,fg73r26,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r395,fg73r406,fg73r400,fg73r411,fg73r409,fg73r413],[4,603304,14082041,4033868,20001703222,1257874,1480548,9475571,2757408,969680,5514616,3579395,3792608,2302535]⟩,⟨[fg73r389,fg73r313,fg73r26,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r395,fg73r407,fg73r406,fg73r400,fg73r414,fg73r415],[6,904956,10660164,6050802,30002535847,1886811,2220822,1920606,2220822,3783115,1454520,4479316,9493,6293512]⟩,⟨[fg73r389,fg73r313,fg73r145,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r405,fg73r395,fg73r406,fg73r400,fg73r416,fg73r417],[2,301652,8701214,2016934,10000851611,628937,740274,12287732,4096144,11770832,4732752,7156988,1257874,8495824]⟩,⟨[fg73r389,fg73r313,fg73r145,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r405,fg73r395,fg73r400,fg73r418,fg73r419,fg73r242],[2,301652,6814403,2016934,10000851611,628937,740274,10400921,3467207,11141895,8414862,8836567,969680,10094441]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r395,fg73r406,fg73r400,fg73r414,fg73r420],[2,301652,3347196,1799614,2016934,10000340867,628937,740274,3586518,740274,484840,2501936,255372,1513246]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r316,fg73r334,fg73r318,fg73r319,fg73r391,fg73r405,fg73r395,fg73r406,fg73r400,fg73r421,fg73r323],[6,904956,16991648,6050802,11359167,5044263,2220822,5715291,1905797,6051402,1454520,4479316,5378274,30004441644]⟩,⟨[fg73r389,fg73r313,fg73r145,fg73r358,fg73r316,fg73r324,fg73r325,fg73r319,fg73r390,fg73r391,fg73r405,fg73r395,fg73r406,fg73r408],[2,301652,442535,2012619,2016934,10000851611,628937,740274,1338836,4029053,1343251,2017134,484840,4247912]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r334,fg73r318,fg73r319,fg73r395,fg73r406,fg73r400,fg73r421,fg73r409],[1,150826,5372654,350,1008467,5000740274,4750840,1793259,370137,1008567,242420,2017084,2801826,1905797]⟩,⟨[fg73r389,fg73r313,fg73r26,fg73r316,fg73r324,fg73r334,fg73r318,fg73r319,fg73r405,fg73r395,fg73r406,fg73r400,fg73r421,fg73r415],[18,2714868,28268005,18152406,90013324932,153635937,54985601,6662466,5717391,18154206,4363560,13437948,55987634,22706939]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r386,fg73r320,fg73r391,fg73r395,fg73r422,fg73r406,fg73r400,fg73r423,fg73r323],[9,1357434,24534409,953063,9076203,5660433,3331233,10478898,-451882,1905797,2181780,6718974,3783115,45006662466]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r395,fg73r406,fg73r400,fg73r423,fg73r411],[6,904956,6229994,10761654,6050802,30002554833,1886811,2220822,10759554,2239808,1454520,4479316,3792608,3811594]⟩,⟨[fg73r389,fg73r313,fg73r26,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r395,fg73r422,fg73r406,fg73r400,fg73r423,fg73r415],[18,2714868,41537956,18152406,90007664499,5660433,6662466,41715650,-903764,3811594,4363560,13437948,7566230,9436988]⟩,⟨[fg73r389,fg73r313,fg73r314,fg73r26,fg73r316,fg73r324,fg73r325,fg73r392,fg73r391,fg73r405,fg73r422,fg73r406,fg73r400,fg73r354],[30,4524780,62762626,22195614,30254010,150012774165,9434055,1355646,53797770,451882,6051402,7272600,22396580,12459756]⟩,⟨[fg73r389,fg73r314,fg73r145,fg73r316,fg73r317,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r403,fg73r404],[3,8253404,1399650,2298141,727260,30002554833,15002220822,1110411,2297391,150224,450672,393249,-152180,-452478]⟩,⟨[fg73r389,fg73r314,fg73r145,fg73r316,fg73r317,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r424,fg73r425],[3,8253404,1399650,2298141,727260,30002554833,15002220822,1110411,2297391,150224,450672,393249,-1354,150826]⟩,⟨[fg73r389,fg73r314,fg73r145,fg73r316,fg73r317,fg73r334,fg73r325,fg73r319,fg73r393,fg73r391,fg73r405,fg73r395,fg73r407,fg73r426],[3,8253404,1399650,2298141,727260,30002554833,15002220822,1110411,300298,2297391,150224,450672,393249,152180]⟩,⟨[fg73r427,fg73r358,fg73r314,fg73r90,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r321,fg73r339,fg73r322,fg73r313,fg73r360],[1,2155822,3100984,942533,14553265,2667849,20,10009989729,5000000000,7322480,600,-320697,309362,119765]⟩,⟨[fg73r427,fg73r358,fg73r381,fg73r314,fg73r315,fg73r263,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r382,fg73r367],[4,8623288,1237448,30297296,6898864,3451832,65114324,80,40011717260,20000000000,15169092,32014188,1345455,479060]⟩,⟨[fg73r427,fg73r358,fg73r381,fg73r145,fg73r315,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r348,fg73r387,fg73r369,fg73r378],[4,8623288,1237448,25524588,8633804,39796768,25317556,80,39981379076,20000000000,16885984,1732123,479060,43938480]⟩,⟨[fg73r427,fg73r358,fg73r381,fg73r26,fg73r316,fg73r324,fg73r334,fg73r363,fg73r386,fg73r348,fg73r387,fg73r369,fg73r388,fg73r379],[4,8623288,1237448,42001308,65114324,80,40015123404,20000000000,33744328,16885984,1732123,479060,32014188,50635112]⟩,⟨[fg73r428,fg73r358,fg73r26,fg73r145,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r322,fg73r313,fg73r360],[2,39504092,96669271,2402,375626135,601,18961956,20055884032,10000000000,55883431,78956763,-67419346,4213760,3160320]⟩,⟨[fg73r428,fg73r358,fg73r26,fg73r145,fg73r316,fg73r317,fg73r334,fg73r363,fg73r321,fg73r335,fg73r322,fg73r313,fg73r429,fg73r430],[2,39504092,96669271,2402,375626135,601,20055884032,10000000000,55883431,78956763,-67419346,4213760,18961956,3160320]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r314,fg73r26,fg73r263,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r431,fg73r432],[2,39504092,4213760,1,96668670,1201,375626736,18961956,20055880428,10000000000,55881629,78958566,-16855137,3160320]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r314,fg73r26,fg73r263,fg73r316,fg73r334,fg73r363,fg73r321,fg73r335,fg73r431,fg73r429,fg73r430],[2,39504092,4213760,1,96668670,1201,375626736,20055880428,10000000000,55881629,78958566,-16855137,18961956,3160320]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r314,fg73r26,fg73r263,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r433,fg73r430],[2,39504092,4213760,1,96668670,1201,375626736,18961956,20055880428,10000000000,55881629,78958566,16855137,3160320]⟩]
private theorem fg73k12:WidePrice73.allOkay73 13 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r428,fg73r358,fg73r365,fg73r351,fg73r26,fg73r316,fg73r317,fg73r324,fg73r368,fg73r434,fg73r432,fg73r371,fg73r28,fg73r361],[4,79008184,8427520,142530904,208721164,735869648,15383824,37923912,111765660,1923053,6320640,127149484,477825484,20000000000]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r26,fg73r435,fg73r316,fg73r324,fg73r362,fg73r363,fg73r434,fg73r432,fg73r371,fg73r28,fg73r373],[4,79008184,8427520,193337340,157917132,751253472,37923912,19944117170,55882830,5769009,6320640,269680388,539360780,157914728]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r314,fg73r26,fg73r316,fg73r324,fg73r362,fg73r363,fg73r434,fg73r432,fg73r371,fg73r28,fg73r214],[2,39504092,4213760,1202,175627236,375626736,18961956,9972058585,27941415,-16855137,3160320,134841396,269680390,78958566]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r145,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r348,fg73r434,fg73r432,fg73r349,fg73r31],[2,39504092,4213760,486094664,220393021,155233715,18961956,9972058585,27941415,134840194,16855212,3160320,211116545,175626034]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r26,fg73r316,fg73r324,fg73r362,fg73r363,fg73r348,fg73r434,fg73r432,fg73r28,fg73r349,fg73r436],[2,39504092,4213760,310467430,375626736,18961956,9972058585,27941415,134840194,16855212,3160320,134840196,55882830,134841396]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r26,fg73r316,fg73r324,fg73r362,fg73r434,fg73r432,fg73r378,fg73r154,fg73r377,fg73r137,fg73r345],[1,19752046,2106880,87813618,187813368,9480978,5000000000,8427606,1580160,61651764,134840195,33710349,27941415,67420097]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r26,fg73r316,fg73r324,fg73r334,fg73r363,fg73r434,fg73r432,fg73r371,fg73r388,fg73r379,fg73r28],[4,79008184,8427520,351254472,751253472,37923912,39888234340,20000000000,-33709673,6320640,269680388,157917132,2404,539358376]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r314,fg73r26,fg73r316,fg73r324,fg73r362,fg73r434,fg73r432,fg73r388,fg73r154,fg73r137,fg73r437],[2,39504092,4213760,1202,175627236,375626736,18961956,10000000000,-16855137,3160320,78958566,269680390,55882830,134841396]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r26,fg73r316,fg73r317,fg73r334,fg73r363,fg73r348,fg73r344,fg73r339,fg73r434,fg73r429,fg73r430],[1,19752046,2106880,87813017,182044134,5769234,9972058585,5000000000,67420097,22171581,33710649,8427606,9480978,1580160]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r26,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r348,fg73r344,fg73r339,fg73r438,fg73r439],[1,19752046,2106880,87813017,182044134,5769234,9480978,9972058585,5000000000,67420097,22171581,33710649,8427606,1580160]⟩,⟨[fg73r440,fg73r313,fg73r316,fg73r343,fg73r359,fg73r334,fg73r325,fg73r368,fg73r441,fg73r391,fg73r337,fg73r28,fg73r243],[1,9472589,10927745,2887888,20217726,10043745236,4994224224,39326998,50,10927495,38604974,124547221,36187516]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r441,fg73r31,fg73r353,fg73r329,fg73r6],[1,9472589,9290231,18945180,27677229,38604974,10004418238,4994224224,50,37882950,2887888,28410960,32106924]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r90,fg73r317,fg73r334,fg73r325,fg73r441,fg73r337,fg73r28,fg73r353,fg73r329,fg73r442],[1,9472589,9290231,8735754,19663499,10004418238,4994224224,50,18941475,56820720,2887888,9469485,5776026]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r145,fg73r315,fg73r90,fg73r317,fg73r443,fg73r334,fg73r325,fg73r392,fg73r441,fg73r354,fg73r326],[1,9472589,9290231,65257584,46312404,27677229,38604974,14205480,10004418238,4994224224,14205480,50,11317592,37882950]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r145,fg73r90,fg73r317,fg73r343,fg73r334,fg73r325,fg73r441,fg73r31,fg73r354,fg73r6],[1,9472589,9290231,18945180,27677229,38604974,14205480,10004418238,4994224224,50,37882950,11317592,60517884]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r316,fg73r343,fg73r334,fg73r325,fg73r441,fg73r337,fg73r28,fg73r327,fg73r442,fg73r350],[1,9472589,25260021,10927745,2887888,10004418238,4994224224,50,38604974,135474716,39326998,28399503,15969790]⟩,⟨[fg73r440,fg73r313,fg73r145,fg73r315,fg73r90,fg73r317,fg73r443,fg73r334,fg73r325,fg73r392,fg73r441,fg73r391,fg73r31,fg73r352],[1,9472589,53939992,21649859,27677229,38604974,2887888,10004418238,4994224224,2887888,50,13344953,37882950,22635184]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r343,fg73r334,fg73r325,fg73r441,fg73r337,fg73r28,fg73r436,fg73r350],[1,9472589,25260021,28399503,10927745,2887888,10004418238,4994224224,50,38604974,135474716,39326998,15969790]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r90,fg73r317,fg73r343,fg73r334,fg73r325,fg73r441,fg73r337,fg73r28,fg73r352],[1,9472589,5596522,250,8735754,19663499,2887888,10004418238,4994224224,50,18941475,56820720,3693709]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r324,fg73r334,fg73r441,fg73r154,fg73r444,fg73r377,fg73r346,fg73r198],[1,9472589,9290231,72780253,10927745,4994224224,15969790,50,135474716,28410960,38604974,2887888,37882950]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r324,fg73r334,fg73r441,fg73r154,fg73r444,fg73r346,fg73r388,fg73r445],[1,9472589,9290231,72780253,10927745,4994224224,15969790,50,135474716,28410960,2887888,38604974,39326998]⟩,⟨[fg73r440,fg73r313,fg73r315,fg73r90,fg73r317,fg73r324,fg73r334,fg73r441,fg73r391,fg73r154,fg73r346,fg73r56,fg73r352],[1,9472589,12986195,27677229,38604974,4994224224,15969790,50,19120729,-51052104,2887888,37882950,28410960]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r324,fg73r334,fg73r441,fg73r154,fg73r346,fg73r446,fg73r350,fg73r447],[1,9472589,19484245,72780253,10927745,4994224224,15969790,50,135474716,2887888,77931972,10194014,19302487]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r315,fg73r316,fg73r324,fg73r334,fg73r441,fg73r337,fg73r154,fg73r346,fg73r350,fg73r448],[1,9472589,19484245,5151719,10927745,4994224224,15969790,50,77931972,130322997,2887888,10194014,19663499]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r324,fg73r334,fg73r441,fg73r154,fg73r377,fg73r346,fg73r446,fg73r447],[1,9472589,9290231,72780253,10927745,4994224224,15969790,50,135474716,10194014,2887888,47349930,14205480]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r324,fg73r334,fg73r441,fg73r154,fg73r346,fg73r140,fg73r449,fg73r447],[1,9472589,19484245,72780253,10927745,4994224224,15969790,50,135474716,2887888,77931972,10194014,19302487]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r315,fg73r316,fg73r324,fg73r334,fg73r441,fg73r337,fg73r154,fg73r346,fg73r449,fg73r448],[1,9472589,19484245,5151719,10927745,4994224224,15969790,50,77931972,130322997,2887888,10194014,19663499]⟩,⟨[fg73r440,fg73r313,fg73r26,fg73r316,fg73r324,fg73r334,fg73r441,fg73r391,fg73r154,fg73r377,fg73r346,fg73r450,fg73r451],[1,9472589,91900982,10927745,4994224224,15969790,50,19120729,116353987,38604974,2887888,28410960,37882950]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r324,fg73r334,fg73r441,fg73r337,fg73r154,fg73r346,fg73r452,fg73r453],[1,9472589,19484245,34175279,10927745,4994224224,15969790,50,38604974,135474716,2887888,39326998,10194014]⟩,⟨[fg73r440,fg73r313,fg73r26,fg73r90,fg73r317,fg73r324,fg73r334,fg73r441,fg73r391,fg73r337,fg73r154,fg73r346,fg73r454],[1,9472589,5955280,8735754,19663499,4994224224,15969790,50,179254,18941475,56641466,2887888,9469485]⟩,⟨[fg73r440,fg73r90,fg73r317,fg73r334,fg73r325,fg73r392,fg73r455,fg73r441,fg73r391,fg73r395,fg73r28,fg73r456,fg73r457,fg73r458],[4,73184974,116895954,40017672952,19976896896,11551552,37890356,60993660,15855870,-11551552,58459178,24537747,53016794,27408422]⟩,⟨[fg73r440,fg73r351,fg73r26,fg73r317,fg73r334,fg73r325,fg73r455,fg73r441,fg73r394,fg73r395,fg73r28,fg73r456,fg73r459,fg73r346],[2,18091308,102827834,20877182,20008836476,9988448448,18945178,19923586,489154,-489154,185484088,28166383,92254090,5775776]⟩]
private theorem fg73k13:WidePrice73.allOkay73 13 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r440,fg73r351,fg73r90,fg73r317,fg73r334,fg73r325,fg73r392,fg73r455,fg73r441,fg73r395,fg73r28,fg73r456,fg73r459,fg73r412],[1,9290231,16974921,27902666,10004418238,4994224224,8854326,9472589,27181291,-8854326,23864052,9778317,3078300,5966438]⟩,⟨[fg73r440,fg73r313,fg73r314,fg73r316,fg73r334,fg73r392,fg73r391,fg73r405,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r323],[3,28417767,44800136,32783235,47909370,8663664,24118821,970910,-5750934,47909370,382305327,58990497,176251822,14982672672]⟩,⟨[fg73r440,fg73r313,fg73r26,fg73r316,fg73r324,fg73r334,fg73r392,fg73r405,fg73r395,fg73r28,fg73r460,fg73r461,fg73r411,fg73r462],[9,85253301,161300191,98349705,44948018016,143728110,25990992,146640840,557659638,1192372661,176971491,528755466,116828327,26899783]⟩,⟨[fg73r440,fg73r313,fg73r26,fg73r316,fg73r324,fg73r334,fg73r392,fg73r405,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r415],[9,85253301,65481451,98349705,44948018016,143728110,25990992,2912730,-17252802,143728110,1288191401,176971491,528755466,68918957]⟩,⟨[fg73r440,fg73r313,fg73r316,fg73r324,fg73r334,fg73r392,fg73r391,fg73r405,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r463],[1,9472589,10927745,4994224224,15969790,2887888,8039607,18990360,54083192,4769756,127435109,19663499,51283918,11200034]⟩,⟨[fg73r440,fg73r313,fg73r316,fg73r324,fg73r334,fg73r392,fg73r391,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r464,fg73r414],[1,9472589,10927745,4986628080,15969790,2887888,15635751,-2887888,12365900,119838965,19663499,58880062,194182,3798072]⟩,⟨[fg73r440,fg73r313,fg73r316,fg73r324,fg73r334,fg73r392,fg73r391,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r465,fg73r414],[2,18945178,21855490,9973450342,31939580,5775776,31077320,-5775776,24828891,239872112,39326998,117760124,388364,7499053]⟩,⟨[fg73r440,fg73r313,fg73r26,fg73r316,fg73r324,fg73r334,fg73r392,fg73r395,fg73r28,fg73r460,fg73r461,fg73r466,fg73r465,fg73r467],[3,28417767,199760297,32783235,14982672672,47909370,8663664,233795916,397133917,58990497,467591682,9290231,437009790,242459580]⟩,⟨[fg73r440,fg73r313,fg73r316,fg73r324,fg73r334,fg73r392,fg73r391,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r468,fg73r262],[3,28417767,32783235,14982672672,47909370,8663664,99109351,-16453990,63490022,307314797,92590599,221051958,7790326,67200204]⟩,⟨[fg73r440,fg73r313,fg73r314,fg73r316,fg73r324,fg73r334,fg73r392,fg73r391,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r469],[1,9472589,15580652,10927745,4994224224,15969790,2887888,7068697,-2887888,15969790,128406019,19178044,58103334,970910]⟩,⟨[fg73r440,fg73r351,fg73r90,fg73r317,fg73r334,fg73r325,fg73r392,fg73r405,fg73r394,fg73r395,fg73r407,fg73r28,fg73r470,fg73r404],[1,356875,10179823,18219430,10004418238,4994224224,2887888,7489287,1444069,18135904,805571,53598436,-3157979,-9472589]⟩,⟨[fg73r440,fg73r90,fg73r317,fg73r334,fg73r325,fg73r392,fg73r405,fg73r394,fg73r395,fg73r407,fg73r28,fg73r471,fg73r425,fg73r472],[12,122157876,218633160,120053018856,59930690688,34654656,90942069,17328828,220842723,6454977,656028732,2135858,37890356,3211875]⟩,⟨[fg73r440,fg73r351,fg73r90,fg73r317,fg73r334,fg73r325,fg73r392,fg73r455,fg73r405,fg73r394,fg73r395,fg73r407,fg73r28,fg73r473],[1,356875,10179823,18219430,10004418238,4994224224,2887888,6314610,7489287,1444069,18135904,805571,53598436,3157979]⟩,⟨[fg73r440,fg73r26,fg73r90,fg73r317,fg73r324,fg73r334,fg73r455,fg73r391,fg73r395,fg73r154,fg73r330,fg73r346,fg73r456,fg73r474],[6,149395742,80824835,146391305,29965345344,95818740,56835534,86321669,28417917,140961407,28417917,17327328,28410311,142063055]⟩,⟨[fg73r440,fg73r313,fg73r351,fg73r26,fg73r316,fg73r324,fg73r334,fg73r395,fg73r407,fg73r154,fg73r330,fg73r346,fg73r460,fg73r461],[3,28417767,27870693,72670829,32783235,14982672672,47909370,88125986,145669930,-176255572,88125986,8663664,58990497,176251822]⟩,⟨[fg73r440,fg73r351,fg73r26,fg73r90,fg73r317,fg73r324,fg73r334,fg73r395,fg73r407,fg73r154,fg73r330,fg73r346,fg73r470,fg73r404],[1,9290231,8933356,8735754,19663499,4994224224,15969790,3157330,15784145,-6315860,3157330,2887888,-3157979,-9472589]⟩,⟨[fg73r440,fg73r26,fg73r90,fg73r317,fg73r324,fg73r334,fg73r391,fg73r395,fg73r154,fg73r330,fg73r346,fg73r471,fg73r425,fg73r475],[3,188339115,26207262,58990497,14982672672,47909370,114186612,56824425,56275548,56824425,8663664,94703522,9472589,142057305]⟩,⟨[fg73r440,fg73r351,fg73r26,fg73r90,fg73r317,fg73r324,fg73r334,fg73r455,fg73r395,fg73r407,fg73r154,fg73r330,fg73r346,fg73r473],[1,9290231,8933356,8735754,19663499,4994224224,15969790,6314610,3157330,15784145,-6315860,3157330,2887888,3157979]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r263,fg73r90,fg73r317,fg73r334,fg73r325,fg73r477,fg73r319,fg73r441,fg73r391,fg73r337],[2,110167692,126003010,92897195,239838251,215316931,20133187840,10010768104,12729568,5384052,100,138732076,215793255]⟩,⟨[fg73r476,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r320,fg73r455,fg73r441,fg73r394,fg73r395,fg73r456,fg73r478,fg73r479],[6,436209692,940693064,850975442,60361374816,30032304312,16152156,330503076,314352726,8076831,8075325,213101480,932216774,386084355]⟩,⟨[fg73r476,fg73r314,fg73r26,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r320,fg73r455,fg73r441,fg73r395,fg73r456,fg73r474],[2,312533776,5384554,141813528,309974652,285453332,20120458272,10010768104,5384052,110167692,99399688,5384052,70136401,186531268]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r90,fg73r334,fg73r386,fg73r320,fg73r391,fg73r395,fg73r407,fg73r422,fg73r460,fg73r461,fg73r323],[6,330503076,1349443246,73563960,1239976656,943210464,16152156,1333289584,16152156,180874838,477641030,645950793,1942868132,30032304312]⟩,⟨[fg73r476,fg73r313,fg73r358,fg73r90,fg73r324,fg73r334,fg73r319,fg73r395,fg73r460,fg73r461,fg73r411,fg73r462,fg73r28,fg73r480],[8,440670768,2617858330,98085280,40043072416,395688256,21536208,414558931,861267724,829117462,1308928161,1723489100,2276510100,2642060071]⟩,⟨[fg73r476,fg73r313,fg73r314,fg73r26,fg73r90,fg73r324,fg73r334,fg73r319,fg73r395,fg73r460,fg73r461,fg73r411,fg73r28,fg73r481],[2,110167692,16312340,861744550,24521320,10010768104,98922064,5384052,430872024,215316931,861743948,430872024,999999800,321181856]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r90,fg73r324,fg73r334,fg73r319,fg73r391,fg73r395,fg73r407,fg73r460,fg73r461,fg73r154,fg73r330],[6,330503076,1349443246,73563960,30032304312,296766192,16152156,378007524,971434216,1613797928,645950793,1942868132,-3833199836,971434216]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r460,fg73r461,fg73r415,fg73r28,fg73r482,fg73r462],[18,991509228,5284120142,220691880,90096912936,890298576,48456468,2914302648,1937852379,5828604396,3605603380,7764207796,1975547604,4841393784]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r90,fg73r324,fg73r334,fg73r320,fg73r405,fg73r395,fg73r422,fg73r460,fg73r461,fg73r28,fg73r364],[6,330503076,16153662,73563960,30032304312,296766192,16152156,361749676,1101401184,296766192,645950793,1942868132,2999999400,1333289584]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r422,fg73r460,fg73r461,fg73r415,fg73r28,fg73r414,fg73r483],[50,2754192300,613033000,245502969226,2473051600,134601300,134601300,1898683293,5382923275,17396400020,2315809762,27315804762,2383116687,1808748380]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r90,fg73r324,fg73r334,fg73r319,fg73r405,fg73r395,fg73r460,fg73r461,fg73r415,fg73r28,fg73r421],[18,991509228,2863423250,220691880,90096912936,890298576,48456468,2420696892,7755696432,1937852379,5828604396,1184906488,10184904688,493605756]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r460,fg73r461,fg73r415,fg73r28,fg73r423,fg73r462],[18,991509228,5284120142,220691880,90096912936,890298576,48456468,2914302648,1937852379,5828604396,3605603380,7764207796,1975547604,4841393784]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r422,fg73r460,fg73r461,fg73r415,fg73r28,fg73r464,fg73r414],[50,2754192300,613033000,244779469874,2473051600,134601300,134601300,1536933617,5382923275,17396400020,2677559438,27677554438,1808748380,2744866363]⟩,⟨[fg73r476,fg73r313,fg73r26,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r422,fg73r460,fg73r461,fg73r415,fg73r28,fg73r484],[54,2974527684,7783370786,662075640,270290738808,2670895728,145369404,-939879624,4841393784,5813557137,17485813188,4361618428,31361613028,1085249028]⟩]
private theorem fg73k14:WidePrice73.allOkay73 13 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r320,fg73r391,fg73r405,fg73r395,fg73r422,fg73r460,fg73r461,fg73r28,fg73r485],[4,220335384,49042640,20021536208,197844128,10768104,1338674138,690980866,2083710702,197844128,1105355485,2194874252,661325462,1349443246]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r391,fg73r395,fg73r461,fg73r416,fg73r414,fg73r28,fg73r412,fg73r486,fg73r463],[4,220335384,49042640,19436164948,197844128,325310310,-300603889,569534542,300603889,292685630,1674689290,10768104,861267724,227298595]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r422,fg73r461,fg73r466,fg73r28,fg73r486,fg73r487,fg73r488],[5,275419230,61303300,25026920260,247305160,13460130,13460130,212863067,878372278,545023020,1954976480,1076584655,2341359371,2375801464]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r320,fg73r391,fg73r395,fg73r460,fg73r461,fg73r414,fg73r28,fg73r486,fg73r489],[4,220335384,49042640,19428986212,197844128,10768104,350435886,10768104,314961361,1206636000,296274998,1649563714,231345002,98430870]⟩,⟨[fg73r476,fg73r313,fg73r314,fg73r26,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r461,fg73r414,fg73r28,fg73r490,fg73r469],[9,495754614,567011286,1243994761,110345940,44295926264,445149288,24228234,58670327,1622400612,376265102,4499999100,34442093,1937852379]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r391,fg73r405,fg73r422,fg73r460,fg73r461,fg73r423,fg73r28,fg73r354,fg73r463],[40,2203353840,490426400,200215362080,1978441280,4000184491,1333398177,3446976192,4306338620,8454310060,4000194531,15999811509,107681040,6747216230]⟩,⟨[fg73r476,fg73r313,fg73r314,fg73r26,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r460,fg73r461,fg73r28,fg73r414,fg73r469],[2,110167692,126002508,169290102,24521320,9812923976,98922064,5384052,5384052,34442093,406456260,999999800,98922064,361749676]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r422,fg73r460,fg73r461,fg73r466,fg73r28,fg73r464,fg73r364],[10,550838460,122606600,50053840520,494610320,26920260,26920260,856359996,1076584655,3479280004,13461385,4986537615,361749676,2744866363]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r320,fg73r391,fg73r395,fg73r422,fg73r460,fg73r461,fg73r28,fg73r465,fg73r414],[20,1101676920,245213200,97738025738,989220640,53840520,2315809762,53840520,527892341,2153169310,6958560008,7684188238,723499352,1184827651]⟩,⟨[fg73r476,fg73r313,fg73r90,fg73r324,fg73r334,fg73r391,fg73r395,fg73r422,fg73r460,fg73r461,fg73r28,fg73r468,fg73r491,fg73r262],[12,661006152,147127920,60064608624,593532384,4707003280,-658676554,1975494116,3316066455,6584622756,1292995520,658676554,32304312,4048329738]⟩,⟨[fg73r476,fg73r313,fg73r314,fg73r26,fg73r90,fg73r324,fg73r334,fg73r395,fg73r460,fg73r461,fg73r28,fg73r492,fg73r465,fg73r467],[2,110167692,126002508,861744550,24521320,10010768104,98922064,861744048,215316931,1723487996,999999800,5384052,1613797928,861744048]⟩,⟨[fg73r476,fg73r313,fg73r314,fg73r26,fg73r90,fg73r324,fg73r334,fg73r320,fg73r395,fg73r422,fg73r460,fg73r461,fg73r28,fg73r469],[2,110167692,323846636,367134230,24521320,10010768104,98922064,5384052,5384052,98922064,34442093,406456260,999999800,361749676]⟩,⟨[fg73r476,fg73r314,fg73r26,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r319,fg73r405,fg73r395,fg73r407,fg73r470,fg73r404],[2,162724672,502,283774976,239838251,215316931,20120458272,10010768104,5384052,36722164,110166492,105626763,-36723464,-110167692]⟩,⟨[fg73r476,fg73r314,fg73r26,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r319,fg73r405,fg73r395,fg73r407,fg73r471,fg73r425],[2,162724672,502,283774976,239838251,215316931,20120458272,10010768104,5384052,36722164,110166492,105626763,-900,36722564]⟩,⟨[fg73r476,fg73r314,fg73r26,fg73r145,fg73r90,fg73r317,fg73r334,fg73r325,fg73r319,fg73r455,fg73r405,fg73r395,fg73r407,fg73r473],[2,162724672,502,283774976,239838251,215316931,20120458272,10010768104,5384052,73444228,36722164,110166492,105626763,36723464]⟩]
private theorem fg73k15:WidePrice73.allOkay73 13 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r357,fg73r358,fg73r145,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r348,fg73r335,fg73r322,fg73r313,fg73r360,fg73r493,fg73r494],[1,1071348,4709234,9184452,815648,20,4998865370,1134630,4715604,3084658,3991851,243760,59517,6169816,3084908]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r369,fg73r371,fg73r372,fg73r495,fg73r327,fg73r496,fg73r28],[4,4285392,975040,39999700,700,80,19995461480,4538520,238068,31201048,6427409,11061654,11062654,11061654,37750312]⟩,⟨[fg73r357,fg73r358,fg73r365,fg73r351,fg73r145,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r348,fg73r375,fg73r369,fg73r493,fg73r494],[12,12856176,2925120,49354528,19494912,97874792,22126408,240,59986384440,13615560,44248616,16457941,714204,98715056,49357528]⟩,⟨[fg73r497,fg73r498,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r499,fg73r429,fg73r391,fg73r375,fg73r500,fg73r501],[12,2925120,68852440,64801104,97874792,22126408,240,119972768880,60000000000,12856176,78445400,28805040,16457941,714204,49357528]⟩,⟨[fg73r497,fg73r498,fg73r145,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r499,fg73r429,fg73r391,fg73r502,fg73r503,fg73r504,fg73r505],[12,2925120,19494912,97874792,22126408,240,119972768880,60000000000,12856176,13644296,44248616,33913952,15443576,364579,714204]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r391,fg73r506,fg73r507,fg73r508,fg73r509,fg73r510],[1,1071348,13963958,5400092,6099669,3900431,20,9997730740,5000000000,2400420,3991601,2760486,243760,59517,6169691]⟩,⟨[fg73r497,fg73r358,fg73r342,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r391,fg73r506,fg73r511,fg73r507,fg73r512,fg73r513],[9,9642132,5457676,84321446,5679454,180,22498034,89979576660,45000000000,44101814,-1093737,9062436,24844374,2193840,535653]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r316,fg73r317,fg73r313,fg73r362,fg73r363,fg73r391,fg73r507,fg73r514,fg73r515,fg73r516,fg73r28,fg73r517],[1,1071348,243760,8799715,1200385,20,4998865370,1134630,2400420,2760486,130489,59517,1930447,2236318,3469645]⟩,⟨[fg73r376,fg73r358,fg73r26,fg73r316,fg73r324,fg73r362,fg73r322,fg73r313,fg73r360,fg73r495,fg73r154,fg73r518,fg73r137,fg73r345,fg73r331],[1,2145535,2456046,32455796,20,5000000000,-17490514,478639,119194,10303798,30632811,10303798,5013208,15316406,25620804]⟩,⟨[fg73r376,fg73r358,fg73r315,fg73r316,fg73r324,fg73r362,fg73r363,fg73r519,fg73r348,fg73r335,fg73r322,fg73r313,fg73r360,fg73r493,fg73r494],[8,17164280,31391004,259646368,160,39986479557,13520443,4354926,35745938,86785310,9652822,3829112,953552,67146550,31395812]⟩,⟨[fg73r520,fg73r498,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r499,fg73r429,fg73r375,fg73r500,fg73r501],[3,1435917,13611399,38582880,87063590,10303798,60,29997060737,15000000000,12100361,6436605,40652501,8500171,357582,25343422]⟩,⟨[fg73r520,fg73r498,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r499,fg73r391,fg73r502,fg73r503,fg73r504,fg73r505],[3,1435917,11541778,87063590,10303798,60,30022404159,15000000000,37443783,6436605,1697680,10034343,15309079,238138,357582]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r145,fg73r315,fg73r317,fg73r313,fg73r334,fg73r363,fg73r506,fg73r507,fg73r508,fg73r509,fg73r521,fg73r510],[1,2145535,54131719,161645919,62455546,32455796,20,9994986792,5000000000,57724876,5490316,478639,119194,49594586,87063590]⟩,⟨[fg73r520,fg73r358,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r391,fg73r506,fg73r507,fg73r508,fg73r509,fg73r384],[3,6436605,1507435,87063590,10303798,60,30022404159,15000000000,37443783,11732023,-952552,16470948,1435917,357582,25343422]⟩,⟨[fg73r520,fg73r358,fg73r263,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r522,fg73r507,fg73r512,fg73r513,fg73r28,fg73r327],[1,2145535,1294757,32455796,20,4537133,9994986792,5000000000,661036,818682,5490316,478639,119194,27358083,7847752]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r506,fg73r507,fg73r512,fg73r513,fg73r523],[1,2145535,4537133,12862161,12860960,24797293,7658503,20,9994986792,5000000000,8130290,5490316,478639,119194,12671711]⟩,⟨[fg73r520,fg73r358,fg73r315,fg73r316,fg73r317,fg73r313,fg73r362,fg73r391,fg73r506,fg73r507,fg73r512,fg73r513,fg73r154,fg73r137,fg73r352],[3,6436605,1507435,87063590,10303798,60,15000000000,11732023,-952552,16470948,1435917,357582,37443783,15039624,25343422]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r391,fg73r507,fg73r514,fg73r515,fg73r524],[3,6436605,1435917,1507435,87063590,10303798,60,30022404159,15000000000,37443783,11732023,16470948,-238138,357582,25343422]⟩,⟨[fg73r380,fg73r358,fg73r26,fg73r316,fg73r324,fg73r362,fg73r322,fg73r313,fg73r360,fg73r495,fg73r154,fg73r518,fg73r137,fg73r345,fg73r331],[1,2585462,2456046,32455796,20,5000000000,-16915834,336105,143634,9933065,30632811,9933065,5383941,5032273,25250071]⟩,⟨[fg73r380,fg73r358,fg73r315,fg73r316,fg73r324,fg73r362,fg73r363,fg73r321,fg73r335,fg73r344,fg73r322,fg73r313,fg73r360,fg73r493,fg73r494],[2,5170924,14954038,64911592,40,9997905721,2094279,3289662,6774884,13091246,14082148,672210,287268,14956440,7478220]⟩,⟨[fg73r525,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r527,fg73r528,fg73r387,fg73r529,fg73r501],[12,4033260,60386676,154331520,349737292,39732260,240,119989725880,60000000000,54333172,31025544,171863944,32127911,1723608,104339552]⟩,⟨[fg73r525,fg73r526,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r527,fg73r391,fg73r502,fg73r530,fg73r504,fg73r531],[12,4033260,42854252,349737292,39732260,240,120094065432,60000000000,158672724,31025544,7137716,36815160,67524392,1082177,1723608]⟩,⟨[fg73r525,fg73r358,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r391,fg73r506,fg73r532,fg73r533,fg73r534,fg73r535],[3,7756386,1509773,87434323,9933065,60,30023516358,15000000000,39668181,10988219,-1082177,16960176,1008315,430902,26084888]⟩,⟨[fg73r525,fg73r358,fg73r263,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r522,fg73r532,fg73r536,fg73r537,fg73r28,fg73r327],[1,2585462,1170400,32455796,20,5032223,9994616059,5000000000,494250,818682,5653392,336105,143634,27358083,7477019]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r506,fg73r532,fg73r536,fg73r537,fg73r523],[1,2585462,5032223,12862161,12860960,24797293,7658503,20,9994616059,5000000000,8334237,5653392,336105,143634,13042444]⟩,⟨[fg73r525,fg73r358,fg73r315,fg73r316,fg73r317,fg73r313,fg73r362,fg73r391,fg73r506,fg73r532,fg73r536,fg73r537,fg73r154,fg73r137,fg73r352],[3,7756386,1509773,87434323,9933065,60,15000000000,10988219,-1082177,16960176,1008315,430902,39668181,16151823,26084888]⟩,⟨[fg73r525,fg73r358,fg73r526,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r391,fg73r532,fg73r538,fg73r539,fg73r540],[12,31025544,4033260,6039092,349737292,39732260,240,120094065432,60000000000,158672724,43952876,67840704,-1082177,1723608,104339552]⟩,⟨[fg73r541,fg73r358,fg73r26,fg73r145,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r344,fg73r322,fg73r313,fg73r360,fg73r542],[1,594662,5595646,1201,15602065,681746,10002278893,5000000000,2278893,10006069,601,-6043088,123867,247734,297179]⟩,⟨[fg73r543,fg73r358,fg73r26,fg73r145,fg73r316,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r344,fg73r322,fg73r313,fg73r360,fg73r542],[1,594707,5595596,1199,15602065,742901,10002278842,5000000000,2278842,10006120,600,-6043098,123862,247752,297170]⟩,⟨[fg73r544,fg73r358,fg73r26,fg73r145,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r322,fg73r313,fg73r360,fg73r542],[2,6524630,64618479,2402,125552425,601,7484560,20025012602,10000000000,25012001,109828193,-66331924,1359278,2718554,3262266]⟩,⟨[fg73r545,fg73r358,fg73r26,fg73r145,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r321,fg73r335,fg73r322,fg73r313,fg73r360,fg73r542],[1,150000050,32309249,1199,62776213,300,387933,10012506309,5000000000,12506009,54914088,-33165965,679645,1359275,1631132]⟩,⟨[fg73r389,fg73r313,fg73r145,fg73r316,fg73r324,fg73r325,fg73r320,fg73r391,fg73r395,fg73r406,fg73r400,fg73r414,fg73r546,fg73r547,fg73r419],[102,15384252,800288276,102863634,509856944669,32075787,37753974,983200694,116451634,107229785,605873152,93243746,15739532,15739532,464575390]⟩]
private theorem fg73k16:WidePrice73.allOkay73 14 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r548,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r527,fg73r528,fg73r387,fg73r529,fg73r501],[4,1237448,16885784,25519788,54442928,10671396,80,40014439128,20000000000,33060052,8623288,47886528,9055203,479060,29292320]⟩,⟨[fg73r548,fg73r526,fg73r90,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r527,fg73r391,fg73r502,fg73r530,fg73r504,fg73r531],[4,1237448,5480956,59923884,10671396,80,40038250492,20000000000,56871416,8623288,1708424,10698112,18594208,321297,479060]⟩,⟨[fg73r548,fg73r358,fg73r90,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r391,fg73r506,fg73r532,fg73r533,fg73r534,fg73r535,fg73r549],[5,10779110,8680509,65190843,24882571,100,49976723845,25000000000,27051496,-13149811,24151750,1546810,598825,48158726,34629978]⟩,⟨[fg73r548,fg73r358,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r391,fg73r506,fg73r532,fg73r533,fg73r534,fg73r535,fg73r550],[1,2155822,6712616,16278581,20,10020227340,5000000000,24882571,433785,2346552,4830350,309362,119765,4655231,8003547]⟩,⟨[fg73r548,fg73r358,fg73r263,fg73r342,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r391,fg73r506,fg73r532,fg73r536,fg73r537,fg73r28],[2,4311644,85987,2667849,32557162,40,11892324,19990689538,10000000000,3449432,-642594,9660700,618724,239530,47183280]⟩,⟨[fg73r548,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r362,fg73r391,fg73r506,fg73r532,fg73r536,fg73r537,fg73r154,fg73r137,fg73r352],[1,2155822,4044767,13610732,2667849,20,5000000000,3101634,-321297,4830350,309362,119765,11543326,4655231,7323080]⟩,⟨[fg73r548,fg73r358,fg73r526,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r532,fg73r538,fg73r539,fg73r540,fg73r28],[4,8623288,1237448,12406536,3772532,54442928,10671396,80,39981379076,20000000000,19321400,-321297,479060,29292320,58579840]⟩,⟨[fg73r548,fg73r358,fg73r526,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r407,fg73r551,fg73r532,fg73r552,fg73r553],[12,25869864,3712344,37264088,20696592,195342972,240,119976999292,60000000000,32862064,62559404,6696632,84750728,16970985,1437180]⟩,⟨[fg73r548,fg73r358,fg73r526,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r407,fg73r551,fg73r532,fg73r531,fg73r554],[12,25869864,3712344,37264088,20696592,195342972,240,119976999292,60000000000,32862064,62559404,6696632,84750728,1437180,16970985]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r351,fg73r26,fg73r316,fg73r317,fg73r324,fg73r362,fg73r363,fg73r434,fg73r432,fg73r28,fg73r493,fg73r494],[2,39504092,4213760,134840194,122988192,349307214,26319522,18961956,9972058585,27941415,37405800,3160320,164402302,164404704,82202352]⟩,⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r435,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r499,fg73r429,fg73r556,fg73r557],[1,2106880,44237162,20392920,22172256,182044359,5769009,9480978,10083822744,5000000000,111764159,19752046,55043030,1580160,33710424]⟩,⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r499,fg73r429,fg73r504,fg73r558,fg73r557],[1,2106880,44237162,20392920,174653607,13159761,9480978,10054259736,5000000000,82201151,19752046,69824534,1847688,1580160,41101176]⟩,⟨[fg73r555,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r499,fg73r502,fg73r503,fg73r559,fg73r360,fg73r558],[1,15513804,61494096,174653607,13159761,9480978,10054259736,5000000000,82201151,19752046,12377818,28723358,-1847688,2106880,1580160]⟩,⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r499,fg73r502,fg73r503,fg73r560,fg73r561,fg73r558],[2,4213760,57347130,175627236,375626736,18961956,20213797560,10000000000,269680390,39504092,24755636,31127194,78958566,16855137,3160320]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r506,fg73r507,fg73r508,fg73r562,fg73r384],[1,19752046,3135986,61494096,174653607,13159761,9480978,10054259736,5000000000,82201151,-7390752,32129864,2106880,1580160,41101176]⟩,⟨[fg73r555,fg73r358,fg73r26,fg73r263,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r507,fg73r512,fg73r563,fg73r28,fg73r214],[1,19752046,87813618,23183536,187813368,9480978,44237162,9972058585,5000000000,-33710274,32129864,2106880,1580160,134840195,39479283]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r145,fg73r90,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r522,fg73r507,fg73r512,fg73r563,fg73r349],[1,19752046,44237162,1201,3537708,174495939,16855137,9480978,9972058585,5000000000,16855212,32129864,2106880,1580160,61651764]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r313,fg73r362,fg73r506,fg73r507,fg73r512,fg73r563,fg73r154,fg73r137,fg73r352,fg73r446],[1,19752046,16295747,87813618,187813368,9480978,5000000000,5769009,32129864,2106880,1580160,134840195,27941415,27941415,39479283]⟩,⟨[fg73r555,fg73r358,fg73r498,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r507,fg73r514,fg73r564,fg73r524],[1,19752046,2106880,3135986,61494096,174653607,13159761,9480978,10054259736,5000000000,82201151,32129864,-1847688,1580160,41101176]⟩,⟨[fg73r555,fg73r358,fg73r498,fg73r351,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r407,fg73r551,fg73r507,fg73r565,fg73r558],[2,39504092,4213760,80782412,96668670,375626736,18961956,19974882416,10000000000,30765246,59728786,3845956,79643552,16855137,3160320]⟩,⟨[fg73r555,fg73r358,fg73r498,fg73r351,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r407,fg73r551,fg73r507,fg73r558,fg73r566],[2,39504092,4213760,80782412,96668670,375626736,18961956,19974882416,10000000000,30765246,59728786,3845956,79643552,3160320,16855137]⟩,⟨[fg73r440,fg73r313,fg73r316,fg73r324,fg73r334,fg73r392,fg73r391,fg73r395,fg73r422,fg73r28,fg73r460,fg73r461,fg73r546,fg73r567,fg73r465],[7,66308123,76494215,34959569568,111788530,20215216,626205277,17280049,195637387,322117735,287625553,817109296,7499053,7499053,8858327]⟩,⟨[fg73r476,fg73r313,fg73r351,fg73r90,fg73r324,fg73r334,fg73r320,fg73r405,fg73r395,fg73r461,fg73r28,fg73r568,fg73r569,fg73r570,fg73r486],[9,495754614,5543933471,110345940,45048456468,445149288,24228234,1171246963,5581091697,6477195092,8141094960,182054793,3863670504,364109586,9220044099]⟩,⟨[fg73r476,fg73r313,fg73r145,fg73r90,fg73r324,fg73r334,fg73r320,fg73r391,fg73r395,fg73r422,fg73r460,fg73r461,fg73r546,fg73r567,fg73r469],[11,605922306,17010583578,134867260,55059224572,544071352,29612286,22510582478,1757064451,3998975682,6235514089,19510031080,345490433,345490433,3717075383]⟩]
private theorem fg73k17:WidePrice73.allOkay73 14 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r357,fg73r358,fg73r145,fg73r316,fg73r324,fg73r362,fg73r363,fg73r571,fg73r348,fg73r335,fg73r322,fg73r313,fg73r360,fg73r495,fg73r329,fg73r572],[1,1071348,2262290,10000100,20,4998865370,1134630,1631296,3899956,3900306,-5440557,243760,59517,1631296,5531852,1631296]⟩,⟨[fg73r497,fg73r498,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r499,fg73r429,fg73r391,fg73r500,fg73r557,fg73r574],[5,1218800,39649614,18779637,38040889,11959611,100,50013316169,25000000000,8220823,5356740,21724486,12002100,297585,6864265,8220823]⟩,⟨[fg73r497,fg73r498,fg73r145,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r499,fg73r429,fg73r391,fg73r375,fg73r500,fg73r574],[20,4875200,131206576,58644312,49357528,146672144,53329856,400,199954614800,100000000000,21426960,64932296,48008400,6864265,1190340,49357528]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r506,fg73r360,fg73r576,fg73r577,fg73r578],[3,3214044,17213110,16200276,24468698,5531602,60,29993192220,15000000000,16397306,7201260,-364579,731280,6169691,178551,6169691]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r506,fg73r579,fg73r508,fg73r564,fg73r578],[3,3214044,17213110,16200276,24468698,5531602,60,29993192220,15000000000,16397306,7201260,-364579,6169691,731280,178551,6169691]⟩,⟨[fg73r497,fg73r358,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r506,fg73r580,fg73r508,fg73r509,fg73r578,fg73r581],[2,2142696,10800184,19181317,818883,40,19995461480,10000000000,22406944,4800840,-5980756,6981979,487520,119034,6981979,8606555]⟩,⟨[fg73r497,fg73r145,fg73r263,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r391,fg73r506,fg73r582,fg73r583,fg73r584,fg73r578,fg73r585],[3,8121798,1982348,24468698,5531602,60,7108964,29993192220,15000000000,14310224,-364579,731280,1428726,178551,1624035,-3214044]⟩,⟨[fg73r497,fg73r351,fg73r145,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r391,fg73r506,fg73r582,fg73r584,fg73r578,fg73r586,fg73r587,fg73r588],[3,16200276,17213110,24468698,5531602,60,29993192220,15000000000,23401536,-364579,731280,178551,6169691,-357378,1071348,4545656]⟩,⟨[fg73r497,fg73r342,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r391,fg73r506,fg73r511,fg73r584,fg73r586,fg73r587,fg73r589,fg73r590],[9,5457676,84321446,5679454,180,22498034,89979576660,45000000000,44101814,-1093737,9062436,535653,-1072134,3214044,2193840,2678265]⟩,⟨[fg73r497,fg73r145,fg73r263,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r499,fg73r391,fg73r506,fg73r582,fg73r584,fg73r578,fg73r591],[3,8121798,1982348,24468698,5531602,60,7108964,29993192220,15000000000,1785318,14310224,-364579,731280,178551,1624035,1428726]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r592,fg73r402,fg73r593,fg73r559,fg73r360,fg73r594],[12,12856176,312279024,63960840,21846320,240,119972768880,60000000000,65029048,77882480,49077440,97314616,-49077440,24034097,2925120,714204]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r592,fg73r593,fg73r595,fg73r596],[20,21426960,4875200,131206576,9286784,97314616,3972328,400,199954614800,100000000000,43505336,97365928,49357528,-49357528,7618623,1190340]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r592,fg73r593,fg73r597,fg73r360,fg73r564],[20,21426960,131206576,9286784,97314616,3972328,400,199954614800,100000000000,43505336,97365928,49357528,-49357528,7618623,4875200,1190340]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r573,fg73r391,fg73r593,fg73r507,fg73r514,fg73r515,fg73r598,fg73r361],[12,12856176,2925120,46726032,21494936,94849112,25152088,240,9077040,28805040,-9077040,14971752,1148261,714204,34229128,60000000000]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r593,fg73r507,fg73r514,fg73r515,fg73r598,fg73r599,fg73r28,fg73r600],[4,4285392,975040,1400,40000400,80,39990922960,20000000000,22126408,55294760,-3809261,238068,62931536,22126408,37753112,9601680]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r26,fg73r145,fg73r316,fg73r313,fg73r334,fg73r363,fg73r391,fg73r593,fg73r507,fg73r514,fg73r515,fg73r599,fg73r524],[4,4285392,975040,62932936,25178424,40000400,80,39990922960,20000000000,62931536,22126408,55294760,-3809261,238068,22126408,53329856]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r315,fg73r316,fg73r317,fg73r313,fg73r362,fg73r429,fg73r391,fg73r593,fg73r514,fg73r515,fg73r154,fg73r601,fg73r137],[20,21426960,4875200,58644312,146672144,53329856,400,100000000000,43505336,48008400,-49357528,7618623,1190340,-131206576,-49357528,45385200]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r351,fg73r145,fg73r90,fg73r316,fg73r317,fg73r313,fg73r362,fg73r363,fg73r429,fg73r593,fg73r514,fg73r515,fg73r602],[4,4285392,975040,89113376,74011312,18155480,17875392,40280488,80,19995461480,4538520,87673112,-49357528,16330983,238068,49357528]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r391,fg73r603,fg73r593,fg73r407,fg73r507,fg73r604,fg73r360,fg73r605],[12,12856176,62040168,24520616,120001200,240,119972768880,60000000000,41854408,13049368,39148104,27231120,59224568,-11427783,2925120,714204]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r145,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r391,fg73r603,fg73r593,fg73r407,fg73r507,fg73r565,fg73r606],[12,12856176,2925120,62040168,24520616,120001200,240,119972768880,60000000000,41854408,13049368,39148104,27231120,59224568,11427783,714204]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r145,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r391,fg73r603,fg73r593,fg73r407,fg73r507,fg73r505,fg73r566],[12,12856176,2925120,62040168,24520616,120001200,240,119972768880,60000000000,41854408,13049368,39148104,27231120,59224568,714204,11427783]⟩,⟨[fg73r497,fg73r498,fg73r145,fg73r315,fg73r575,fg73r316,fg73r313,fg73r334,fg73r363,fg73r391,fg73r603,fg73r592,fg73r593,fg73r607,fg73r585,fg73r558],[4,975040,15575243,3094524,729259,24763356,80,39990922960,20000000000,19759743,2539541,7618522,-729158,-4859928,-4285392,238068]⟩,⟨[fg73r497,fg73r498,fg73r145,fg73r315,fg73r575,fg73r316,fg73r313,fg73r334,fg73r363,fg73r391,fg73r603,fg73r592,fg73r593,fg73r586,fg73r587,fg73r558],[4,975040,15575243,3094524,729259,24763356,80,39990922960,20000000000,19759743,2539541,7618522,-729158,-3431464,1428464,238068]⟩,⟨[fg73r497,fg73r498,fg73r145,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r391,fg73r603,fg73r592,fg73r593,fg73r407,fg73r608,fg73r591,fg73r558],[2,487520,10340028,1547262,12381678,40,19995461480,10000000000,9515242,905141,3809261,-1093838,729259,287268,2142696,119034]⟩,⟨[fg73r376,fg73r358,fg73r316,fg73r324,fg73r362,fg73r363,fg73r571,fg73r348,fg73r335,fg73r322,fg73r313,fg73r360,fg73r495,fg73r329,fg73r28,fg73r572],[1,2145535,32455796,20,4997493396,2506604,1417572,6430180,8886226,-8604288,478639,119194,1417572,7848352,6430179,1417572]⟩,⟨[fg73r520,fg73r498,fg73r351,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r499,fg73r429,fg73r500,fg73r557,fg73r574],[1,478639,4537133,416189,9523728,27908786,4547010,20,10004998488,5000000000,3337232,2145535,9101191,119194,2885754,3337232]⟩,⟨[fg73r520,fg73r498,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r499,fg73r429,fg73r375,fg73r500,fg73r574],[10,4786390,45371330,77922756,27247922,273316352,51241608,200,100020184686,50000000000,23438922,21455350,67925878,7214385,1191940,50686844]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r429,fg73r506,fg73r360,fg73r576,fg73r577,fg73r578],[3,6436605,13611399,38582880,87063590,10303798,60,29997060737,15000000000,12100361,34215896,-952552,1435917,12671711,357582,12671711]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r429,fg73r506,fg73r579,fg73r508,fg73r564,fg73r578],[3,6436605,13611399,38582880,87063590,10303798,60,29997060737,15000000000,12100361,34215896,-952552,12671711,1435917,357582,12671711]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r429,fg73r506,fg73r580,fg73r508,fg73r509,fg73r578,fg73r521,fg73r581],[2,4291070,44617968,61265622,64911592,40,19989973584,10000000000,121374796,-14373432,33088857,957278,238388,33088857,35543702,20607596]⟩,⟨[fg73r520,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r511,fg73r582,fg73r583,fg73r584,fg73r578,fg73r585],[6,20427391,39374224,174127180,20607596,120,6795407,59969920752,30000000000,-1905104,30996129,2871834,5721930,715164,6447654,-12873210]⟩,⟨[fg73r520,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r506,fg73r582,fg73r584,fg73r578,fg73r586,fg73r587,fg73r588],[3,13611399,38582880,87063590,10303798,60,29997060737,15000000000,12100361,-952552,1435917,357582,12671711,-715430,2145535,9447884]⟩]
private theorem fg73k18:WidePrice73.allOkay73 15 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r520,fg73r263,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r522,fg73r584,fg73r586,fg73r587,fg73r589,fg73r590,fg73r28,fg73r327],[3,3884271,97367388,60,13611399,29984960376,15000000000,1983108,2456046,357582,-715430,2145535,1435917,1787910,82074249,23543256]⟩,⟨[fg73r520,fg73r351,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r506,fg73r584,fg73r586,fg73r587,fg73r589,fg73r590,fg73r523],[3,13611399,38586483,38582880,74391879,22975509,60,29984960376,15000000000,24390870,357582,-715430,2145535,1435917,1787910,38015133]⟩,⟨[fg73r520,fg73r315,fg73r316,fg73r317,fg73r313,fg73r362,fg73r391,fg73r506,fg73r584,fg73r586,fg73r587,fg73r589,fg73r590,fg73r154,fg73r137,fg73r352],[3,1507435,87063590,10303798,60,15000000000,11732023,-952552,357582,-715430,2145535,1435917,1787910,37443783,15039624,25343422]⟩,⟨[fg73r520,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r499,fg73r506,fg73r511,fg73r582,fg73r584,fg73r578,fg73r591],[6,20427391,39374224,174127180,20607596,120,6795407,59969920752,30000000000,7151280,-1905104,30996129,2871834,715164,6447654,5721930]⟩,⟨[fg73r520,fg73r358,fg73r145,fg73r315,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r592,fg73r402,fg73r593,fg73r559,fg73r360,fg73r594],[1,2145535,86707911,29523675,7476460,20,9994986792,5000000000,19489020,7952535,12489668,37104918,-12489668,8186385,478639,119194]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r429,fg73r391,fg73r592,fg73r593,fg73r595,fg73r596],[5,10727675,2393195,36303621,111314754,277382,100,49986653421,25000000000,11719461,23235264,2657757,25343422,-25343422,3827007,595970]⟩,⟨[fg73r520,fg73r358,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r429,fg73r391,fg73r592,fg73r593,fg73r597,fg73r360,fg73r564],[5,10727675,36303621,111314754,277382,100,49986653421,25000000000,11719461,23235264,2657757,25343422,-25343422,3827007,2393195,595970]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r145,fg73r315,fg73r575,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r592,fg73r593,fg73r514,fg73r515,fg73r609],[1,2145535,478639,64278531,18308985,22151998,20,9994986792,5000000000,71269476,11690765,16227898,-38379896,6317270,119194,55518686]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r573,fg73r593,fg73r507,fg73r514,fg73r515,fg73r28,fg73r598,fg73r361],[9,19309815,4307751,40834197,49744790,256177562,35924602,180,15039624,-15039624,19333596,1792190,1072746,67212477,50964226,45000000000]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r351,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r593,fg73r507,fg73r514,fg73r515,fg73r28,fg73r598,fg73r599],[1,2145535,478639,4537133,2456046,32455796,20,9994986792,5000000000,10303798,26097912,-1796679,119194,30632811,25620804,10303798]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r351,fg73r145,fg73r315,fg73r317,fg73r313,fg73r362,fg73r363,fg73r429,fg73r593,fg73r514,fg73r515,fg73r600,fg73r610],[1,2145535,478639,141195309,161645919,62455546,32455796,20,4997493396,2506604,168636864,-87063590,14431219,119194,136658176,87063590]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r603,fg73r593,fg73r407,fg73r507,fg73r604,fg73r360,fg73r605,fg73r28],[1,2145535,2773603,7847752,32455796,20,9994986792,5000000000,1763530,5290590,5013208,9017376,-1796679,478639,119194,2732227]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r316,fg73r313,fg73r362,fg73r593,fg73r407,fg73r507,fg73r604,fg73r360,fg73r605,fg73r154,fg73r601,fg73r137],[1,2145535,4537133,6084222,32455796,20,5000000000,1763530,8540268,9017376,-1796679,478639,119194,-9612483,1763530,5013208]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r603,fg73r593,fg73r407,fg73r551,fg73r507,fg73r565,fg73r606],[4,8582140,1914556,11094412,31391008,129823184,80,39979947168,20000000000,1589666,4768998,22785059,2732227,36069504,7186716,476776]⟩,⟨[fg73r520,fg73r358,fg73r498,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r603,fg73r593,fg73r407,fg73r551,fg73r507,fg73r505,fg73r566],[4,8582140,1914556,11094412,31391008,129823184,80,39979947168,20000000000,1589666,4768998,22785059,2732227,36069504,476776,7186716]⟩,⟨[fg73r520,fg73r498,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r603,fg73r592,fg73r593,fg73r407,fg73r607,fg73r585,fg73r558],[7,3350473,8110671,52202037,179615787,2732227,140,69964907544,35000000000,1227981,22421279,-18737336,15403404,-18973129,-15018745,834358]⟩,⟨[fg73r520,fg73r498,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r603,fg73r592,fg73r593,fg73r407,fg73r586,fg73r587,fg73r558],[21,10051419,24332013,156606111,538847361,8196681,420,209894722632,105000000000,3683943,67263837,-56212008,46210212,-41900642,15018745,2503074]⟩,⟨[fg73r520,fg73r498,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r603,fg73r592,fg73r593,fg73r407,fg73r608,fg73r591,fg73r558],[7,3350473,8110671,52202037,179615787,2732227,140,69964907544,35000000000,1227981,22421279,-18737336,15403404,3954384,15018745,834358]⟩,⟨[fg73r611,fg73r313,fg73r314,fg73r26,fg73r342,fg73r316,fg73r317,fg73r360,fg73r334,fg73r325,fg73r319,fg73r321,fg73r344,fg73r542,fg73r575],[1,2153049,13950476,10604174,120,13773243,2429514,20,10011798758,5002357838,1178919,7011286,736177,322372,119611]⟩,⟨[fg73r611,fg73r313,fg73r612,fg73r314,fg73r26,fg73r263,fg73r316,fg73r360,fg73r334,fg73r325,fg73r319,fg73r321,fg73r335,fg73r382,fg73r613],[4,8612196,1289488,78182724,32698640,2400,64811028,80,40027753160,20009431352,4715676,18324208,32101756,1289689,478444]⟩,⟨[fg73r611,fg73r313,fg73r612,fg73r314,fg73r26,fg73r145,fg73r316,fg73r360,fg73r334,fg73r325,fg73r319,fg73r344,fg73r387,fg73r614,fg73r378],[2,4306098,644744,13878380,7186016,2400,32405514,40,19995552372,10004715676,2357838,25214182,874261,239222,9163304]⟩,⟨[fg73r611,fg73r313,fg73r612,fg73r314,fg73r26,fg73r316,fg73r360,fg73r334,fg73r325,fg73r386,fg73r319,fg73r387,fg73r614,fg73r388,fg73r379],[2,4306098,644744,13878380,32400198,32405514,40,20020764154,10004715676,25211782,2357838,874261,239222,16050878,25214182]⟩,⟨[fg73r525,fg73r526,fg73r351,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r527,fg73r528,fg73r529,fg73r557,fg73r574],[1,336105,5032223,816733,8852587,27808650,4647146,20,10006641178,5000000000,4008373,2585462,8977498,143634,2014341,4008373]⟩,⟨[fg73r525,fg73r526,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r527,fg73r528,fg73r387,fg73r529,fg73r574],[20,6722100,100644460,152879648,48564116,548115636,101000284,400,200059647488,100000000000,55775436,51709240,147320504,10071705,2872680,104339552]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r528,fg73r506,fg73r360,fg73r615,fg73r616,fg73r578],[3,7756386,15096669,38582880,87434323,9933065,60,29997431470,15000000000,13583293,35209600,-1082177,1008315,13042444,430902,13042444]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r528,fg73r506,fg73r617,fg73r533,fg73r618,fg73r578],[3,7756386,15096669,38582880,87434323,9933065,60,29997431470,15000000000,13583293,35209600,-1082177,13042444,1008315,430902,13042444]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r528,fg73r506,fg73r619,fg73r533,fg73r534,fg73r578,fg73r620,fg73r621],[2,5170924,65474278,61265622,64911592,40,19989232118,10000000000,121048644,5900592,33088857,672210,287268,33088857,55409832,19866130]⟩,⟨[fg73r525,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r527,fg73r506,fg73r622,fg73r623,fg73r624,fg73r578,fg73r625],[3,15096669,38582880,87434323,9933065,60,29997431470,15000000000,13583293,7756386,-1082177,1008315,3447510,430902,13042444,9879619]⟩,⟨[fg73r525,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r511,fg73r623,fg73r624,fg73r589,fg73r590,fg73r585],[6,17691743,24995984,174868646,19866130,120,12501595,59967696354,30000000000,-2164354,39668181,6895020,861804,2016630,4309020,-15512772]⟩,⟨[fg73r525,fg73r263,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r522,fg73r624,fg73r589,fg73r590,fg73r626,fg73r587,fg73r28,fg73r327],[3,3511200,97367388,60,15096669,29983848177,15000000000,1482750,2456046,430902,1008315,2154510,-862048,2585462,82074249,22431057]⟩,⟨[fg73r525,fg73r351,fg73r145,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r506,fg73r624,fg73r589,fg73r590,fg73r626,fg73r587,fg73r523],[3,15096669,38586483,38582880,74391879,22975509,60,29983848177,15000000000,25002711,430902,1008315,2154510,-862048,2585462,39127332]⟩,⟨[fg73r525,fg73r315,fg73r316,fg73r317,fg73r313,fg73r362,fg73r391,fg73r506,fg73r624,fg73r589,fg73r590,fg73r626,fg73r587,fg73r154,fg73r137,fg73r352],[3,1509773,87434323,9933065,60,15000000000,10988219,-1082177,430902,1008315,2154510,-862048,2585462,39668181,16151823,26084888]⟩]
private theorem fg73k19:WidePrice73.allOkay73 15 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r525,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r527,fg73r506,fg73r511,fg73r624,fg73r589,fg73r590,fg73r627],[6,17691743,24995984,174868646,19866130,120,12501595,59967696354,30000000000,8617752,-2164354,39668181,861804,2016630,4309020,6895020]⟩,⟨[fg73r525,fg73r358,fg73r145,fg73r315,fg73r317,fg73r313,fg73r334,fg73r363,fg73r528,fg73r391,fg73r592,fg73r402,fg73r593,fg73r628,fg73r360,fg73r629],[12,31025544,1031597340,355776384,86751656,240,119935392708,60000000000,234877192,90972272,151358948,443776084,-151358948,98106995,4033260,1723608]⟩,⟨[fg73r525,fg73r358,fg73r526,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r528,fg73r391,fg73r592,fg73r593,fg73r630,fg73r631],[20,51709240,6722100,152523824,447115352,400,199954775152,100000000000,52436168,3339268,95611264,355824,101000284,-104339552,15586297,2872680]⟩,⟨[fg73r525,fg73r358,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r528,fg73r391,fg73r592,fg73r593,fg73r632,fg73r360,fg73r618],[20,51709240,152523824,447115352,400,199954775152,100000000000,52436168,3339268,95611264,355824,101000284,-104339552,15586297,6722100,2872680]⟩,⟨[fg73r525,fg73r358,fg73r526,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r528,fg73r592,fg73r593,fg73r538,fg73r539,fg73r28,fg73r420],[2,5170924,672210,131381,14954038,45045462,40,19989232118,10000000000,8559346,9933065,-9933065,1475148,287268,6579324,834817]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r316,fg73r313,fg73r573,fg73r603,fg73r593,fg73r407,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r361],[12,31025544,20654416,111259992,389469552,240,21535764,39732260,97661016,21535764,104233696,-20948307,4033260,1723608,148654920,60000000000]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r316,fg73r313,fg73r362,fg73r363,fg73r593,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r635,fg73r636,fg73r637],[4,10341848,25258746,129823184,80,19989232118,10767882,19866130,62345828,-6982769,1344420,574536,117619152,14954038,4912092,41401894]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r26,fg73r575,fg73r313,fg73r362,fg73r363,fg73r603,fg73r593,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r29],[12,31025544,9886534,267441678,32303646,240,59967696354,32303646,50500142,119196780,104233696,-20948307,4033260,1723608,367593732,389469552]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r316,fg73r313,fg73r362,fg73r593,fg73r407,fg73r532,fg73r633,fg73r360,fg73r634,fg73r154,fg73r601,fg73r137],[12,31025544,60386676,71527732,389469552,240,60000000000,18196496,101000284,104233696,-20948307,4033260,1723608,-107935136,18196496,64607292]⟩,⟨[fg73r525,fg73r358,fg73r526,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r603,fg73r593,fg73r407,fg73r551,fg73r532,fg73r552,fg73r553],[12,31025544,4033260,42190180,89724228,389469552,240,119935392708,60000000000,8476328,25428984,69467376,4860084,104233696,20948307,1723608]⟩,⟨[fg73r525,fg73r358,fg73r526,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r603,fg73r593,fg73r407,fg73r551,fg73r532,fg73r531,fg73r554],[12,31025544,4033260,42190180,89724228,389469552,240,119935392708,60000000000,8476328,25428984,69467376,4860084,104233696,1723608,20948307]⟩,⟨[fg73r525,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r603,fg73r592,fg73r593,fg73r407,fg73r638,fg73r585,fg73r639],[42,14116410,69347200,304314630,1079587302,9720168,840,419773874478,210000000000,5088185,136917981,-121653426,98927709,-134806532,-108589404,6032628]⟩,⟨[fg73r525,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r603,fg73r592,fg73r593,fg73r407,fg73r626,fg73r587,fg73r639],[42,14116410,69347200,304314630,1079587302,9720168,840,419773874478,210000000000,5088185,136917981,-121653426,98927709,-98610064,36196468,6032628]⟩,⟨[fg73r525,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r603,fg73r592,fg73r593,fg73r407,fg73r640,fg73r627,fg73r639],[42,14116410,69347200,304314630,1079587302,9720168,840,419773874478,210000000000,5088185,136917981,-121653426,98927709,26217128,108589404,6032628]⟩,⟨[fg73r541,fg73r358,fg73r26,fg73r145,fg73r316,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r344,fg73r322,fg73r313,fg73r360,fg73r642,fg73r643],[1,594662,5595646,1201,15602065,10002278893,5000000000,681746,2278893,10006069,601,-6043088,123867,247734,681746,297179]⟩,⟨[fg73r541,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r263,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r647],[4,2378648,495468,990936,2,22382584,2402,62408260,2726984,40009110768,20000000000,201,9113170,40026680,-6043689,1188716]⟩,⟨[fg73r541,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r263,fg73r316,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r642,fg73r643],[4,2378648,495468,990936,2,22382584,2402,62408260,40009110768,20000000000,6293333,9113170,40026680,-6043689,2726984,1188716]⟩,⟨[fg73r541,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r337,fg73r648,fg73r649],[4,2378648,495468,990936,2,22382584,62408260,2726984,40009115572,20000000000,2477742,9115572,40024278,2402,6043689,1188716]⟩,⟨[fg73r541,fg73r358,fg73r644,fg73r351,fg73r26,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r339,fg73r650,fg73r651,fg73r652],[6,3567972,743202,6343582,87266708,73599050,20013340,4090476,59986326642,30000000000,3567057,67366190,33686698,9362811,1486404,1783074]⟩,⟨[fg73r541,fg73r358,fg73r644,fg73r645,fg73r351,fg73r26,fg73r316,fg73r334,fg73r363,fg73r641,fg73r348,fg73r344,fg73r339,fg73r650,fg73r642,fg73r643],[2,1189324,247734,495468,15456754,15746676,31204130,19995442214,10000000000,3245759,9113170,20013340,4557786,3120937,1363492,594358]⟩,⟨[fg73r541,fg73r358,fg73r644,fg73r645,fg73r26,fg73r435,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r344,fg73r339,fg73r653,fg73r654],[2,1189324,247734,495468,31203430,7728377,31204130,1363492,19995442214,10000000000,248340,24569924,12284963,4557786,2526579,594358]⟩,⟨[fg73r543,fg73r358,fg73r26,fg73r145,fg73r316,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r344,fg73r322,fg73r313,fg73r360,fg73r642,fg73r643],[1,594707,5595596,1199,15602065,10002278842,5000000000,742901,2278842,10006120,600,-6043098,123862,247752,742901,297170]⟩,⟨[fg73r543,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r263,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r647],[2,1189414,247724,495504,1,11191192,1199,31204130,1485802,20004555286,10000000000,97,4556485,20013440,-3021849,594340]⟩,⟨[fg73r543,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r263,fg73r316,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r642,fg73r643],[2,1189414,247724,495504,1,11191192,1199,31204130,20004555286,10000000000,3268919,4556485,20013440,-3021849,1485802,594340]⟩,⟨[fg73r543,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r337,fg73r648,fg73r649],[2,1189414,247724,495504,1,11191192,31204130,1485802,20004557684,10000000000,1238926,4557684,20012241,1199,3021849,594340]⟩,⟨[fg73r543,fg73r358,fg73r644,fg73r351,fg73r26,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r339,fg73r650,fg73r651,fg73r652],[3,1784121,371586,3171991,43633157,36799475,10006720,2228703,29993163474,15000000000,1783536,33682895,16843246,4681398,743256,891510]⟩,⟨[fg73r543,fg73r358,fg73r644,fg73r645,fg73r351,fg73r26,fg73r316,fg73r334,fg73r363,fg73r641,fg73r348,fg73r344,fg73r339,fg73r650,fg73r642,fg73r643],[1,594707,123862,247752,7728477,7873239,15602065,9997721158,5000000000,1684001,4556485,10006720,2278842,1560466,742901,297170]⟩,⟨[fg73r543,fg73r358,fg73r644,fg73r645,fg73r26,fg73r435,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r344,fg73r339,fg73r653,fg73r654],[2,1189414,247724,495504,31203432,7728477,31204130,1485802,19995442316,10000000000,248412,24569924,12284963,4557684,2526592,594340]⟩,⟨[fg73r544,fg73r358,fg73r26,fg73r145,fg73r316,fg73r317,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r322,fg73r313,fg73r360,fg73r642,fg73r643],[2,6524630,64618479,2402,125552425,601,20025012602,10000000000,7484560,25012001,109828193,-66331924,1359278,2718554,7484560,3262266]⟩,⟨[fg73r544,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r145,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r647],[4,13049260,2718556,5437108,2404,129235756,4804,251106052,14969120,40050022800,20000000000,195,50022800,219659992,-33166563,6524532]⟩,⟨[fg73r544,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r145,fg73r316,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r642,fg73r643],[4,13049260,2718556,5437108,2404,129235756,4804,251106052,40050022800,20000000000,34542911,50022800,219659992,-33166563,14969120,6524532]⟩,⟨[fg73r544,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r337,fg73r648,fg73r649],[4,13049260,2718556,5437108,2,129235756,251106052,14969120,40050022800,20000000000,13593162,50022800,219657590,2402,33166563,6524532]⟩]
private theorem fg73k20:WidePrice73.allOkay73 15 fg73c20=true:=by decide +kernel
@[reducible] private noncomputable def fg73c21:List FQ.C:=[⟨[fg73r544,fg73r358,fg73r644,fg73r351,fg73r26,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r339,fg73r650,fg73r651,fg73r652],[12,39147780,8155668,69598792,977081240,533658164,219659992,44907360,119849931600,60000000000,39148221,739442372,369728392,102762405,16311324,19573596]⟩,⟨[fg73r544,fg73r358,fg73r644,fg73r645,fg73r351,fg73r26,fg73r316,fg73r334,fg73r363,fg73r641,fg73r348,fg73r344,fg73r339,fg73r650,fg73r642,fg73r643],[4,13049260,2718556,5437108,169639592,179253752,251106052,39949977200,20000000000,35630483,100040796,219659992,50022800,34254135,14969120,6524532]⟩,⟨[fg73r544,fg73r358,fg73r644,fg73r645,fg73r26,fg73r435,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r344,fg73r339,fg73r653,fg73r654],[4,13049260,2718556,5437108,348893344,84819796,251106052,14969120,39949977200,20000000000,2719242,269680388,134840196,50022800,27729603,6524532]⟩,⟨[fg73r545,fg73r358,fg73r26,fg73r145,fg73r316,fg73r317,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r322,fg73r313,fg73r360,fg73r642,fg73r643],[1,150000050,32309249,1199,62776213,300,10012506309,5000000000,387933,12506009,54914088,-33165965,679645,1359275,387933,1631132]⟩,⟨[fg73r545,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r145,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r647],[4,600000200,2718580,5437100,2400,129235796,4796,251106052,1551732,40050022836,20000000000,201,50022836,219659952,-33166565,6524528]⟩,⟨[fg73r545,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r145,fg73r316,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r646,fg73r642,fg73r643],[4,600000200,2718580,5437100,2400,129235796,4796,251106052,40050022836,20000000000,21125517,50022836,219659952,-33166565,1551732,6524528]⟩,⟨[fg73r545,fg73r358,fg73r644,fg73r645,fg73r314,fg73r26,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r321,fg73r335,fg73r337,fg73r648,fg73r649],[4,600000200,2718580,5437100,2,129235796,251106052,1551732,40050022836,20000000000,13593182,50022836,219657554,2398,33166565,6524528]⟩,⟨[fg73r545,fg73r358,fg73r644,fg73r351,fg73r26,fg73r316,fg73r317,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r339,fg73r650,fg73r651,fg73r652],[1,150000050,679645,5799886,81423451,44471517,18304996,387933,9987494291,5000000000,3262349,61620211,30810705,8563533,1359275,1631132]⟩,⟨[fg73r545,fg73r358,fg73r644,fg73r645,fg73r351,fg73r26,fg73r316,fg73r317,fg73r334,fg73r363,fg73r641,fg73r348,fg73r339,fg73r650,fg73r642,fg73r643],[1,150000050,679645,1359275,5799886,81423451,44471517,18304996,9987494291,5000000000,5553271,61620211,30810705,8563533,387933,1631132]⟩,⟨[fg73r545,fg73r358,fg73r644,fg73r645,fg73r26,fg73r435,fg73r316,fg73r324,fg73r334,fg73r363,fg73r641,fg73r348,fg73r344,fg73r339,fg73r653,fg73r654],[1,150000050,679645,1359275,87223337,21204939,62776513,387933,9987494291,5000000000,679815,67420097,33710049,12505709,6932401,1631132]⟩,⟨[fg73r548,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r527,fg73r528,fg73r529,fg73r557,fg73r574],[5,1546810,21107230,15126864,62462703,18930202,100,50046003695,25000000000,18961237,16772871,10779110,37494332,598825,8660615,16772871]⟩,⟨[fg73r548,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r527,fg73r528,fg73r387,fg73r529,fg73r574],[4,1237448,16885784,7944396,48584464,16529860,80,40043731448,20000000000,9626196,17575392,8623288,24452672,1732123,479060,17575392]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r528,fg73r506,fg73r360,fg73r615,fg73r616,fg73r578],[1,2155822,4221446,6379947,13610732,2667849,20,10003609782,5000000000,8265013,9815810,-321297,309362,3661540,119765,3661540]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r528,fg73r506,fg73r617,fg73r533,fg73r618,fg73r578],[1,2155822,4221446,6379947,13610732,2667849,20,10003609782,5000000000,8265013,9815810,-321297,3661540,309362,119765,3661540]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r528,fg73r506,fg73r619,fg73r533,fg73r534,fg73r578,fg73r620],[2,4311644,24972918,29289920,27221464,5335698,40,19990689538,10000000000,52691672,-642594,15588093,618724,239530,15588093,16530026]⟩,⟨[fg73r548,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r527,fg73r506,fg73r622,fg73r623,fg73r624,fg73r578,fg73r625],[1,4221446,6379947,13610732,2667849,20,10003609782,5000000000,8265013,2155822,-321297,309362,958220,119765,3661540,2753353]⟩,⟨[fg73r548,fg73r351,fg73r90,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r511,fg73r623,fg73r624,fg73r589,fg73r590,fg73r585],[1,4220846,943133,14553865,2667849,20,600,9995344769,5000000000,-321297,7322480,958220,119765,309362,598825,-2155822]⟩,⟨[fg73r548,fg73r263,fg73r342,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r391,fg73r506,fg73r624,fg73r589,fg73r590,fg73r626,fg73r587,fg73r28],[6,257961,8003547,97671486,120,35676972,59972068614,30000000000,10348296,-1927782,718590,1856172,3592950,-1437676,4311644,141549840]⟩,⟨[fg73r548,fg73r26,fg73r316,fg73r317,fg73r313,fg73r362,fg73r391,fg73r506,fg73r624,fg73r589,fg73r590,fg73r626,fg73r587,fg73r154,fg73r137,fg73r352],[3,12134301,40832196,8003547,60,15000000000,9304902,-963891,359295,928086,1796475,-718838,2155822,34629978,13965693,21969240]⟩,⟨[fg73r548,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r527,fg73r506,fg73r511,fg73r624,fg73r589,fg73r590,fg73r627],[1,4220846,943133,13610732,2667849,20,600,9995344769,5000000000,1197602,-321297,7322480,119765,309362,598825,958220]⟩,⟨[fg73r548,fg73r358,fg73r145,fg73r315,fg73r317,fg73r313,fg73r334,fg73r363,fg73r528,fg73r391,fg73r592,fg73r402,fg73r593,fg73r628,fg73r360,fg73r629],[12,25869864,290504100,114791580,27872476,240,119944137228,60000000000,109506296,33077896,83735248,155045360,-83735248,38832877,3712344,1437180]⟩,⟨[fg73r548,fg73r358,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r528,fg73r593,fg73r630,fg73r631],[4,8623288,1237448,16885784,7944396,48584464,16529860,80,40043731448,20000000000,9626196,17575392,15829384,-17575392,2607935,479060]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r528,fg73r593,fg73r632,fg73r360,fg73r618],[4,8623288,16885784,7944396,48584464,16529860,80,40043731448,20000000000,9626196,17575392,15829384,-17575392,2607935,1237448,479060]⟩,⟨[fg73r548,fg73r358,fg73r526,fg73r351,fg73r315,fg73r316,fg73r313,fg73r334,fg73r363,fg73r528,fg73r592,fg73r593,fg73r538,fg73r539,fg73r28,fg73r420],[2,4311644,618724,439345,3449432,16550068,40,19990689538,10000000000,6346394,8003547,-8003547,1173276,239530,15169092,1306915]⟩,⟨[fg73r548,fg73r358,fg73r526,fg73r26,fg73r316,fg73r313,fg73r362,fg73r391,fg73r593,fg73r532,fg73r538,fg73r539,fg73r540,fg73r154,fg73r601,fg73r137],[4,8623288,1237448,90878840,65114324,80,20000000000,65763516,32014188,83349776,-5656995,479060,82649300,35501908,32014188,18620924]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r313,fg73r573,fg73r603,fg73r593,fg73r407,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r361],[12,25869864,18643164,39317516,195342972,240,18620924,32014188,77421640,18620924,84750728,-16970985,3712344,1437180,171374136,60000000000]⟩,⟨[fg73r548,fg73r358,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r593,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r635,fg73r637,fg73r197],[4,8623288,25115324,65114324,80,19990689538,9310462,16007094,51335588,-5656995,1237448,479060,101265424,16007094,34628018,32892878]⟩,⟨[fg73r548,fg73r358,fg73r315,fg73r316,fg73r313,fg73r362,fg73r363,fg73r593,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r636,fg73r637,fg73r364],[4,8623288,6898864,65114324,80,19990689538,9310462,16007094,51335588,-5656995,1237448,479060,78359466,16007094,34628018,15128404]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r26,fg73r575,fg73r313,fg73r362,fg73r363,fg73r593,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r29,fg73r419],[8,17246576,33771568,180459296,18620924,160,39981379076,18620924,-18620924,1400952,9348335,2474896,958120,202530848,130228648,82649300]⟩,⟨[fg73r548,fg73r358,fg73r26,fg73r316,fg73r313,fg73r362,fg73r391,fg73r593,fg73r532,fg73r633,fg73r360,fg73r634,fg73r154,fg73r601,fg73r137,fg73r409],[4,8623288,90878840,65114324,80,20000000000,65763516,32014188,83349776,-5656995,1237448,479060,35501908,32014188,18620924,82649300]⟩,⟨[fg73r548,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r593,fg73r407,fg73r638,fg73r585,fg73r639],[6,1856172,25328676,9308659,80700501,16970985,120,60026478147,30000000000,6615489,15931348,-15931348,13039675,-15815528,-12934932,718590]⟩,⟨[fg73r548,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r593,fg73r407,fg73r626,fg73r587,fg73r639],[6,1856172,25328676,9308659,80700501,16970985,120,60026478147,30000000000,6615489,15931348,-15931348,13039675,-11503884,4311644,718590]⟩]
private theorem fg73k21:WidePrice73.allOkay73 15 fg73c21=true:=by decide +kernel
@[reducible] private noncomputable def fg73c22:List FQ.C:=[⟨[fg73r548,fg73r526,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r593,fg73r407,fg73r640,fg73r627,fg73r639],[6,1856172,25328676,9308659,80700501,16970985,120,60026478147,30000000000,6615489,15931348,-15931348,13039675,2880596,12934932,718590]⟩,⟨[fg73r655,fg73r313,fg73r145,fg73r316,fg73r317,fg73r360,fg73r359,fg73r319,fg73r348,fg73r321,fg73r335,fg73r322,fg73r542,fg73r575,fg73r323],[3,3164535,4290474,87687976,9528269,60,7383932,7073511,19054738,12002685,7197741,-2939432,1759749,711465,15014147022]⟩,⟨[fg73r655,fg73r313,fg73r314,fg73r145,fg73r263,fg73r317,fg73r360,fg73r324,fg73r325,fg73r320,fg73r348,fg73r322,fg73r542,fg73r575,fg73r328,fg73r326],[1,1054845,47197951,161606579,40407205,32405415,20,5000714779,4000895,2357837,62410983,-32525563,586583,237155,2357837,87646566]⟩,⟨[fg73r655,fg73r313,fg73r26,fg73r316,fg73r360,fg73r324,fg73r334,fg73r319,fg73r321,fg73r322,fg73r542,fg73r575,fg73r243,fg73r327],[1,1054845,2399847,32405415,20,5004715674,22424274,2357837,15213032,4595526,586583,237155,11926916,11927516]⟩,⟨[fg73r655,fg73r313,fg73r316,fg73r360,fg73r324,fg73r325,fg73r320,fg73r348,fg73r335,fg73r322,fg73r542,fg73r575,fg73r328,fg73r329,fg73r28,fg73r346],[2,2109690,64810830,40,10001429558,8001790,6242153,12813185,17612879,-20906133,1173166,474310,6242153,19056538,12813185,1526479]⟩,⟨[fg73r655,fg73r313,fg73r316,fg73r317,fg73r360,fg73r324,fg73r325,fg73r348,fg73r335,fg73r322,fg73r542,fg73r575,fg73r329,fg73r28,fg73r412],[4,4219380,123379507,6242153,80,20002859116,16003580,31868523,28983605,-16843654,2346332,948620,19386617,6899911,9431348]⟩,⟨[fg73r655,fg73r313,fg73r26,fg73r316,fg73r360,fg73r324,fg73r319,fg73r322,fg73r542,fg73r575,fg73r328,fg73r154,fg73r330,fg73r137,fg73r345,fg73r331],[1,1054845,2399847,32405415,20,5004715674,2357837,-19259506,586583,237155,11927516,30426064,11927516,8001790,15213032,27141148]⟩,⟨[fg73r655,fg73r313,fg73r316,fg73r317,fg73r360,fg73r324,fg73r325,fg73r319,fg73r348,fg73r335,fg73r344,fg73r322,fg73r542,fg73r575,fg73r332,fg73r333],[3,3164535,94259608,2956637,60,15002144337,12002685,7073511,25626370,20012726,6899911,16447185,1759749,711465,25629970,12814985]⟩,⟨[fg73r655,fg73r313,fg73r656,fg73r145,fg73r315,fg73r263,fg73r316,fg73r360,fg73r334,fg73r325,fg73r319,fg73r348,fg73r335,fg73r431,fg73r657],[2,2109690,1173166,5913274,12484306,6572232,64810830,40,20002859116,10009431348,4715674,6571032,23855032,-3665995,474310]⟩,⟨[fg73r655,fg73r313,fg73r656,fg73r145,fg73r315,fg73r263,fg73r316,fg73r360,fg73r334,fg73r325,fg73r319,fg73r348,fg73r335,fg73r559,fg73r658],[2,2109690,1173166,5913274,12484306,6572232,64810830,40,20002859116,10009431348,4715674,6571032,23855032,-3665995,474310]⟩,⟨[fg73r655,fg73r313,fg73r656,fg73r145,fg73r315,fg73r263,fg73r316,fg73r360,fg73r334,fg73r325,fg73r319,fg73r348,fg73r335,fg73r561,fg73r659],[2,2109690,1173166,5913274,12484306,6572232,64810830,40,20002859116,10009431348,4715674,6571032,23855032,3665995,474310]⟩,⟨[fg73r655,fg73r313,fg73r656,fg73r351,fg73r26,fg73r316,fg73r317,fg73r360,fg73r334,fg73r325,fg73r319,fg73r348,fg73r339,fg73r375,fg73r660],[6,6329070,3519498,4141936,10253546,170577458,23855032,120,60008577348,30028294044,14147022,87136256,43571728,7553673,1422930]⟩,⟨[fg73r428,fg73r358,fg73r365,fg73r26,fg73r316,fg73r324,fg73r362,fg73r363,fg73r571,fg73r348,fg73r434,fg73r432,fg73r28,fg73r495,fg73r572,fg73r374],[4,79008184,8427520,620934860,751253472,37923912,19944117170,55882830,157917132,269680388,-73189557,6320640,269680392,157917132,157917132,427599924]⟩,⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r499,fg73r429,fg73r661,fg73r556,fg73r662],[5,10534400,221185810,225268128,832166859,106899981,47404890,50353501032,25000000000,123297523,123303528,98760230,184717966,11312148,7900800,123303528]⟩,⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r499,fg73r429,fg73r663,fg73r558,fg73r662],[5,10534400,221185810,225268128,832166859,106899981,47404890,50353501032,25000000000,123297523,123303528,98760230,184717966,11312148,7900800,123303528]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r429,fg73r506,fg73r360,fg73r576,fg73r564,fg73r578],[1,19752046,44237162,20392920,174653607,13159761,9480978,10054259736,5000000000,82201151,50072488,-7390752,2106880,20550588,1580160,20550588]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r429,fg73r506,fg73r579,fg73r508,fg73r594,fg73r578],[1,19752046,44237162,20392920,174653607,13159761,9480978,10054259736,5000000000,82201151,50072488,-7390752,20550588,2106880,1580160,20550588]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r506,fg73r580,fg73r508,fg73r562,fg73r578,fg73r521],[2,39504092,293662466,164402302,349307214,26319522,18961956,19944117170,10000000000,510521260,-14781504,143695247,4213760,3160320,143695247,205188142]⟩,⟨[fg73r555,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r506,fg73r511,fg73r582,fg73r583,fg73r664,fg73r578,fg73r585],[1,44237162,50959696,174653607,13159761,9480978,9993126184,5000000000,21067599,-7390752,30566776,2106880,8690982,1580160,5267200,-19752046]⟩,⟨[fg73r555,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r506,fg73r582,fg73r664,fg73r578,fg73r586,fg73r587,fg73r588],[3,132711486,61178760,523960821,39479283,28442934,30162779208,15000000000,246603453,-22172256,6320640,4740480,61651764,-6320900,19752046,45850164]⟩,⟨[fg73r555,fg73r26,fg73r263,fg73r316,fg73r313,fg73r359,fg73r334,fg73r363,fg73r506,fg73r664,fg73r586,fg73r587,fg73r589,fg73r590,fg73r28,fg73r214],[3,263440854,69550608,563440104,28442934,132711486,29916175755,15000000000,-101130822,4740480,-6320900,19752046,6320640,9480960,404520585,118437849]⟩,⟨[fg73r555,fg73r351,fg73r145,fg73r90,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r522,fg73r664,fg73r586,fg73r587,fg73r589,fg73r590,fg73r349],[3,132711486,3603,10613124,523487817,50565411,28442934,29916175755,15000000000,50565636,4740480,-6320900,19752046,6320640,9480960,184955292]⟩,⟨[fg73r555,fg73r351,fg73r26,fg73r316,fg73r313,fg73r362,fg73r506,fg73r664,fg73r586,fg73r587,fg73r589,fg73r590,fg73r154,fg73r137,fg73r352,fg73r446],[3,48887241,263440854,563440104,28442934,15000000000,17307027,4740480,-6320900,19752046,6320640,9480960,404520585,83824245,83824245,118437849]⟩,⟨[fg73r555,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r499,fg73r506,fg73r511,fg73r582,fg73r664,fg73r578,fg73r591],[1,44237162,50959696,174653607,13159761,9480978,9993126184,5000000000,21067599,11061064,-7390752,30566776,2106880,1580160,5267200,8690982]⟩,⟨[fg73r555,fg73r358,fg73r145,fg73r315,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r592,fg73r402,fg73r593,fg73r559,fg73r360,fg73r558],[1,19752046,472716829,116295497,43976846,9480978,9972058585,5000000000,111706658,27681099,71918261,236287777,-71918261,49519985,2106880,1580160]⟩,⟨[fg73r555,fg73r358,fg73r498,fg73r351,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r429,fg73r592,fg73r593,fg73r595,fg73r594],[5,98760230,10534400,114285829,225268128,725266878,47404890,50139701070,25000000000,230197504,16403547,85957736,106899981,-123303528,11312148,7900800]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r429,fg73r592,fg73r593,fg73r597,fg73r360,fg73r665],[5,98760230,114285829,225268128,725266878,47404890,50139701070,25000000000,230197504,16403547,85957736,106899981,-123303528,11312148,10534400,7900800]⟩,⟨[fg73r555,fg73r358,fg73r498,fg73r145,fg73r315,fg73r575,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r592,fg73r593,fg73r514,fg73r564,fg73r609],[2,39504092,4213760,681572582,100660456,296668170,18961956,19944117170,10000000000,904703348,99339044,187813368,-484481538,77051547,3160320,725266878]⟩,⟨[fg73r555,fg73r358,fg73r498,fg73r351,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r429,fg73r592,fg73r593,fg73r514,fg73r564,fg73r28,fg73r598],[4,79008184,8427520,97990082,193337340,593336340,37923912,39888234340,20000000000,29397676,78958566,-78958566,5769009,6320640,223526516,32807094]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r575,fg73r316,fg73r313,fg73r334,fg73r363,fg73r603,fg73r593,fg73r507,fg73r604,fg73r360,fg73r558,fg73r28],[2,39504092,52840997,68727255,27941415,375626736,18961956,19944117170,10000000000,35633327,78958566,79643552,-16855137,4213760,3160320,269680390]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r313,fg73r362,fg73r593,fg73r407,fg73r507,fg73r604,fg73r360,fg73r558,fg73r154,fg73r601,fg73r137],[2,39504092,88474324,104360582,375626736,18961956,10000000000,7691912,71266654,79643552,-16855137,4213760,3160320,-15386226,7691912,55882830]⟩,⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r593,fg73r407,fg73r607,fg73r585,fg73r666],[1,2106880,44237162,46561912,170958231,16855137,9480978,10046567624,5000000000,18626359,18627560,-18627560,7541432,-24877302,-19752046,1580160]⟩]
private theorem fg73k22:WidePrice73.allOkay73 15 fg73c22=true:=by decide +kernel
@[reducible] private noncomputable def fg73c23:List FQ.C:=[⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r593,fg73r407,fg73r586,fg73r587,fg73r666],[3,6320640,132711486,139685736,512874693,50565411,28442934,30139702872,15000000000,55879077,55882680,-55882680,22624296,-54879860,19752046,4740480]⟩,⟨[fg73r555,fg73r498,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r593,fg73r407,fg73r608,fg73r591,fg73r666],[1,2106880,44237162,46561912,170958231,16855137,9480978,10046567624,5000000000,18626359,18627560,-18627560,7541432,5125256,19752046,1580160]⟩,⟨[fg73r667,fg73r313,fg73r342,fg73r316,fg73r317,fg73r360,fg73r343,fg73r359,fg73r334,fg73r325,fg73r335,fg73r322,fg73r542,fg73r575,fg73r28],[5,16644685,8013086,197974250,543350,7989430,30604100,16990721,49869149315,24938791800,38111124,-3513716,3828220,1331555,116468712]⟩,⟨[fg73r667,fg73r313,fg73r26,fg73r316,fg73r360,fg73r324,fg73r392,fg73r344,fg73r542,fg73r575,fg73r154,fg73r330,fg73r137,fg73r345,fg73r331,fg73r214],[1,3328937,22366356,39703520,1597886,4987758360,6120820,7330552,765644,266311,24311768,6120820,1686857,11020369,24161883,10233386]⟩,⟨[fg73r667,fg73r313,fg73r342,fg73r316,fg73r317,fg73r343,fg73r359,fg73r334,fg73r325,fg73r335,fg73r322,fg73r542,fg73r390,fg73r668,fg73r28],[5,16644685,8013086,197974250,543350,30604100,16990721,49869149315,24938791800,38111124,-3513716,3828220,7989430,1331555,116468712]⟩,⟨[fg73r667,fg73r313,fg73r26,fg73r316,fg73r324,fg73r392,fg73r344,fg73r542,fg73r390,fg73r668,fg73r154,fg73r330,fg73r137,fg73r345,fg73r331,fg73r214],[1,3328937,22366356,39703520,4987758360,6120820,7330552,765644,1597886,266311,24311768,6120820,1686857,11020369,24161883,10233386]⟩,⟨[fg73r667,fg73r313,fg73r612,fg73r314,fg73r263,fg73r316,fg73r360,fg73r443,fg73r343,fg73r334,fg73r325,fg73r392,fg73r335,fg73r669,fg73r670,fg73r28],[1,3328937,765644,6543569,1686857,39703520,1597886,108670,6012150,9973829863,4987758360,108670,17563938,-1832638,266311,3844996]⟩,⟨[fg73r667,fg73r313,fg73r612,fg73r26,fg73r316,fg73r360,fg73r324,fg73r392,fg73r669,fg73r670,fg73r154,fg73r330,fg73r137,fg73r345,fg73r331,fg73r214],[1,3328937,765644,29696908,39703520,1597886,4987758360,6120820,-1832638,266311,38972872,6120820,1686857,11020369,31492435,17563938]⟩,⟨[fg73r667,fg73r313,fg73r612,fg73r314,fg73r315,fg73r316,fg73r343,fg73r334,fg73r325,fg73r386,fg73r321,fg73r335,fg73r669,fg73r390,fg73r668],[1,3328937,765644,8230426,108670,39703520,6120820,9977566189,4987758360,362612,1686857,17563938,-1832638,1597886,266311]⟩,⟨[fg73r667,fg73r313,fg73r612,fg73r314,fg73r315,fg73r316,fg73r360,fg73r343,fg73r334,fg73r325,fg73r386,fg73r321,fg73r335,fg73r671,fg73r668],[1,3328937,765644,8230426,108670,39703520,1597886,6120820,9977566189,4987758360,362612,1686857,17563938,1832638,266311]⟩,⟨[fg73r667,fg73r313,fg73r612,fg73r26,fg73r316,fg73r317,fg73r360,fg73r343,fg73r334,fg73r325,fg73r348,fg73r344,fg73r339,fg73r672,fg73r670],[4,13315748,3062576,36899368,144463334,14350746,6391544,24483280,39895319452,19951033440,44081476,27203514,21098174,11920243,1065244]⟩,⟨[fg73r667,fg73r313,fg73r612,fg73r26,fg73r316,fg73r317,fg73r343,fg73r334,fg73r325,fg73r348,fg73r344,fg73r339,fg73r672,fg73r390,fg73r668],[4,13315748,3062576,36899368,144463334,14350746,24483280,39895319452,19951033440,44081476,27203514,21098174,11920243,6391544,1065244]⟩,⟨[fg73r667,fg73r313,fg73r612,fg73r26,fg73r316,fg73r317,fg73r360,fg73r343,fg73r334,fg73r325,fg73r348,fg73r344,fg73r339,fg73r673,fg73r674],[4,13315748,3062576,36899368,144463334,14350746,6391544,24483280,39895319452,19951033440,44081476,27203514,21098174,11920243,1065244]⟩]
private theorem fg73k23:WidePrice73.allOkay73 15 fg73c23=true:=by decide +kernel
@[reducible] private noncomputable def fg73c24:List FQ.C:=[⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r506,fg73r360,fg73r675,fg73r577,fg73r676],[10,10713480,65603288,29322156,24678764,73336072,26664928,200,99977307400,50000000000,21752668,24004200,15237246,2437600,6169691,595170,6169691]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r506,fg73r677,fg73r508,fg73r564,fg73r676],[10,10713480,65603288,29322156,24678764,73336072,26664928,200,99977307400,50000000000,21752668,24004200,15237246,6169691,2437600,595170,6169691]⟩,⟨[fg73r497,fg73r358,fg73r145,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r429,fg73r391,fg73r506,fg73r678,fg73r508,fg73r509,fg73r676],[10,10713480,65603288,29322156,24678764,73336072,26664928,200,99977307400,50000000000,21752668,24004200,15237246,6169691,2437600,595170,6169691]⟩,⟨[fg73r497,fg73r145,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r499,fg73r391,fg73r506,fg73r679,fg73r583,fg73r680,fg73r676],[3,17866008,6679172,6496140,22303318,7696982,60,1512482,29993192220,15000000000,3214044,8713742,3966181,731280,7924866,178551,1624035]⟩,⟨[fg73r497,fg73r358,fg73r498,fg73r145,fg73r315,fg73r317,fg73r313,fg73r362,fg73r363,fg73r681,fg73r429,fg73r391,fg73r593,fg73r514,fg73r515,fg73r682,fg73r683],[4,4285392,975040,202247888,70397720,40000400,80,19995461480,4538520,24538720,38035496,9601680,-24538720,-2143079,238068,24538720,73336072]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r429,fg73r506,fg73r360,fg73r675,fg73r577,fg73r676],[10,21455350,45371330,77922756,27247922,273316352,51241608,200,100020184686,50000000000,23438922,46470528,30616056,4786390,12671711,1191940,12671711]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r429,fg73r506,fg73r677,fg73r508,fg73r564,fg73r676],[10,21455350,45371330,77922756,27247922,273316352,51241608,200,100020184686,50000000000,23438922,46470528,30616056,12671711,4786390,1191940,12671711]⟩,⟨[fg73r520,fg73r358,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r429,fg73r506,fg73r678,fg73r508,fg73r509,fg73r676],[10,21455350,45371330,77922756,27247922,273316352,51241608,200,100020184686,50000000000,23438922,46470528,30616056,12671711,4786390,1191940,12671711]⟩,⟨[fg73r520,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r573,fg73r499,fg73r506,fg73r679,fg73r583,fg73r680,fg73r676],[3,9760157,21836330,1242141,82765154,14602234,60,3851242,30019919877,15000000000,11653167,6436605,7644320,1435917,15756273,357582,3223827]⟩,⟨[fg73r684,fg73r685,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r393,fg73r390,fg73r391,fg73r686,fg73r687,fg73r688],[5,1611860,692151,68493918,62129777,18884008,100,50038455417,25011789190,16524829,5894595,10765245,36911283,34004049,598055,8742610,16524829]⟩,⟨[fg73r684,fg73r685,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r393,fg73r390,fg73r391,fg73r387,fg73r686,fg73r689],[12,3868464,126386976,162331328,32101756,240,120064192112,60028294056,90877880,14147028,25836588,141466532,83270880,27015961,1435332,87081580]⟩,⟨[fg73r684,fg73r685,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r393,fg73r390,fg73r391,fg73r387,fg73r686,fg73r688],[2,644744,5172722,24599932,24152502,8253012,40,20021676846,10004715676,8708158,2357838,4306098,11966878,8705758,874261,239222,8708158]⟩,⟨[fg73r684,fg73r685,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r393,fg73r391,fg73r690,fg73r530,fg73r504,fg73r691],[12,3868464,267853508,162331328,32101756,240,120009807160,60028294056,36492928,14147028,25836588,137655832,32696628,54384952,736177,1435332]⟩,⟨[fg73r684,fg73r313,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r391,fg73r506,fg73r400,fg73r692,fg73r693,fg73r535],[3,6459147,75137534,40582832,8025439,60,29994277633,15007073514,949075,3536757,42588115,-736177,14633304,967116,358833,21770395]⟩,⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r342,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r506,fg73r511,fg73r400,fg73r694,fg73r695],[3,6459147,20817720,32548699,360,40583552,8024719,60,29993328558,15007073514,3536757,-736177,21770035,14633304,967116,358833]⟩,⟨[fg73r684,fg73r313,fg73r145,fg73r358,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r390,fg73r391,fg73r394,fg73r402,fg73r395,fg73r628,fg73r575,fg73r696],[4,8612196,149084444,23036468,40101228,80,39991104744,20009431352,4715676,51271664,40111860,12354900,89875260,-35391368,20632379,1289488,478444]⟩,⟨[fg73r684,fg73r313,fg73r685,fg73r145,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r390,fg73r391,fg73r394,fg73r395,fg73r630,fg73r697,fg73r698],[4,8612196,1289488,261996172,40101228,80,40329839928,20009431352,112911728,4715676,231022184,40111860,12354900,-125266628,20632379,478444,179750520]⟩,⟨[fg73r684,fg73r313,fg73r685,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r400,fg73r630,fg73r697,fg73r699,fg73r28],[12,25836588,3868464,83270880,130197676,162331328,32101756,240,119973314232,60028294056,14147028,58533216,-736177,1435332,87081580,174148760]⟩,⟨[fg73r684,fg73r313,fg73r685,fg73r26,fg73r316,fg73r317,fg73r542,fg73r324,fg73r319,fg73r390,fg73r391,fg73r395,fg73r630,fg73r697,fg73r154,fg73r330,fg73r137],[4,8612196,1289488,59545308,48305004,16506024,80,20009431352,4715676,15321560,27756960,-17416316,2657327,478444,7070872,-17416316,27757960]⟩,⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r390,fg73r391,fg73r394,fg73r395,fg73r632,fg73r575,fg73r700],[4,8612196,10345444,65705888,31798980,80,39993835620,20009431352,910292,4715676,15321560,33917540,16506024,-17416316,2657327,1289488,478444]⟩,⟨[fg73r684,fg73r313,fg73r685,fg73r26,fg73r145,fg73r316,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r390,fg73r394,fg73r395,fg73r538,fg73r701,fg73r702],[2,4306098,644744,4828428,16238468,4833744,40,20030115048,10004715676,11520892,2357838,40858018,13785885,-25306777,4095100,239222,27664365]⟩,⟨[fg73r684,fg73r313,fg73r685,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r320,fg73r391,fg73r395,fg73r400,fg73r538,fg73r701,fg73r540,fg73r346],[4,8612196,1289488,9435152,165652324,64811028,80,39991104744,20009431352,32101756,100851928,32101756,83714584,-5595685,478444,82530120,27386080]⟩,⟨[fg73r684,fg73r313,fg73r685,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r400,fg73r538,fg73r701,fg73r540,fg73r412,fg73r28],[12,25836588,3868464,170352460,130197676,162331328,32101756,240,119973314232,60028294056,58533216,-736177,1435332,87081580,14147028,174148760]⟩,⟨[fg73r684,fg73r313,fg73r26,fg73r316,fg73r542,fg73r386,fg73r318,fg73r320,fg73r391,fg73r405,fg73r395,fg73r407,fg73r400,fg73r633,fg73r575,fg73r703,fg73r323],[36,77509764,585425844,583299252,720,53109024,65570872,42441084,314267872,64455232,170235908,118679896,258250536,-50361165,11605392,4305996,180084882168]⟩,⟨[fg73r684,fg73r313,fg73r358,fg73r316,fg73r542,fg73r324,fg73r325,fg73r319,fg73r395,fg73r400,fg73r633,fg73r575,fg73r703,fg73r462,fg73r408,fg73r28,fg73r637],[4,8612196,32698640,64811028,80,19995552372,13878980,4715676,-298442,18914188,-5595685,1289488,478444,32400198,92557356,68451730,77886882]⟩,⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r319,fg73r395,fg73r400,fg73r633,fg73r575,fg73r703,fg73r409,fg73r28,fg73r410],[4,8612196,110287080,64800396,64811028,80,19995552372,13878980,4715676,32101756,83714584,-5595685,1289488,478444,82530120,100851928,32101756]⟩,⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r395,fg73r400,fg73r633,fg73r575,fg73r703,fg73r411,fg73r28,fg73r482,fg73r412],[4,8612196,246920,64800396,64811028,80,19995552372,13878980,4591716,28694504,-5595685,1289488,478444,27510040,100851928,22918324,4715676]⟩,⟨[fg73r684,fg73r313,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r320,fg73r395,fg73r400,fg73r633,fg73r575,fg73r703,fg73r411,fg73r409,fg73r28,fg73r413],[12,25836588,305431028,194433084,240,59986657116,41636940,14147028,55226148,168985512,-16787055,3868464,1435332,96594040,124353000,358070704,55514920]⟩,⟨[fg73r684,fg73r313,fg73r26,fg73r316,fg73r542,fg73r324,fg73r319,fg73r391,fg73r395,fg73r400,fg73r633,fg73r575,fg73r703,fg73r409,fg73r154,fg73r330,fg73r137],[4,8612196,175087476,64811028,80,20009431352,4715676,110287080,32101756,83714584,-5595685,1289488,478444,82530120,-9435152,32101756,27757960]⟩,⟨[fg73r684,fg73r313,fg73r26,fg73r358,fg73r316,fg73r542,fg73r324,fg73r325,fg73r319,fg73r390,fg73r395,fg73r633,fg73r575,fg73r703,fg73r413,fg73r28,fg73r419],[2,4306098,46278678,1112032,32405514,40,9997776186,6939490,2357838,6347008,-8051272,4962505,644744,239222,6939240,57365204,31041390]⟩,⟨[fg73r684,fg73r313,fg73r316,fg73r542,fg73r324,fg73r325,fg73r391,fg73r405,fg73r395,fg73r400,fg73r633,fg73r575,fg73r703,fg73r28,fg73r412,fg73r242,fg73r418],[4,8612196,64811028,80,19995552372,13878980,74035638,46278678,138836034,112068428,-5595685,1289488,478444,26816290,4715676,106734278,88407670]⟩,⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r320,fg73r395,fg73r422,fg73r400,fg73r633,fg73r575,fg73r703,fg73r28,fg73r420],[4,8612196,38711392,37414316,64811028,80,19995552372,13878980,4715676,4715676,5477216,50851288,-5595685,1289488,478444,100851928,33235176]⟩]
private theorem fg73k24:WidePrice73.allOkay73 16 fg73c24=true:=by decide +kernel
@[reducible] private noncomputable def fg73c25:List FQ.C:=[⟨[fg73r684,fg73r313,fg73r685,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r400,fg73r552,fg73r704],[4,8612196,1289488,4803180,60244136,64811028,80,39991104744,20009431352,4715676,27545496,4591716,13775148,18326608,28694504,5595685,478444]⟩,⟨[fg73r684,fg73r313,fg73r685,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r400,fg73r691,fg73r554],[4,8612196,1289488,4803180,60244136,64811028,80,39991104744,20009431352,4715676,27545496,4591716,13775148,18326608,28694504,478444,5595685]⟩,⟨[fg73r684,fg73r685,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r394,fg73r395,fg73r407,fg73r403,fg73r404,fg73r705],[6,1934232,26147474,81322981,64934321,1291889,120,59986657116,30014147028,7073514,30983132,15495166,-15495166,13286635,-14642018,-12918294,717666]⟩,⟨[fg73r684,fg73r685,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r394,fg73r395,fg73r407,fg73r424,fg73r425,fg73r705],[6,1934232,26147474,81322981,64934321,1291889,120,59986657116,30014147028,7073514,30983132,15495166,-15495166,13286635,-10335920,4306098,717666]⟩,⟨[fg73r684,fg73r685,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r394,fg73r395,fg73r407,fg73r536,fg73r426,fg73r705],[6,1934232,26147474,81322981,64934321,1291889,120,59986657116,30014147028,7073514,30983132,15495166,-15495166,13286635,1723724,12918294,717666]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r528,fg73r506,fg73r360,fg73r706,fg73r616,fg73r676],[5,12927310,25161115,38219912,12141029,137028909,25250071,100,50014911872,25000000000,13943859,23902816,15586297,1680525,6521222,718170,6521222]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r528,fg73r506,fg73r707,fg73r533,fg73r618,fg73r676],[5,12927310,25161115,38219912,12141029,137028909,25250071,100,50014911872,25000000000,13943859,23902816,15586297,6521222,1680525,718170,6521222]⟩,⟨[fg73r525,fg73r358,fg73r351,fg73r315,fg73r575,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r573,fg73r528,fg73r506,fg73r708,fg73r533,fg73r534,fg73r676],[5,12927310,25161115,38219912,12141029,137028909,25250071,100,50014911872,25000000000,13943859,23902816,15586297,6521222,1680525,718170,6521222]⟩,⟨[fg73r525,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r359,fg73r334,fg73r363,fg73r573,fg73r527,fg73r506,fg73r511,fg73r709,fg73r623,fg73r710,fg73r676],[6,21908843,41864384,166434446,28300330,120,8284495,60043604154,30000000000,25302600,15512772,14704046,1714281,2016630,32197620,861804,6325650]⟩,⟨[fg73r525,fg73r358,fg73r316,fg73r313,fg73r362,fg73r363,fg73r681,fg73r528,fg73r603,fg73r593,fg73r633,fg73r360,fg73r634,fg73r28,fg73r711,fg73r682,fg73r712],[2,5170924,64911592,40,9994616059,5383941,1170400,4613452,1637364,-4685390,4753266,672210,287268,61265622,8427082,1170400,32978602]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r26,fg73r435,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r718,fg73r557],[1,594662,123867,247734,6704733,1683875,12827800,2774265,681746,10007805992,5000000000,10084885,4682213,7084622,3387980,297179,5053158]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r719,fg73r720,fg73r557],[12,7135944,1486404,2972808,80456796,147198100,40026680,8180952,120066729904,60000000000,94076620,67775283,98486464,40655760,1882273,3566148,67373396]⟩,⟨[fg73r713,fg73r358,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r721,fg73r360,fg73r720,fg73r557],[12,7135944,2972808,80456796,147198100,40026680,8180952,120066729904,60000000000,94076620,67379414,98486464,40655760,1882273,1486404,3566148,67373396]⟩,⟨[fg73r713,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r723,fg73r502,fg73r560,fg73r724,fg73r720],[4,495468,990936,74776072,61815704,2726984,40072649428,20000000000,81765000,2378648,5253949,14144476,592556,9708128,37656456,5747411,1188716]⟩,⟨[fg73r713,fg73r358,fg73r314,fg73r26,fg73r263,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r522,fg73r511,fg73r725,fg73r726,fg73r727,fg73r728],[6,3567972,20327880,51704943,3603,75481323,18131067,4090476,59986326642,30000000000,300,1882273,33683095,18130164,743202,1486404,1783074]⟩,⟨[fg73r713,fg73r358,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r729,fg73r360,fg73r730],[12,7135944,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,4758242,71566868,42802270,15455554,98082544,-18131067,1486404,3566148]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r26,fg73r315,fg73r316,fg73r313,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r731,fg73r720,fg73r361],[12,7135944,1486404,2972808,163431056,24716436,187224780,8180952,27346716,6017,71566868,42802270,15455554,98082544,18131067,3566148,60000000000]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r720,fg73r732],[12,7135944,1486404,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,18137084,71566868,42802270,15455554,98082544,3566148,18131067]⟩,⟨[fg73r713,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r733,fg73r585,fg73r734,fg73r735],[12,1486404,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,2984221,71566868,42802270,15455554,90946600,-7135944,3566148,18131067]⟩,⟨[fg73r713,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r407,fg73r551,fg73r736,fg73r734,fg73r737],[12,1486404,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,7135944,13688079,71566868,42802270,15455554,90946600,3566148,18131067]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r26,fg73r435,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r718,fg73r557],[1,594707,123862,247752,9434811,1683694,12827723,2774342,742901,10005075658,5000000000,7354500,4682311,7084697,6118057,297170,5053184]⟩,⟨[fg73r738,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r502,fg73r739,fg73r719,fg73r720],[6,743172,1486512,109420066,73598950,20013440,4457406,59997859688,30000000000,11532740,3568242,200977,55833050,14561784,19124708,941173,1783020]⟩,⟨[fg73r738,fg73r358,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r721,fg73r360,fg73r720,fg73r557],[6,3568242,1486512,56608866,73598950,20013440,4457406,60016984396,30000000000,30657448,33689468,49242958,36708342,941173,743172,1783020,33686492]⟩,⟨[fg73r738,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r723,fg73r502,fg73r560,fg73r724,fg73r720],[2,247724,495504,42848258,30907886,1485802,20030864832,10000000000,35422516,1189414,2626995,12532358,296244,4853928,18828464,2873727,594340]⟩,⟨[fg73r738,fg73r358,fg73r314,fg73r26,fg73r263,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r522,fg73r511,fg73r725,fg73r726,fg73r727,fg73r728],[6,3568242,36708342,51704670,3597,75481296,18131094,4457406,59986326948,30000000000,318,1882346,33682895,18130026,743172,1486512,1783020]⟩,⟨[fg73r738,fg73r358,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r729,fg73r360,fg73r730],[6,3568242,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,2378720,52164098,21400930,7727878,49041538,-9065547,743172,1783020]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r720,fg73r732],[6,3568242,743172,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,9068522,52164098,21400930,7727878,49041538,1783020,9065547]⟩,⟨[fg73r738,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r733,fg73r585,fg73r734,fg73r735],[6,743172,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,1492189,52164098,21400930,7727878,45473296,-3568242,1783020,9065547]⟩,⟨[fg73r738,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r407,fg73r551,fg73r736,fg73r734,fg73r737],[6,743172,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,3568242,6843933,52164098,21400930,7727878,45473296,1783020,9065547]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r26,fg73r435,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r718,fg73r557],[1,3262315,679639,1359277,38289509,9243289,47552610,15223903,3742280,10042952613,5000000000,55458313,25691084,38876075,18486270,1631133,27729603]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r719,fg73r720,fg73r557],[12,39147780,8155668,16311324,459474108,533658164,219659992,44907360,120367538732,60000000000,517607132,371909013,540459212,221835240,10330307,19573596,369728392]⟩,⟨[fg73r740,fg73r358,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r721,fg73r360,fg73r720,fg73r557],[12,39147780,16311324,459474108,533658164,219659992,44907360,120367538732,60000000000,517607132,369734374,540459212,221835240,10330307,8155668,19573596,369728392]⟩]
private theorem fg73k25:WidePrice73.allOkay73 16 fg73c25=true:=by decide +kernel
@[reducible] private noncomputable def fg73c26:List FQ.C:=[⟨[fg73r740,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r723,fg73r502,fg73r560,fg73r724,fg73r720],[4,2718556,5437108,416319900,247845588,14969120,40399090580,20000000000,449113380,13049260,28819769,77205544,3260464,53283264,206618136,31536331,6524532]⟩,⟨[fg73r740,fg73r358,fg73r314,fg73r26,fg73r263,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r522,fg73r511,fg73r725,fg73r726,fg73r727,fg73r728],[6,19573890,110917620,293353323,3603,277159389,99499689,22453680,59924965800,30000000000,324,10330307,184860593,99498786,4077834,8155662,9786798]⟩,⟨[fg73r740,fg73r358,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r729,fg73r360,fg73r730],[12,39147780,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,26103530,391472432,234886996,84818596,538271956,-99499689,8155668,19573596]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r26,fg73r315,fg73r316,fg73r313,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r731,fg73r720,fg73r361],[12,39147780,8155668,16311324,916173224,136993524,753318156,44907360,150068400,5975,391472432,234886996,84818596,538271956,99499689,19573596,60000000000]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r720,fg73r732],[12,39147780,8155668,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,99505664,391472432,234886996,84818596,538271956,19573596,99499689]⟩,⟨[fg73r740,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r733,fg73r585,fg73r734,fg73r735],[12,8155668,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,16322719,391472432,234886996,84818596,499124176,-39147780,19573596,99499689]⟩,⟨[fg73r740,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r407,fg73r551,fg73r736,fg73r734,fg73r737],[12,8155668,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,39147780,75048897,391472432,234886996,84818596,499124176,19573596,99499689]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r26,fg73r435,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r718,fg73r557],[1,150000050,679645,1359275,38290487,9243303,47552618,15223895,387933,10042951659,5000000000,55457368,25691073,38876060,18487247,1631132,27729604]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r739,fg73r719,fg73r720],[4,533667608,2718580,5437100,399647588,177886068,73219984,1551732,39999266200,20000000000,49289036,66332592,726853,197191808,123242820,3443427,6524528]⟩,⟨[fg73r741,fg73r358,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r721,fg73r360,fg73r720,fg73r557],[4,600000200,5437100,153161948,177886068,73219984,1551732,40122509020,20000000000,172531856,123244826,180153048,73948988,3443427,2718580,6524528,123242820]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r739,fg73r560,fg73r724,fg73r720],[4,533667608,2718580,5437100,472867572,251106052,1551732,40365366120,20000000000,415388956,66332592,30449991,123971824,50022836,219659952,33166565,6524528]⟩,⟨[fg73r741,fg73r358,fg73r314,fg73r26,fg73r263,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r522,fg73r511,fg73r725,fg73r726,fg73r727,fg73r728],[2,300000100,36974494,97784463,1199,92386461,33166565,775866,19974988582,10000000000,98,3443427,61620211,33166296,1359290,2718550,3262264]⟩,⟨[fg73r741,fg73r358,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r729,fg73r360,fg73r730],[12,1800000600,16311300,779191468,753318156,4655196,120136981488,60000000000,287049996,26103562,391484080,234887066,84818558,538272008,-99499695,8155740,19573584]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r26,fg73r315,fg73r316,fg73r313,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r731,fg73r720,fg73r361],[12,1800000600,8155740,16311300,916172956,136981488,753318156,4655196,150068508,6013,391484080,234887066,84818558,538272008,99499695,19573584,60000000000]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r391,fg73r407,fg73r551,fg73r725,fg73r720,fg73r732],[12,1800000600,8155740,16311300,779191468,753318156,4655196,120136981488,60000000000,287049996,99505708,391484080,234887066,84818558,538272008,19573584,99499695]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r528,fg73r506,fg73r360,fg73r706,fg73r616,fg73r676],[1,2155822,4221446,1986099,12146116,4132465,20,10010932862,5000000000,2406549,4393848,3957346,2607935,309362,1098462,119765,1098462]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r528,fg73r506,fg73r707,fg73r533,fg73r618,fg73r676],[1,2155822,4221446,1986099,12146116,4132465,20,10010932862,5000000000,2406549,4393848,3957346,2607935,1098462,309362,119765,1098462]⟩,⟨[fg73r548,fg73r358,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r528,fg73r506,fg73r708,fg73r533,fg73r534,fg73r676],[1,2155822,4221446,1986099,12146116,4132465,20,10010932862,5000000000,2406549,4393848,3957346,2607935,1098462,309362,119765,1098462]⟩,⟨[fg73r548,fg73r351,fg73r315,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r527,fg73r522,fg73r511,fg73r709,fg73r623,fg73r710,fg73r676],[2,8442892,5057933,26900167,5656995,40,20014691189,10000000000,2205163,7265496,4311644,2100535,2537000,618724,9181936,239530,1816374]⟩,⟨[fg73r548,fg73r358,fg73r316,fg73r313,fg73r362,fg73r363,fg73r681,fg73r603,fg73r593,fg73r532,fg73r633,fg73r360,fg73r634,fg73r28,fg73r711,fg73r682,fg73r712],[6,12934932,97671486,120,29986034307,13965693,7580186,12557662,17321786,13395024,2382135,1856172,718590,151898136,12771014,7580186,43470510]⟩,⟨[fg73r742,fg73r743,fg73r26,fg73r435,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r744,fg73r745,fg73r391,fg73r746,fg73r687],[1,586583,7115072,6678518,30655749,1749666,20,10004928101,5004715674,3498543,2357837,1054845,6645731,19928857,237155,5035782]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r26,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r744,fg73r745,fg73r391,fg73r661,fg73r746,fg73r747],[10,5865830,112157114,2565334,43571728,269771854,54282296,200,100014295580,50047156740,23578370,10548450,52885126,87131456,1696523,2371550,43571728]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r744,fg73r745,fg73r391,fg73r431,fg73r748,fg73r687],[6,3519498,32436886,10253546,170577458,23855032,120,60008577348,30028294044,14147022,6329070,66588458,87136256,929531,1422930,43571728]⟩,⟨[fg73r742,fg73r743,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r744,fg73r745,fg73r391,fg73r431,fg73r748,fg73r747,fg73r749],[14,8212162,263909358,354736106,98939704,280,140409515476,70066019436,129833888,33009718,14767830,211706114,164281550,23807887,3320170,129833888,114722448]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r744,fg73r391,fg73r431,fg73r748,fg73r747,fg73r750],[12,7038996,165720560,45985554,334303250,54561730,240,120078819690,60056588088,20554998,28294044,12658140,126310850,5284895,2845860,20554998,52885126]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r744,fg73r391,fg73r690,fg73r431,fg73r748,fg73r508],[6,3519498,32436886,53825274,170577458,23855032,120,60008577348,30028294044,14147022,6329070,87136256,43571728,929531,1422930,23016730]⟩,⟨[fg73r742,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r744,fg73r745,fg73r391,fg73r723,fg73r690,fg73r433,fg73r751,fg73r575],[1,4412188,11952758,29423536,20,10001429558,5004715674,2357837,1054845,2842162,18498548,2981879,6267995,1053523,237155,586583]⟩,⟨[fg73r742,fg73r743,fg73r351,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r744,fg73r391,fg73r723,fg73r690,fg73r560,fg73r751,fg73r561],[1,586583,9798622,31847892,32265698,20,10001429558,5004715674,2357837,1054845,29867196,139717,3425833,11368648,237155,2474604]⟩,⟨[fg73r742,fg73r743,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r744,fg73r391,fg73r723,fg73r690,fg73r560,fg73r752,fg73r753],[1,586583,22049270,32265698,20,10011228180,5004715674,9798622,2357837,1054845,20068574,139717,3425833,11368648,1763139,237155]⟩,⟨[fg73r742,fg73r743,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r744,fg73r391,fg73r723,fg73r690,fg73r560,fg73r565,fg73r748],[1,586583,22049270,32265698,20,10011228180,5004715674,9798622,2357837,1054845,20068574,139717,3425833,11368648,1763139,237155]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r26,fg73r263,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r522,fg73r754,fg73r755,fg73r756],[3,3164535,16218443,25983106,21785864,86218260,10997985,60,30004288674,15014147022,7073511,43568128,929531,13442034,1759749,711465]⟩,⟨[fg73r742,fg73r313,fg73r351,fg73r145,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r394,fg73r402,fg73r395,fg73r559,fg73r575,fg73r757],[2,2109690,13581190,180447034,17222122,40,20002859116,10009431348,4715674,38627352,77233258,23794354,75400042,-23794354,16842243,1173166,474310]⟩]
private theorem fg73k26:WidePrice73.allOkay73 16 fg73c26=true:=by decide +kernel
@[reducible] private noncomputable def fg73c27:List FQ.C:=[⟨[fg73r742,fg73r313,fg73r743,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r320,fg73r745,fg73r391,fg73r394,fg73r395,fg73r595,fg73r758,fg73r759],[4,4219380,2346332,289969940,8299684,19102552,80,40005718232,20018862696,9431348,65434016,130825140,51109712,-41678364,-2537949,948620,121248364]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r351,fg73r316,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r745,fg73r394,fg73r395,fg73r595,fg73r758,fg73r760,fg73r761],[2,2109690,1173166,56075534,60011136,40,20156617336,10009431348,51252740,4715674,98343818,2399847,-53652587,15110948,474310,98333095,70308078]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r320,fg73r391,fg73r395,fg73r754,fg73r595,fg73r758,fg73r762,fg73r346],[2,2109690,1173166,33287882,65651822,64810830,40,20002859116,10009431348,23855032,60852128,23855032,56671420,-3665995,474310,54282296,19139358]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r745,fg73r391,fg73r395,fg73r595,fg73r758,fg73r412],[10,10548450,5865830,112157114,2565334,269771854,54282296,200,100014295580,50047156740,43571728,42336676,87131456,-43571728,8811173,2371550,67150098]⟩,⟨[fg73r742,fg73r313,fg73r351,fg73r145,fg73r358,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r395,fg73r597,fg73r575,fg73r763,fg73r764],[1,1054845,42482126,161606579,85288729,32405415,20,10001429558,5004715674,2357837,166096780,62410983,-85288729,14369710,586583,237155,134885927]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r754,fg73r597,fg73r575,fg73r763,fg73r765],[6,6329070,32436886,53825274,170577458,23855032,120,60008577348,30028294044,14147022,87136256,26884068,929531,3519498,1422930,43571728]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r145,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r745,fg73r391,fg73r394,fg73r395,fg73r514,fg73r766,fg73r609],[3,3164535,1759749,315864664,12251993,60,30262101723,15014147022,85937683,7073511,243397584,102268697,42482126,-128419809,21868067,711465,192247151]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r316,fg73r317,fg73r542,fg73r318,fg73r320,fg73r391,fg73r395,fg73r754,fg73r514,fg73r766,fg73r598,fg73r600,fg73r28,fg73r323],[9,9493605,5279247,254937908,36710827,180,24005370,21220533,51823031,-2784837,34756428,1858436,2134395,188252879,127536682,51162867,45042441066]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r395,fg73r754,fg73r514,fg73r766,fg73r598,fg73r600,fg73r28,fg73r410],[2,2109690,1173166,4799694,64810830,40,20002859116,10009431348,4715674,23855032,56671420,-3665995,474310,94140010,39857714,60852128,23855032]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r351,fg73r145,fg73r317,fg73r542,fg73r324,fg73r325,fg73r320,fg73r745,fg73r391,fg73r395,fg73r514,fg73r766,fg73r600,fg73r482],[1,1054845,586583,177368053,161606579,32405415,20,5000714779,4000895,2357837,166096780,62410983,-85288729,14369710,237155,134885927,87646566]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r320,fg73r391,fg73r395,fg73r754,fg73r514,fg73r766,fg73r524,fg73r346],[2,2109690,1173166,33287882,65651822,64810830,40,20002859116,10009431348,23855032,60852128,23855032,56671420,-3665995,474310,54282296,19139358]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r391,fg73r754,fg73r514,fg73r766,fg73r524,fg73r767,fg73r412],[2,2109690,1173166,9432850,65651822,64810830,40,20002859116,10009431348,60852128,8961356,-3665995,474310,30427264,23855032,4715674]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r320,fg73r391,fg73r395,fg73r754,fg73r514,fg73r766,fg73r524,fg73r768],[4,4219380,2346332,596628212,8299684,121321976,80,40005718232,20018862696,9431348,233044564,9431348,36785408,-28092805,948620,153329136,325687212]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r320,fg73r391,fg73r395,fg73r754,fg73r514,fg73r766,fg73r769,fg73r770],[4,4219380,2346332,68320402,119124453,10497207,80,40005718232,20018862696,9431348,79715428,9431348,36785408,10239479,948620,42504367,49291462]⟩,⟨[fg73r742,fg73r313,fg73r90,fg73r316,fg73r542,fg73r318,fg73r319,fg73r320,fg73r391,fg73r405,fg73r395,fg73r407,fg73r754,fg73r604,fg73r575,fg73r753,fg73r323],[42,44303490,557829496,1918856926,840,112025060,36174016,62855138,1007161516,170149522,461278644,39677028,430147676,-76985895,24636486,9960510,210198058308]⟩,⟨[fg73r742,fg73r313,fg73r145,fg73r358,fg73r316,fg73r542,fg73r324,fg73r325,fg73r319,fg73r391,fg73r405,fg73r407,fg73r754,fg73r604,fg73r575,fg73r753,fg73r771],[2,2109690,54943179,1319841,64810830,40,10001429558,8001790,4715674,20375179,439947,23855032,7201568,-3665995,1173166,474310,19922482]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r319,fg73r395,fg73r754,fg73r604,fg73r575,fg73r753,fg73r411,fg73r772,fg73r28],[2,2109690,46429946,4799694,64810830,40,10001429558,8001790,4715674,11927516,32816388,-3665995,1173166,474310,11927516,18499748,60852128]⟩,⟨[fg73r742,fg73r313,fg73r26,fg73r316,fg73r542,fg73r324,fg73r319,fg73r391,fg73r395,fg73r754,fg73r604,fg73r575,fg73r753,fg73r772,fg73r154,fg73r330,fg73r137],[2,2109690,98939704,64810830,40,10009431348,4715674,94140010,23855032,56671420,-3665995,1173166,474310,54282296,-33287882,23855032,16003580]⟩,⟨[fg73r742,fg73r313,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r320,fg73r391,fg73r395,fg73r407,fg73r422,fg73r754,fg73r604,fg73r575,fg73r753,fg73r415],[6,6329070,45073165,194432490,120,30004288674,24005370,14147022,18858631,14147022,49578629,1567889,61449668,-10997985,3519498,1422930,34616763]⟩,⟨[fg73r742,fg73r313,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r391,fg73r405,fg73r395,fg73r754,fg73r604,fg73r575,fg73r753,fg73r416,fg73r466,fg73r412],[12,12658140,162513381,388864980,240,60008577348,48010740,361979243,73998992,182563584,122899336,-21995970,7038996,2845860,39433392,3133525,28294044]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r754,fg73r565,fg73r773],[6,6329070,3519498,33166342,46523586,194432490,120,60008577348,30028294044,14147022,103689600,17282800,51848400,19716696,61449668,10997985,1422930]⟩,⟨[fg73r742,fg73r313,fg73r743,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r754,fg73r748,fg73r566],[6,6329070,3519498,33166342,46523586,194432490,120,60008577348,30028294044,14147022,103689600,17282800,51848400,19716696,61449668,1422930,10997985]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r391,fg73r395,fg73r774,fg73r404,fg73r763,fg73r775],[10,5865830,114722448,41006394,269771854,54282296,200,100021991582,50047156740,2565334,23578370,84566122,-43571728,-52885126,-10548450,2371550,8811173]⟩,⟨[fg73r742,fg73r314,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r391,fg73r395,fg73r774,fg73r404,fg73r763,fg73r776,fg73r575],[10,114722448,41006394,269771854,54282296,200,100021991582,50047156740,2565334,23578370,84566122,-43571728,-52885126,-10548450,2371550,8811173,5865830]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r774,fg73r404,fg73r763,fg73r777],[6,3519498,33166342,46523586,194432490,120,60008577348,30028294044,14147022,103689600,17282800,51848400,19716696,55120598,-6329070,1422930,10997985]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r391,fg73r395,fg73r778,fg73r425,fg73r763,fg73r779],[10,5865830,114722448,41006394,269771854,54282296,200,100021991582,50047156740,2565334,23578370,84566122,-43571728,-49368976,3516150,2371550,8811173]⟩,⟨[fg73r742,fg73r314,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r391,fg73r395,fg73r407,fg73r778,fg73r425,fg73r763,fg73r575],[3,36178969,17588622,86218260,10997985,60,30022356414,15014147022,6022580,7073511,23607602,-6022580,8811173,-712816,1054845,711465,1759749]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r319,fg73r391,fg73r405,fg73r395,fg73r407,fg73r778,fg73r425,fg73r763,fg73r780],[6,3519498,33166342,46523586,194432490,120,60008577348,30028294044,14147022,103689600,17282800,51848400,19716696,57230288,2109690,1422930,10997985]⟩,⟨[fg73r742,fg73r743,fg73r314,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r744,fg73r391,fg73r405,fg73r394,fg73r395,fg73r407,fg73r781,fg73r763],[21,12318243,306976885,549803718,23261793,420,210030020718,105099029154,49514577,9778118,176819256,11566042,53724102,-19025976,38546127,12373627,4980255]⟩,⟨[fg73r782,fg73r313,fg73r145,fg73r316,fg73r360,fg73r343,fg73r359,fg73r334,fg73r325,fg73r477,fg73r335,fg73r344,fg73r322,fg73r542,fg73r575,fg73r783],[1,1649294,8177340,48391331,20,5271987,200,9978911852,4989456026,150,27838495,599,-14066088,574557,460158,673916]⟩,⟨[fg73r782,fg73r313,fg73r145,fg73r316,fg73r343,fg73r359,fg73r334,fg73r325,fg73r477,fg73r335,fg73r344,fg73r322,fg73r542,fg73r575,fg73r390,fg73r696],[1,1649294,8177340,48391331,5271987,200,9978911852,4989456026,150,27838495,599,-14066088,574557,460158,20,673916]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r314,fg73r26,fg73r145,fg73r263,fg73r316,fg73r360,fg73r343,fg73r334,fg73r325,fg73r335,fg73r669,fg73r701],[4,6597176,2298228,1840632,996,600,32709360,1400,193565324,80,21087948,39915646808,19957824104,111356376,-14066687,2695664]⟩]
private theorem fg73k27:WidePrice73.allOkay73 16 fg73c27=true:=by decide +kernel
@[reducible] private noncomputable def fg73c28:List FQ.C:=[⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r314,fg73r26,fg73r145,fg73r263,fg73r316,fg73r343,fg73r334,fg73r325,fg73r335,fg73r669,fg73r390,fg73r696],[4,6597176,2298228,1840632,996,600,32709360,1400,193565324,21087948,39915646808,19957824104,111356376,-14066687,80,2695664]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r314,fg73r26,fg73r145,fg73r263,fg73r316,fg73r360,fg73r343,fg73r334,fg73r325,fg73r335,fg73r671,fg73r705],[4,6597176,2298228,1840632,996,600,32709360,1400,193565324,80,21087948,39915646808,19957824104,111356376,14066687,2695664]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r351,fg73r26,fg73r316,fg73r317,fg73r360,fg73r343,fg73r334,fg73r325,fg73r348,fg73r339,fg73r672,fg73r685,fg73r700],[4,6597176,2298228,69827156,41527424,156446532,37118792,80,21087948,39915646808,19957824104,41528224,37120192,13772757,1840632,2695664]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r351,fg73r26,fg73r316,fg73r317,fg73r343,fg73r334,fg73r325,fg73r348,fg73r339,fg73r672,fg73r390,fg73r696],[4,6597176,2298228,1840632,69827156,41527424,156446532,37118792,21087948,39915646808,19957824104,41528224,37120192,13772757,80,2695664]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r351,fg73r26,fg73r316,fg73r317,fg73r360,fg73r343,fg73r334,fg73r325,fg73r348,fg73r339,fg73r785,fg73r786],[4,6597176,2298228,1840632,69827156,41527424,156446532,37118792,80,21087948,39915646808,19957824104,41528224,37120192,2695664,11077093]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r26,fg73r316,fg73r360,fg73r343,fg73r334,fg73r325,fg73r339,fg73r785,fg73r535,fg73r214,fg73r787,fg73r28],[1,1649294,574557,460158,27838645,48391331,20,5271987,9978911702,4989456026,599,673916,27838845,27839094,4190438,47500848]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r26,fg73r316,fg73r360,fg73r324,fg73r392,fg73r344,fg73r673,fg73r785,fg73r535,fg73r154,fg73r330,fg73r137,fg73r345],[4,6597176,2298228,1840632,42176496,193565324,80,19957824104,21087948,111356376,11076743,2695664,42177296,-32709360,21087948,1400,69178084]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r145,fg73r316,fg73r317,fg73r360,fg73r334,fg73r325,fg73r348,fg73r673,fg73r785,fg73r349,fg73r788,fg73r31],[4,6597176,2298228,1840632,451128492,61121198,132444126,80,39915646808,19957824104,111355380,21621067,2695664,174621422,21087948,111354580]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r26,fg73r316,fg73r317,fg73r360,fg73r334,fg73r325,fg73r348,fg73r673,fg73r785,fg73r349,fg73r788,fg73r436],[4,6597176,2298228,1840632,225564246,173903321,19662003,80,39915646808,19957824104,111355380,21621067,2695664,61839299,21087948,114209666]⟩,⟨[fg73r782,fg73r313,fg73r612,fg73r784,fg73r351,fg73r26,fg73r316,fg73r317,fg73r360,fg73r343,fg73r334,fg73r325,fg73r348,fg73r673,fg73r785,fg73r789],[4,6597176,2298228,1840632,32706964,78647616,156446532,37118792,80,21087948,39915646808,19957824104,41528224,1797045,2695664,37120192]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r429,fg73r506,fg73r360,fg73r675,fg73r564,fg73r676],[5,98760230,221185810,225268128,832166859,106899981,47404890,50353501032,25000000000,123297523,123303528,85957736,45248592,10534400,30825882,7900800,30825882]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r429,fg73r506,fg73r677,fg73r508,fg73r594,fg73r676],[5,98760230,221185810,225268128,832166859,106899981,47404890,50353501032,25000000000,123297523,123303528,85957736,45248592,30825882,10534400,7900800,30825882]⟩,⟨[fg73r555,fg73r358,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r429,fg73r506,fg73r678,fg73r508,fg73r562,fg73r676],[5,98760230,221185810,225268128,832166859,106899981,47404890,50353501032,25000000000,123297523,123303528,85957736,45248592,30825882,10534400,7900800,30825882]⟩,⟨[fg73r555,fg73r351,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r573,fg73r499,fg73r506,fg73r511,fg73r679,fg73r583,fg73r790,fg73r676],[3,132711486,142344688,502892021,60548083,28442934,30168997752,15000000000,63202797,63206400,59256138,19965344,17959528,6320640,89279346,4740480,15801600]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r661,fg73r792,fg73r687],[1,765644,11020319,1795527,33848874,5854646,1597886,6120820,9987588624,4987758360,13758761,3328937,11354753,1094685,266311,7541503]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r393,fg73r390,fg73r661,fg73r792,fg73r747],[10,7656440,110203190,100743588,2722264,57490658,298922454,98112746,15978860,99738298630,49877583600,61208200,33289370,200115186,30729993,2663110,118698858]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r793,fg73r705,fg73r687],[1,765644,11020319,1795527,33848874,5854646,1597886,6120820,9987588624,4987758360,13758761,3328937,11354753,1094685,266311,7541503]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r393,fg73r390,fg73r793,fg73r705,fg73r747],[10,7656440,110203190,100743588,2722264,57490658,298922454,98112746,15978860,99738298630,49877583600,61208200,33289370,200115186,30729993,2663110,118698858]⟩,⟨[fg73r791,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r628,fg73r575,fg73r705,fg73r687],[1,11020319,1795527,33848874,5854646,1597886,6120820,9987588624,4987758360,13758761,3328937,11354753,1094685,765644,266311,7541503]⟩,⟨[fg73r791,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r392,fg73r393,fg73r390,fg73r530,fg73r628,fg73r575,fg73r705,fg73r747],[1,6719396,11794728,30752430,8951090,1597886,9983335399,4987758360,3168512,6120820,3328937,14850411,4300923,2642907,765644,266311,9289332]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r26,fg73r316,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r723,fg73r560,fg73r705,fg73r687],[1,765644,7355043,1107307,36038244,1597886,6120820,9998141631,4987758360,24311768,3328937,6976013,3665276,2902834,266311,5352133]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r392,fg73r393,fg73r390,fg73r530,fg73r560,fg73r794,fg73r705,fg73r747],[1,765644,9333462,29696908,39703520,1597886,10012802735,4987758360,38972872,6120820,3328937,8513387,1686857,23684758,1832638,266311,6120820]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r316,fg73r317,fg73r542,fg73r443,fg73r343,fg73r334,fg73r325,fg73r392,fg73r506,fg73r400,fg73r692,fg73r795,fg73r28,fg73r796],[2,6657874,22040638,60156245,19250795,3195772,3591054,8650586,19947659726,9975516720,3591054,23840486,14114380,1531288,532622,942564,22624509]⟩,⟨[fg73r791,fg73r313,fg73r26,fg73r263,fg73r316,fg73r542,fg73r343,fg73r359,fg73r334,fg73r325,fg73r506,fg73r400,fg73r694,fg73r797,fg73r28,fg73r214],[1,3328937,17455268,8230476,39703520,1597886,6120820,11020319,9973829863,4987758360,-7330552,7057190,765644,266311,38972872,17563938]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r145,fg73r316,fg73r317,fg73r542,fg73r359,fg73r334,fg73r325,fg73r506,fg73r400,fg73r694,fg73r797,fg73r349,fg73r353],[1,3328937,9224792,20420944,24855066,14848454,1597886,1795527,9973829863,4987758360,22366356,7057190,765644,266311,26981424,6120820]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r316,fg73r317,fg73r542,fg73r443,fg73r343,fg73r334,fg73r325,fg73r392,fg73r506,fg73r400,fg73r694,fg73r797,fg73r28,fg73r354],[2,6657874,22040638,67697748,11709292,3195772,3591054,16192089,19947659726,9975516720,3591054,8757480,14114380,1531288,532622,31108576,7541503]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r324,fg73r392,fg73r506,fg73r400,fg73r694,fg73r797,fg73r154,fg73r330,fg73r137,fg73r331],[1,3328937,11020319,17987616,33848874,5854646,1597886,4987758360,6120820,4378740,7057190,765644,266311,15554288,6120820,1686857,19783143]⟩,⟨[fg73r791,fg73r313,fg73r145,fg73r315,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r391,fg73r394,fg73r402,fg73r395,fg73r628,fg73r575,fg73r705],[6,19973622,520623516,116040444,72659612,9587316,59842979178,29926550160,36724920,196668208,16658840,82780754,241431796,-119505674,66724355,4593864,1597866]⟩,⟨[fg73r791,fg73r313,fg73r685,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r394,fg73r395,fg73r630,fg73r696],[10,33289370,7656440,52712532,100743588,2722264,241431796,40622088,15978860,99738298630,49877583600,61208200,166825816,57490658,-118698858,30729993,2663110]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r394,fg73r395,fg73r632,fg73r575,fg73r798],[10,33289370,52712532,100743588,2722264,241431796,40622088,15978860,99738298630,49877583600,61208200,166825816,57490658,-118698858,30729993,7656440,2663110]⟩,⟨[fg73r791,fg73r313,fg73r685,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r542,fg73r334,fg73r325,fg73r390,fg73r394,fg73r395,fg73r538,fg73r700,fg73r346],[10,33289370,7656440,12090444,100743588,2722264,20586112,200809708,15978860,99738298630,49877583600,166825816,98112746,-118698858,30729993,2663110,61208200]⟩,⟨[fg73r791,fg73r313,fg73r685,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r395,fg73r538,fg73r700,fg73r412],[10,33289370,7656440,110203190,100743588,2722264,298922454,98112746,15978860,99738298630,49877583600,118698858,166825816,-118698858,30729993,2663110,57490658]⟩]
private theorem fg73k28:WidePrice73.allOkay73 16 fg73c28=true:=by decide +kernel
@[reducible] private noncomputable def fg73c29:List FQ.C:=[⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r358,fg73r316,fg73r542,fg73r318,fg73r392,fg73r405,fg73r395,fg73r400,fg73r633,fg73r575,fg73r705,fg73r28,fg73r323],[6,19973622,17065541,31012329,1686857,238221120,9587316,3373714,36724920,49056373,105383628,56884904,-10995828,4593864,1597866,230463518,29926550160]⟩,⟨[fg73r791,fg73r313,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r395,fg73r400,fg73r633,fg73r575,fg73r705,fg73r28,fg73r411,fg73r462,fg73r417,fg73r637],[2,6657874,79407040,3195772,9973829863,1686857,12241640,54808446,123731272,-25347940,1531288,532622,48248836,37353178,29696908,86730656,70423800]⟩,⟨[fg73r791,fg73r313,fg73r26,fg73r358,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r390,fg73r395,fg73r633,fg73r575,fg73r705,fg73r28,fg73r462,fg73r419],[16,53262992,298825424,57576132,635256320,25566176,79790638904,13494856,97933120,21778360,-67346700,35729581,12250304,4260976,535403400,88162552,260207156]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r358,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r390,fg73r395,fg73r633,fg73r575,fg73r705,fg73r28,fg73r419],[8,26631496,88162552,237575264,6747428,317628160,12783088,39895319452,6747428,48966560,54970456,-55713988,34395269,6125152,2130488,311782976,196225492]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r315,fg73r316,fg73r542,fg73r324,fg73r325,fg73r405,fg73r395,fg73r400,fg73r633,fg73r575,fg73r705,fg73r28,fg73r353,fg73r242],[6,19973622,3137044,10773162,238221120,9587316,29921489589,5060571,62984870,188954610,168312880,-10995828,4593864,1597866,223064070,36724920,83570982]⟩,⟨[fg73r791,fg73r313,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r391,fg73r395,fg73r422,fg73r400,fg73r633,fg73r575,fg73r705,fg73r28,fg73r417,fg73r420],[12,39947244,476442240,19174632,59842979178,10121142,73449840,17168884,-73449840,74706356,236612024,-44320327,9187728,3195732,450505580,89314684,94948640]⟩,⟨[fg73r791,fg73r313,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r390,fg73r395,fg73r633,fg73r575,fg73r705,fg73r28,fg73r416,fg73r466,fg73r419],[2,6657874,46949200,79407040,3195772,9973829863,1686857,12241640,17116328,-15615354,9863960,1531288,532622,71723436,3373714,6222308,54116944]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r316,fg73r542,fg73r324,fg73r392,fg73r395,fg73r407,fg73r400,fg73r633,fg73r575,fg73r705,fg73r154,fg73r330,fg73r137],[3,9986811,33060957,40034351,119110560,4793658,14963275080,18362460,3635441,49056373,28442452,-5497914,2296932,798933,-79306876,21997901,5060571]⟩,⟨[fg73r791,fg73r313,fg73r685,fg73r351,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r392,fg73r395,fg73r407,fg73r422,fg73r400,fg73r552,fg73r705],[6,19973622,4593864,22126112,36072900,238221120,9587316,59948340238,29926550160,105361060,36724920,-36724920,32119043,21997901,56884904,10995828,1597866]⟩,⟨[fg73r791,fg73r313,fg73r685,fg73r351,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r392,fg73r395,fg73r407,fg73r422,fg73r400,fg73r705,fg73r554],[6,19973622,4593864,22126112,36072900,238221120,9587316,59948340238,29926550160,105361060,36724920,-36724920,32119043,21997901,56884904,1597866,10995828]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r405,fg73r395,fg73r407,fg73r422,fg73r403,fg73r404,fg73r799],[1,765644,8574720,9677426,36038244,3665276,1597886,9973829863,4987758360,6120820,993981,-3138877,6077942,725809,-3622189,-3328937,266311]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r405,fg73r395,fg73r407,fg73r422,fg73r424,fg73r425,fg73r799],[3,2296932,25724160,29032278,108114732,10995828,4793658,29921489589,14963275080,18362460,2981943,-9416631,18233826,2177427,-7537630,3328937,798933]⟩,⟨[fg73r791,fg73r685,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r405,fg73r395,fg73r407,fg73r422,fg73r536,fg73r426,fg73r799],[1,765644,8574720,9677426,36038244,3665276,1597886,9973829863,4987758360,6120820,993981,-3138877,6077942,725809,293252,3328937,266311]⟩]
private theorem fg73k29:WidePrice73.allOkay73 16 fg73c29=true:=by decide +kernel
@[reducible] private noncomputable def fg73c30:List FQ.C:=[⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r390,fg73r391,fg73r506,fg73r575,fg73r800,fg73r801,fg73r802],[4,8612196,10345444,49199864,48305004,16506024,80,40043353692,20009431352,17416316,4715676,15321560,17411516,10629308,1289488,4354079,478444,4354079]⟩,⟨[fg73r684,fg73r313,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r390,fg73r391,fg73r506,fg73r575,fg73r800,fg73r801,fg73r803],[6,12918294,63193488,81165664,16050878,120,60032096056,30014147028,45438940,7073514,57814972,41635440,-1472354,1934232,21770395,717666,21770395]⟩,⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r390,fg73r391,fg73r506,fg73r804,fg73r692,fg73r700,fg73r802],[4,8612196,10345444,49199864,48305004,16506024,80,40043353692,20009431352,17416316,4715676,15321560,17411516,10629308,4354079,1289488,478444,4354079]⟩,⟨[fg73r684,fg73r313,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r390,fg73r391,fg73r506,fg73r804,fg73r692,fg73r700,fg73r803],[6,12918294,63193488,81165664,16050878,120,60032096056,30014147028,45438940,7073514,57814972,41635440,-1472354,21770395,1934232,717666,21770395]⟩,⟨[fg73r684,fg73r313,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r390,fg73r391,fg73r506,fg73r805,fg73r692,fg73r693,fg73r802],[4,8612196,10345444,49199864,48305004,16506024,80,40043353692,20009431352,17416316,4715676,15321560,17411516,10629308,4354079,1289488,478444,4354079]⟩,⟨[fg73r684,fg73r313,fg73r351,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r390,fg73r391,fg73r506,fg73r805,fg73r692,fg73r693,fg73r803,fg73r620],[6,12918294,154071368,81165664,16050878,120,59986657116,30014147028,7073514,275079828,87074380,-1472354,76086609,1934232,717666,76086609,108632428]⟩,⟨[fg73r684,fg73r26,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r319,fg73r393,fg73r391,fg73r522,fg73r511,fg73r806,fg73r533,fg73r807,fg73r802],[6,85380207,19552392,80429487,16787055,120,59994270684,30014147028,2537856,7073514,12918294,41635440,6627239,6723710,1934232,27832182,717666,5522562]⟩,⟨[fg73r684,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r386,fg73r319,fg73r393,fg73r391,fg73r506,fg73r806,fg73r533,fg73r807,fg73r803,fg73r808],[6,63193488,81165664,16050878,120,60032096056,30014147028,45438940,7073514,12918294,41635440,-1472354,1934232,5741934,717666,21770395,16247833]⟩,⟨[fg73r684,fg73r314,fg73r26,fg73r342,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r506,fg73r511,fg73r533,fg73r807,fg73r809,fg73r810,fg73r404],[3,20817720,32548699,360,40583552,8024719,60,29993328558,15007073514,3536757,-736177,21770035,2870967,358833,967116,1794165,-6459147]⟩,⟨[fg73r684,fg73r314,fg73r26,fg73r342,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r506,fg73r511,fg73r807,fg73r809,fg73r810,fg73r424,fg73r425],[3,20817720,32548699,360,40583552,8024719,60,29993328558,15007073514,3536757,-736177,21770035,358833,967116,1794165,-717918,2153049]⟩,⟨[fg73r684,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r393,fg73r391,fg73r506,fg73r511,fg73r807,fg73r803,fg73r809,fg73r426],[3,13644660,36134149,40582832,8025439,60,29993328558,15007073514,3536757,3588180,7173060,-736177,18182065,358833,1794165,967116,2870967]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r661,fg73r718,fg73r812],[20,11893240,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,26264732,74312912,67349376,8422441,5943580,67373396]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r719,fg73r720,fg73r812],[20,11893240,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,11898711,74312912,67349376,14366021,5943580,67373396]⟩,⟨[fg73r713,fg73r358,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r739,fg73r721,fg73r360,fg73r720,fg73r812],[4,2378648,990936,40580768,44615496,17792764,2726984,40030939264,20000000000,13351612,2006,14616448,13757032,205112,2852693,495468,1188716,13351612]⟩,⟨[fg73r713,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r360,fg73r813,fg73r814,fg73r815,fg73r816],[6,3567972,40228398,73599050,20013340,4090476,60033364952,30000000000,47038310,23781183,49243232,20327880,3764546,743202,1486404,15356945,1783074,16843349]⟩,⟨[fg73r713,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r817,fg73r818,fg73r542,fg73r819,fg73r816],[6,3567972,40228398,73599050,20013340,4090476,60033364952,30000000000,47038310,18826012,49243232,20327880,3764546,16843349,743202,1486404,1783074,16843349]⟩,⟨[fg73r713,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r820,fg73r813,fg73r821,fg73r728,fg73r816],[6,3567972,40228398,73599050,20013340,4090476,60033364952,30000000000,47038310,12384437,49243232,20327880,3764546,743202,1486404,14613743,1783074,16843349]⟩,⟨[fg73r713,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r506,fg73r511,fg73r820,fg73r813,fg73r822,fg73r823,fg73r816],[3,31161794,36799525,10006670,2045238,29994587286,15000000000,1423965,1783986,3195759,10163940,1882273,11047595,371601,743202,4310412,891537,2897877]⟩,⟨[fg73r713,fg73r358,fg73r715,fg73r145,fg73r90,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r402,fg73r825,fg73r721,fg73r360,fg73r720],[4,2378648,990936,127384172,11334248,18503788,2726984,39990884428,20000000000,2006,43151944,41171280,27619360,70723404,-27619360,17017885,495468,1188716]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r825,fg73r826,fg73r827],[20,11893240,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,997409,74312912,67349376,-67373396,14366021,5943580]⟩,⟨[fg73r713,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r831,fg73r832,fg73r360,fg73r833,fg73r834],[20,11893240,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,6988,74312912,67349376,-67373396,14366021,2477340,4954680,5943580]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r825,fg73r835,fg73r542,fg73r730],[20,11893240,2477340,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,5467,74312912,67349376,-67373396,14366021,4954680,5943580]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r836,fg73r28],[12,7135944,1486404,2972808,9744652,128969968,187224780,8180952,59986326642,13673358,6017,30911108,58257824,98082544,18131067,3566148,30911108,61807804]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r362,fg73r716,fg73r391,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r154,fg73r837,fg73r137],[12,7135944,1486404,2972808,138714620,187224780,8180952,60000000000,6017,40655760,30911108,89168932,98082544,18131067,3566148,-102492388,30911108,27346716]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r26,fg73r838,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r415,fg73r28],[36,21407832,4459212,8918424,330903634,41020074,561674340,24542856,179958979926,41020074,18051,133753398,360240120,294247632,54393201,10698444,85240226,969757526]⟩,⟨[fg73r713,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r840,fg73r28],[12,7135944,1486404,2972808,126260300,12454320,187224780,8180952,59986326642,13673358,6017,58257824,147426756,98082544,18131067,3566148,27346716,294839100]⟩,⟨[fg73r713,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r391,fg73r825,fg73r733,fg73r585,fg73r734,fg73r841],[20,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,18844255,67349376,-67373396,-86206152,-11893240,5943580,14366021]⟩,⟨[fg73r713,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r391,fg73r825,fg73r733,fg73r585,fg73r734,fg73r842,fg73r360],[20,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,6955574,67349376,-67373396,-86206152,-11893240,5943580,14366021,2477340]⟩,⟨[fg73r713,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r722,fg73r716,fg73r391,fg73r825,fg73r736,fg73r734,fg73r843],[20,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,11893240,6961041,67349376,-67373396,-86206152,5943580,14366021]⟩,⟨[fg73r713,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r844,fg73r829,fg73r391,fg73r831,fg73r407,fg73r845,fg73r834,fg73r360,fg73r833],[6,11615884,51697737,75481323,18131067,4090476,60012484248,30000000000,8719202,3567972,8112,8711996,-8719202,14366021,-2876212,1783074,743202,1486404]⟩,⟨[fg73r713,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r722,fg73r716,fg73r391,fg73r825,fg73r407,fg73r846,fg73r734],[6,743202,1486404,11615884,51697737,75481323,18131067,4090476,60012484248,30000000000,8719202,691760,3530930,8711996,-8719202,14366021,2876212,1783074]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r661,fg73r718,fg73r812],[10,5947070,1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,13132414,37156274,33674502,4211337,2971700,33686492]⟩]
private theorem fg73k30:WidePrice73.allOkay73 17 fg73c30=true:=by decide +kernel
@[reducible] private noncomputable def fg73c31:List FQ.C:=[⟨[fg73r738,fg73r358,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r391,fg73r739,fg73r721,fg73r360,fg73r720,fg73r812],[12,7136484,2973024,18144772,187515534,141154558,46070222,8914812,120027043974,60000000000,18130026,5952,92428186,37156274,4904017,1486344,3566040,18130026]⟩,⟨[fg73r738,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r360,fg73r813,fg73r814,fg73r815,fg73r816],[3,1784121,28304433,36799475,10006720,2228703,30008492198,15000000000,15328724,11890560,24621479,18354171,1882346,371586,743256,7678367,891510,8421623]⟩,⟨[fg73r738,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r817,fg73r818,fg73r542,fg73r819,fg73r816],[3,1784121,28304433,36799475,10006720,2228703,30008492198,15000000000,15328724,9412915,24621479,18354171,1882346,8421623,371586,743256,891510,8421623]⟩,⟨[fg73r738,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r820,fg73r813,fg73r821,fg73r728,fg73r816],[3,1784121,28304433,36799475,10006720,2228703,30008492198,15000000000,15328724,6192098,24621479,18354171,1882346,371586,743256,7306781,891510,8421623]⟩,⟨[fg73r738,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r722,fg73r716,fg73r391,fg73r506,fg73r511,fg73r820,fg73r813,fg73r822,fg73r823,fg73r816],[3,6766320,32585635,36799475,10006720,2228703,29993163474,15000000000,1784121,3195873,11587851,1882346,11047522,371586,743256,4310556,891510,2897862]⟩,⟨[fg73r738,fg73r358,fg73r715,fg73r145,fg73r90,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r402,fg73r825,fg73r721,fg73r360,fg73r720],[6,3568242,1486512,232027260,25191450,30485912,4457406,59986326948,30000000000,2976,70187902,80867306,44158964,119735344,-44158964,28256891,743172,1783020]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r825,fg73r826,fg73r827],[10,5947070,1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,498403,37156274,33674502,-33686492,7183037,2971700]⟩,⟨[fg73r738,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r831,fg73r832,fg73r360,fg73r833,fg73r834],[10,5947070,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,3206,37156274,33674502,-33686492,7183037,1238620,2477520,2971700]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r825,fg73r835,fg73r542,fg73r730],[10,5947070,1238620,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,2469,37156274,33674502,-33686492,7183037,2477520,2971700]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r386,fg73r716,fg73r391,fg73r839,fg73r825,fg73r407,fg73r551,fg73r725,fg73r731,fg73r720,fg73r361],[6,3568242,743172,1486512,85737674,93612390,4457406,13673052,2975,52164098,2010660,6031980,20395600,6722548,49041538,9065547,1783020,30000000000]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r362,fg73r716,fg73r391,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r154,fg73r837,fg73r137],[6,3568242,743172,1486512,85737674,93612390,4457406,30000000000,2975,36708342,15455756,44584564,49041538,9065547,1783020,-67627048,15455756,13673052]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r26,fg73r838,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r415,fg73r28],[18,10704726,2229516,4459536,198212398,20509578,280837170,13372218,89979490422,20509578,8925,66876846,180120960,147124614,27196641,5349060,59000624,501259274]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r840,fg73r28],[6,3568242,743172,1486512,79510202,6227472,93612390,4457406,29993163474,6836526,2975,29128808,73713372,49041538,9065547,1783020,13673052,147419550]⟩,⟨[fg73r738,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r391,fg73r825,fg73r733,fg73r585,fg73r734,fg73r841],[10,1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,9422295,33674502,-33686492,-43103344,-5947070,2971700,7183037]⟩,⟨[fg73r738,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r391,fg73r825,fg73r733,fg73r585,fg73r734,fg73r842,fg73r360],[10,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,3477878,33674502,-33686492,-43103344,-5947070,2971700,7183037,1238620]⟩,⟨[fg73r738,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r722,fg73r716,fg73r391,fg73r825,fg73r736,fg73r734,fg73r843],[10,1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,5947070,3480347,33674502,-33686492,-43103344,2971700,7183037]⟩,⟨[fg73r738,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r844,fg73r829,fg73r391,fg73r831,fg73r407,fg73r845,fg73r834,fg73r360,fg73r833],[3,13998250,25848738,37740648,9065547,2228703,30006242028,15000000000,4359518,1784121,4035,4355921,-4359518,7183037,-1438144,891510,371586,743256]⟩,⟨[fg73r738,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r722,fg73r716,fg73r391,fg73r825,fg73r407,fg73r846,fg73r734],[3,371586,743256,13998250,25848738,37740648,9065547,2228703,30006242028,15000000000,4359518,345977,1765481,4355921,-4359518,7183037,1438144,891510]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r661,fg73r718,fg73r812],[20,65246300,13592780,27185540,21028,1135497544,766187476,489342784,74845600,200859071176,100000000000,369728392,144094344,407794164,369704372,46215917,32622660,369728392]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r719,fg73r720,fg73r812],[20,65246300,13592780,27185540,21028,1135497544,766187476,489342784,74845600,200859071176,100000000000,369728392,65255767,407794164,369704372,78838577,32622660,369728392]⟩,⟨[fg73r740,fg73r358,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r739,fg73r721,fg73r360,fg73r720,fg73r812],[2,6524630,2718554,113559217,76619799,48933227,7484560,20085897655,10000000000,36969685,997,40773108,36977797,5257,7883332,1359278,3262266,36969685]⟩,⟨[fg73r740,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r360,fg73r813,fg73r814,fg73r815,fg73r816],[3,9786945,114868527,133414541,54914998,11226840,30091884683,15000000000,129401783,65247327,135114803,55458810,10330307,2038917,4077831,42138218,4893399,46216049]⟩,⟨[fg73r740,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r817,fg73r818,fg73r542,fg73r819,fg73r816],[3,9786945,114868527,133414541,54914998,11226840,30091884683,15000000000,129401783,51653938,135114803,55458810,10330307,46216049,2038917,4077831,4893399,46216049]⟩,⟨[fg73r740,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r820,fg73r813,fg73r821,fg73r728,fg73r816],[3,9786945,114868527,133414541,54914998,11226840,30091884683,15000000000,129401783,33982715,135114803,55458810,10330307,2038917,4077831,40099301,4893399,46216049]⟩,⟨[fg73r740,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r506,fg73r511,fg73r820,fg73r813,fg73r822,fg73r823,fg73r816],[3,175493533,133414541,54914998,11226840,29970634671,15000000000,8151771,9786945,17535150,55458810,10330307,60625006,2038917,4077831,23651736,4893399,15903546]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r825,fg73r826,fg73r827],[20,65246300,13592780,27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,5446593,407794164,739432764,369728392,-369728392,78838577,32622660]⟩,⟨[fg73r740,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r825,fg73r847,fg73r360,fg73r848,fg73r734],[20,65246300,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,8996,407794164,739432764,369728392,-369728392,78838577,13592780,27185540,32622660]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r825,fg73r835,fg73r542,fg73r730],[20,65246300,13592780,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,8499,407794164,739432764,369728392,-369728392,78838577,27185540,32622660]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r836,fg73r28],[12,39147780,8155668,16311324,52198048,726981652,753318156,44907360,59924965800,75034200,5975,169637192,319705592,538271956,99499689,19573596,169637192,339259972]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r362,fg73r716,fg73r391,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r154,fg73r837,fg73r137],[12,39147780,8155668,16311324,779179700,753318156,44907360,60000000000,5975,221835240,169637192,489342784,538271956,99499689,19573596,-561124036,169637192,150068400]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r26,fg73r838,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r415,fg73r28],[36,117443340,24467004,48933972,1871032468,225102600,2259954468,134722080,179774897400,225102600,17925,734014176,1976939928,1614815868,298499067,58720788,466506632,5320753652]⟩,⟨[fg73r740,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r840,fg73r28],[12,39147780,8155668,16311324,691609232,87570468,753318156,44907360,59924965800,75034200,5975,319705592,809048376,538271956,99499689,19573596,150068400,1618082340]⟩]
private theorem fg73k31:WidePrice73.allOkay73 17 fg73c31=true:=by decide +kernel
@[reducible] private noncomputable def fg73c32:List FQ.C:=[⟨[fg73r740,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r391,fg73r824,fg73r825,fg73r733,fg73r585,fg73r734,fg73r841],[20,13592780,27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,103324555,739432764,369728392,-369728392,-473040464,-65246300,32622660,78838577]⟩,⟨[fg73r740,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r391,fg73r824,fg73r825,fg73r733,fg73r585,fg73r734,fg73r842,fg73r360],[20,27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,38078758,739432764,369728392,-369728392,-473040464,-65246300,32622660,78838577,13592780]⟩,⟨[fg73r740,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r722,fg73r716,fg73r391,fg73r824,fg73r825,fg73r736,fg73r734,fg73r843],[20,13592780,27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,65246300,38087257,739432764,369728392,-369728392,-473040464,32622660,78838577]⟩,⟨[fg73r740,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r722,fg73r716,fg73r839,fg73r824,fg73r407,fg73r736,fg73r734,fg73r849,fg73r360,fg73r848],[48,887360176,2059733442,2504339430,508904370,179629440,479399726400,240000000000,156591120,64800,4804,14412,1109163558,639379952,78294384,-143539365,32622672,65245296]⟩,⟨[fg73r740,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r722,fg73r716,fg73r391,fg73r839,fg73r824,fg73r825,fg73r407,fg73r846,fg73r734],[18,12233502,24466986,1244351414,656396614,123417514,67361040,179774897400,90000000000,11410422,57946308,539372998,31538585,175081553,-80465798,173438561,47311248,29360394]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r661,fg73r718,fg73r812],[4,600000200,2718580,5437100,8092,227099548,153237504,97868548,1551732,40171814240,20000000000,73945692,28818844,81558792,73940896,9243181,6524528,73945692]⟩,⟨[fg73r741,fg73r358,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r717,fg73r391,fg73r739,fg73r721,fg73r360,fg73r720,fg73r812],[2,300000100,2718550,113567981,76620775,48932251,775866,20085888913,10000000000,36966777,1003,40767258,36984609,10115,7882843,1359290,3262264,36966777]⟩,⟨[fg73r741,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r360,fg73r813,fg73r814,fg73r815,fg73r816],[2,300000100,76580974,88943034,36609992,775866,20061254510,10000000000,86265928,43498213,90076524,36974494,6886854,1359290,2718550,28092155,3262264,30810705]⟩,⟨[fg73r741,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r817,fg73r818,fg73r542,fg73r819,fg73r816],[2,300000100,76580974,88943034,36609992,775866,20061254510,10000000000,86265928,34435958,90076524,36974494,6886854,30810705,1359290,2718550,3262264,30810705]⟩,⟨[fg73r741,fg73r358,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r716,fg73r717,fg73r391,fg73r506,fg73r820,fg73r813,fg73r821,fg73r728,fg73r816],[2,300000100,76580974,88943034,36609992,775866,20061254510,10000000000,86265928,22655123,90076524,36974494,6886854,1359290,2718550,26732865,3262264,30810705]⟩,⟨[fg73r741,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r386,fg73r722,fg73r716,fg73r391,fg73r506,fg73r511,fg73r820,fg73r813,fg73r822,fg73r823,fg73r816],[1,58498824,44471517,18304996,387933,9990210581,5000000000,2716290,150000050,152582767,18487247,3443427,20208337,679645,1359275,154621638,1631132,5301184]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r825,fg73r826,fg73r827],[4,600000200,2718580,5437100,8092,301045240,79291812,23922856,1551732,39949977164,20000000000,1089301,81558792,147886588,73945692,-73945692,15767709,6524528]⟩,⟨[fg73r741,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r825,fg73r847,fg73r360,fg73r848,fg73r734],[4,600000200,8092,301045240,79291812,23922856,1551732,39949977164,20000000000,1800,81558792,147886588,73945692,-73945692,15767709,2718580,5437100,6524528]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r716,fg73r717,fg73r391,fg73r824,fg73r825,fg73r835,fg73r542,fg73r730],[4,600000200,2718580,8092,301045240,79291812,23922856,1551732,39949977164,20000000000,1667,81558792,147886588,73945692,-73945692,15767709,5437100,6524528]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r836,fg73r28],[12,1800000600,8155740,16311300,52209848,726981620,753318156,4655196,59924965746,75034254,6013,169637116,319705624,538272008,99499695,19573584,169637116,339259844]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r362,fg73r716,fg73r391,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r154,fg73r837,fg73r137],[12,1800000600,8155740,16311300,779191468,753318156,4655196,60000000000,6013,221846964,169637116,489342740,538272008,99499695,19573584,-561135584,169637116,150068508]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r26,fg73r838,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r415,fg73r28],[36,5400001800,24467220,48933900,1871056070,225102762,2259954468,13965588,179774897238,225102762,18039,734014110,1976939568,1614816024,298499085,58720752,466518334,5320765354]⟩,⟨[fg73r741,fg73r358,fg73r714,fg73r715,fg73r314,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r716,fg73r839,fg73r825,fg73r725,fg73r731,fg73r720,fg73r840,fg73r28],[12,1800000600,8155740,16311300,691621096,87570372,753318156,4655196,59924965746,75034254,6013,319705624,809048364,538272008,99499695,19573584,150068508,1618082340]⟩,⟨[fg73r741,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r716,fg73r391,fg73r839,fg73r825,fg73r407,fg73r733,fg73r585,fg73r734],[6,4077870,8155650,356429169,277159383,99499695,2327598,60100050339,30000000000,58361531,1752430878,121437311,10513829,-26820044,57810887,-896196816,-900000300,9786792]⟩,⟨[fg73r741,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r811,fg73r722,fg73r716,fg73r391,fg73r839,fg73r825,fg73r407,fg73r736,fg73r734],[6,4077870,8155650,356429169,277159383,99499695,2327598,60100050339,30000000000,58361531,900000300,1748627394,121437311,10513829,-26820044,57810887,-896196816,9786792]⟩,⟨[fg73r741,fg73r714,fg73r715,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r722,fg73r716,fg73r391,fg73r839,fg73r824,fg73r825,fg73r407,fg73r846,fg73r734],[6,4077870,8155650,414790700,218797852,41138164,2327598,59924965746,30000000000,3803484,3541021026,179798842,10513829,58361531,-26820044,57810887,896196816,9786792]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r522,fg73r575,fg73r850,fg73r851,fg73r802],[5,5274225,48550051,7528506,21785864,143697100,18329975,100,50007147790,25023578370,11789185,21168338,51094234,8811173,2932915,5446466,1185775,5446466]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r522,fg73r575,fg73r850,fg73r851,fg73r803],[3,3164535,16218443,4197242,86218260,10997985,60,30004288674,15014147022,7073511,30129694,43568128,929531,1759749,10892932,711465,10892932]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r522,fg73r852,fg73r853,fg73r854,fg73r802],[5,5274225,48550051,7528506,21785864,143697100,18329975,100,50007147790,25023578370,11789185,21168338,51094234,8811173,5446466,2932915,1185775,5446466]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r522,fg73r852,fg73r853,fg73r854,fg73r803],[3,3164535,16218443,4197242,86218260,10997985,60,30004288674,15014147022,7073511,30129694,43568128,929531,10892932,1759749,711465,10892932]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r522,fg73r855,fg73r853,fg73r756,fg73r802],[5,5274225,48550051,7528506,21785864,143697100,18329975,100,50007147790,25023578370,11789185,21168338,51094234,8811173,5446466,2932915,1185775,5446466]⟩,⟨[fg73r742,fg73r313,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r745,fg73r391,fg73r522,fg73r855,fg73r853,fg73r756,fg73r803],[3,3164535,16218443,4197242,86218260,10997985,60,30004288674,15014147022,7073511,30129694,43568128,929531,10892932,1759749,711465,10892932]⟩,⟨[fg73r742,fg73r314,fg73r26,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r319,fg73r744,fg73r391,fg73r506,fg73r575,fg73r856,fg73r508,fg73r857,fg73r802],[5,56078557,1282667,21785864,134885927,27141148,100,50007147790,25023578370,11789185,5274225,43565728,17622346,1043774,1889141,26442563,1185775,5446466]⟩,⟨[fg73r742,fg73r314,fg73r26,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r319,fg73r744,fg73r391,fg73r506,fg73r856,fg73r508,fg73r857,fg73r803],[3,16218443,5126773,85288729,11927516,60,6998788,30004288674,15014147022,14072299,3164535,43568128,1859062,1759749,5299077,711465,3894144]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r661,fg73r859,fg73r687],[4,2298228,1840632,43708520,800,156446532,37118792,80,21087948,39957174232,19957824104,41527424,6597176,49948956,1797045,2695664,37120192]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r392,fg73r393,fg73r390,fg73r661,fg73r859,fg73r747],[20,11491140,9203160,218542600,237884264,241991756,702936572,264890048,400,199975579612,99789120520,132448524,105439740,32985880,354319388,48633269,13478320,237888264]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r793,fg73r860,fg73r687],[4,2298228,1840632,43708520,800,156446532,37118792,80,21087948,39957174232,19957824104,41527424,6597176,49948956,4492709,2695664,37120192]⟩]
private theorem fg73k32:WidePrice73.allOkay73 17 fg73c32=true:=by decide +kernel
@[reducible] private noncomputable def fg73c33:List FQ.C:=[⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r393,fg73r390,fg73r793,fg73r860,fg73r747],[20,11491140,9203160,218542600,237884264,109543232,132448524,702936572,264890048,400,199578234040,99789120520,105439740,32985880,354319388,62111589,13478320,237888264]⟩,⟨[fg73r858,fg73r700,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r628,fg73r575,fg73r860,fg73r687],[4,1840632,43708520,800,156446532,37118792,80,21087948,39957174232,19957824104,41527424,6597176,49948956,4492709,2298228,2695664,37120192]⟩,⟨[fg73r858,fg73r700,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r318,fg73r392,fg73r393,fg73r390,fg73r530,fg73r628,fg73r575,fg73r860,fg73r747],[28,12884424,63967884,429834672,1032509552,322447716,560,279530226296,139704768728,40232880,147615636,46180232,205657036,241991756,62757049,16087596,18869648,187848516]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r390,fg73r723,fg73r860,fg73r687],[2,1149114,920316,8376133,400,82715975,588560,40,10543974,19996557952,9978912052,38734548,3298588,15989060,13478127,1347832,14067387]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r392,fg73r393,fg73r390,fg73r530,fg73r560,fg73r794,fg73r860,fg73r747],[4,2298228,1840632,43707120,153532872,193565324,80,40105650200,19957824104,190003392,21087948,6597176,17884468,1400,132444324,14066687,2695664,21087948]⟩,⟨[fg73r858,fg73r313,fg73r26,fg73r263,fg73r316,fg73r542,fg73r343,fg73r359,fg73r334,fg73r325,fg73r506,fg73r400,fg73r694,fg73r798,fg73r861,fg73r28,fg73r214],[1,1649294,27839244,16912314,48391331,20,5271987,10927130,9978911702,4989456026,-14066687,7722151,574557,460158,673916,47500848,27839094]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r145,fg73r316,fg73r317,fg73r542,fg73r343,fg73r359,fg73r334,fg73r325,fg73r506,fg73r400,fg73r694,fg73r798,fg73r861,fg73r349],[1,1649294,10926930,8177640,34471709,13919622,20,5271987,200,9978911702,4989456026,13772557,7722151,574557,460158,673916,13919772]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r324,fg73r392,fg73r522,fg73r400,fg73r694,fg73r798,fg73r861,fg73r154,fg73r330,fg73r137,fg73r331],[2,3298588,21854260,35154935,82715975,14066687,40,9978912052,10543974,4492709,15444302,1149114,920316,1347832,20764112,10543974,700,39648044]⟩,⟨[fg73r858,fg73r313,fg73r700,fg73r145,fg73r315,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r391,fg73r394,fg73r402,fg73r395,fg73r628,fg73r575,fg73r860],[12,19791528,5521896,1292166696,251218716,193562524,240,119746940424,59873472312,63263844,420995324,62441164,193566724,570488048,-256830568,151364563,6894684,8086992]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r394,fg73r395,fg73r630,fg73r862],[20,32985880,11491140,9203160,86094076,237884264,109543232,570488048,132441524,400,199578234040,99789120520,105439740,321333508,132448524,-237888264,62111589,13478320]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r394,fg73r395,fg73r632,fg73r575,fg73r863,fg73r864],[20,32985880,86094076,237884264,109543232,570488048,132441524,400,199578234040,99789120520,105439740,321333508,132448524,-237888264,62111589,11491140,9203160,13478320]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r351,fg73r26,fg73r145,fg73r316,fg73r542,fg73r334,fg73r325,fg73r390,fg73r394,fg73r395,fg73r538,fg73r783,fg73r865,fg73r346,fg73r702],[4,6597176,2298228,1531224,42176496,32709360,82208948,80,39915646808,19957824104,80467772,55678188,-55678188,13772407,1840632,2695664,21087948,13500892]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r320,fg73r391,fg73r395,fg73r400,fg73r538,fg73r783,fg73r865,fg73r346,fg73r540],[4,6597176,2298228,31178136,343536264,193565324,80,39915646808,19957824104,111356376,190003392,111356376,253601356,-14066687,1840632,2695664,132444324,264890048]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r395,fg73r538,fg73r783,fg73r865,fg73r412],[20,32985880,11491140,218542600,237884264,109543232,702936572,264890048,400,199578234040,99789120520,237888264,321333508,-237888264,62111589,9203160,13478320,132448524]⟩,⟨[fg73r858,fg73r313,fg73r700,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r392,fg73r391,fg73r395,fg73r407,fg73r422,fg73r400,fg73r633,fg73r575,fg73r865],[12,19791528,5521896,64583008,580695972,240,120050730588,59873472312,303790164,63263844,1317364,-63263844,66225662,66221462,231023972,-42200061,6894684,8086992]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r26,fg73r315,fg73r316,fg73r542,fg73r386,fg73r392,fg73r391,fg73r395,fg73r407,fg73r422,fg73r400,fg73r552,fg73r860,fg73r323],[12,19791528,6894684,5521896,368368972,303785964,580695972,240,4200,63263844,1317364,-63263844,66225662,66221462,231023972,42200061,8086992,59873472312]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r395,fg73r400,fg73r552,fg73r860,fg73r411,fg73r462,fg73r28,fg73r408,fg73r866],[4,6597176,2298228,1840632,193565324,80,19957823404,700,21087948,138430308,307749220,14066687,2695664,82751820,76766436,113236956,27072532,186592188]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r351,fg73r26,fg73r358,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r390,fg73r395,fg73r860,fg73r867,fg73r28,fg73r868],[4,6597176,2298228,1840632,43708520,153532872,700,193565324,80,19957823404,700,21087948,11288692,-21088648,2695664,19044569,190003392,132445024]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r395,fg73r400,fg73r552,fg73r860,fg73r411,fg73r462,fg73r28,fg73r409],[4,6597176,2298228,1840632,124394792,193565324,80,19957823404,700,21087948,45134214,121157032,14066687,2695664,51653122,14569040,175434352,66223562]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r351,fg73r26,fg73r316,fg73r542,fg73r324,fg73r392,fg73r395,fg73r407,fg73r400,fg73r552,fg73r860,fg73r154,fg73r330,fg73r137],[12,19791528,6894684,5521896,131125560,195708568,580695972,240,59873472312,63263844,69179080,264890048,231023972,42200061,8086992,-489550016,132442924,4200]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r316,fg73r542,fg73r324,fg73r325,fg73r320,fg73r395,fg73r400,fg73r552,fg73r860,fg73r466,fg73r28,fg73r702,fg73r420,fg73r869],[4,6597176,2298228,1840632,193565324,80,19957823404,700,111356376,111356376,253601356,14066687,2695664,76766436,113236956,186590788,451480836,132444324]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r316,fg73r542,fg73r324,fg73r325,fg73r320,fg73r395,fg73r400,fg73r552,fg73r860,fg73r466,fg73r28,fg73r55,fg73r353,fg73r364],[4,6597176,2298228,1840632,193565324,80,19957823404,700,111356376,111356376,253601356,14066687,2695664,76766436,113236956,264890048,132444324,186590788]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r390,fg73r395,fg73r860,fg73r867,fg73r466,fg73r28,fg73r540,fg73r868],[2,3298588,1149114,920316,62197396,96782662,40,9978911702,350,10543974,5643646,-10543974,1347832,9522197,7284520,87717176,700,66222162]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r392,fg73r391,fg73r395,fg73r407,fg73r422,fg73r400,fg73r860,fg73r554],[12,19791528,6894684,5521896,64583008,580695972,240,120050730588,59873472312,303790164,63263844,1317364,-63263844,66225662,66221462,231023972,8086992,42200061]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r394,fg73r395,fg73r403,fg73r404,fg73r864,fg73r870],[20,11491140,9203160,86094076,237884264,109543232,570488048,132441524,400,199578234040,99789120520,105439740,132448524,-237888264,-354319388,-32985880,13478320,62111589]⟩,⟨[fg73r858,fg73r700,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r394,fg73r395,fg73r403,fg73r404,fg73r864,fg73r871,fg73r575],[20,9203160,86094076,237884264,109543232,570488048,132441524,400,199578234040,99789120520,105439740,132448524,-237888264,-354319388,-32985880,13478320,62111589,11491140]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r314,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r392,fg73r405,fg73r395,fg73r407,fg73r403,fg73r404,fg73r864,fg73r28,fg73r872],[12,6894684,5521896,1317364,63265644,580695972,240,119746940424,59873472312,63263844,132442924,334064928,4200,211232444,-19791528,8086992,569993376,42200061]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r324,fg73r392,fg73r395,fg73r403,fg73r404,fg73r864,fg73r154,fg73r330,fg73r137,fg73r870],[20,11491140,9203160,218542600,237884264,702936572,264890048,400,99789120520,105439740,-237888264,-354319388,-32985880,13478320,-109543232,-132448524,7000,62111589]⟩,⟨[fg73r858,fg73r700,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r324,fg73r392,fg73r395,fg73r403,fg73r404,fg73r864,fg73r154,fg73r330,fg73r137,fg73r871,fg73r575],[20,9203160,218542600,237884264,702936572,264890048,400,99789120520,105439740,-237888264,-354319388,-32985880,13478320,-109543232,-132448524,7000,62111589,11491140]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r316,fg73r542,fg73r324,fg73r392,fg73r395,fg73r407,fg73r403,fg73r404,fg73r864,fg73r154,fg73r330,fg73r137,fg73r872],[12,6894684,5521896,131125560,195708568,580695972,240,59873472312,63263844,69179080,264890048,211232444,-19791528,8086992,-489550016,132442924,4200,42200061]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r145,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r394,fg73r395,fg73r424,fg73r425,fg73r864,fg73r873],[60,34473420,27609480,258282228,713652792,328629696,1711464144,397324572,1200,598734702120,299367361560,316319220,397345572,-713664792,-1029972284,32985880,40434960,186334767]⟩,⟨[fg73r858,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r405,fg73r394,fg73r395,fg73r424,fg73r425,fg73r864,fg73r874,fg73r575,fg73r863,fg73r28],[12,65245890,574746834,1980246,240,119746940424,59873472312,63263844,129141114,1984446,322175052,207257108,6597176,8086992,-40217715,6894684,5521896,554151408]⟩]
private theorem fg73k33:WidePrice73.allOkay73 17 fg73c33=true:=by decide +kernel
@[reducible] private noncomputable def fg73c34:List FQ.C:=[⟨[fg73r858,fg73r351,fg73r26,fg73r316,fg73r542,fg73r324,fg73r392,fg73r395,fg73r407,fg73r424,fg73r425,fg73r864,fg73r874,fg73r575,fg73r863,fg73r154,fg73r330,fg73r137],[12,131125560,195708568,580695972,240,59873472312,63263844,69179080,264890048,217829620,6597176,8086992,-42200061,6894684,5521896,-489550016,132442924,4200]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r26,fg73r316,fg73r542,fg73r334,fg73r325,fg73r386,fg73r392,fg73r391,fg73r395,fg73r407,fg73r422,fg73r424,fg73r425,fg73r864,fg73r875],[12,6894684,5521896,64583008,580695972,240,120050730588,59873472312,303790164,63263844,1317364,-63263844,66225662,66221462,217829620,6597176,8086992,42200061]⟩,⟨[fg73r858,fg73r685,fg73r700,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r393,fg73r405,fg73r394,fg73r395,fg73r407,fg73r426,fg73r864],[2,1149114,920316,14152372,22419136,80524150,11874862,40,19957823404,9978912052,10543974,992830,5510063,2191825,3794390,9683737,2305758,1347832]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r522,fg73r575,fg73r800,fg73r700,fg73r802],[20,66578740,220406380,78567204,5444528,114981316,720764880,73305520,31957720,199476597260,99755167200,122416400,333651632,122919972,15312880,59349429,5326220,59349429]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r390,fg73r522,fg73r575,fg73r800,fg73r700,fg73r803],[2,6657874,22040638,7969794,72076488,7330552,3195772,12241640,19970798508,9975516720,23138782,16051632,4378740,1531288,7541503,532622,7541503]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r522,fg73r804,fg73r692,fg73r696,fg73r802],[20,66578740,220406380,78567204,5444528,114981316,720764880,73305520,31957720,199476597260,99755167200,122416400,333651632,122919972,59349429,15312880,5326220,59349429]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r390,fg73r522,fg73r804,fg73r692,fg73r696,fg73r803],[2,6657874,22040638,7969794,72076488,7330552,3195772,12241640,19970798508,9975516720,23138782,16051632,4378740,7541503,1531288,532622,7541503]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r522,fg73r805,fg73r692,fg73r795,fg73r802],[20,66578740,220406380,78567204,5444528,114981316,720764880,73305520,31957720,199476597260,99755167200,122416400,333651632,122919972,59349429,15312880,5326220,59349429]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r316,fg73r542,fg73r343,fg73r334,fg73r325,fg73r390,fg73r506,fg73r805,fg73r692,fg73r795,fg73r803,fg73r28,fg73r621,fg73r876],[1,3328937,11020319,39703520,1597886,6120820,9973829863,4987758360,27853346,-5535025,8727634,765644,266311,8727634,38972872,1795527,15768411]⟩,⟨[fg73r791,fg73r313,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r324,fg73r392,fg73r390,fg73r506,fg73r805,fg73r692,fg73r795,fg73r803,fg73r154,fg73r330,fg73r137],[2,6657874,22040638,3591054,67697748,11709292,3195772,9975516720,12241640,65018192,8757480,19783143,1531288,532622,19783143,27517522,12241640,3373714]⟩,⟨[fg73r791,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r477,fg73r392,fg73r393,fg73r522,fg73r511,fg73r806,fg73r533,fg73r877,fg73r802],[3,18188688,11376741,108114732,10995828,4793658,2783268,29936361858,14963275080,14872269,15579192,9986811,11761174,12945304,2296932,19973625,798933,3894798]⟩,⟨[fg73r791,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r522,fg73r806,fg73r533,fg73r877,fg73r803,fg73r808,fg73r404],[2,22040638,7969794,72076488,7330552,3195772,12241640,19970798508,9975516720,23138782,4378740,1531288,2929622,532622,7541503,4944971,-6657874]⟩,⟨[fg73r791,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r522,fg73r806,fg73r877,fg73r803,fg73r808,fg73r424,fg73r425],[6,66121914,23909382,216229464,21991656,9587316,36724920,59912395524,29926550160,69416346,13136220,4593864,1597866,22624509,14834913,-2130992,6657874]⟩,⟨[fg73r791,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r506,fg73r806,fg73r877,fg73r803,fg73r808,fg73r426],[2,22040638,3591054,67697748,11709292,3195772,12241640,19975177248,9975516720,27517522,3728252,8757480,1531288,532622,7541503,4944971,2929622]⟩,⟨[fg73r791,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r522,fg73r511,fg73r533,fg73r877,fg73r809,fg73r810,fg73r404],[1,11020319,3556606,36038244,3665276,1597886,6120820,9974301145,4987758360,471282,2189370,7541503,1464811,266311,765644,532622,-3328937]⟩,⟨[fg73r791,fg73r26,fg73r263,fg73r316,fg73r542,fg73r343,fg73r359,fg73r334,fg73r325,fg73r506,fg73r877,fg73r809,fg73r810,fg73r424,fg73r425,fg73r28,fg73r214],[3,52365804,24691428,119110560,4793658,18362460,33060957,29921489589,14963275080,-21991656,798933,2296932,1597866,-1065496,3328937,116918616,52691814]⟩,⟨[fg73r791,fg73r351,fg73r145,fg73r316,fg73r317,fg73r542,fg73r359,fg73r334,fg73r325,fg73r506,fg73r877,fg73r809,fg73r810,fg73r424,fg73r425,fg73r349,fg73r353],[3,27674376,61262832,74565198,44545362,4793658,5386581,29921489589,14963275080,67099068,798933,2296932,1597866,-1065496,3328937,80944272,18362460]⟩,⟨[fg73r791,fg73r351,fg73r316,fg73r317,fg73r542,fg73r443,fg73r343,fg73r334,fg73r325,fg73r392,fg73r506,fg73r877,fg73r809,fg73r810,fg73r424,fg73r425,fg73r28,fg73r354],[6,66121914,203093244,35127876,9587316,10773162,48576267,59842979178,29926550160,10773162,26272440,1597866,4593864,3195732,-2130992,6657874,93325728,22624509]⟩,⟨[fg73r791,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r324,fg73r392,fg73r506,fg73r877,fg73r809,fg73r810,fg73r424,fg73r425,fg73r154,fg73r330,fg73r137,fg73r331],[3,33060957,53962848,101546622,17563938,4793658,14963275080,18362460,13136220,798933,2296932,1597866,-1065496,3328937,46662864,18362460,5060571,59349429]⟩,⟨[fg73r791,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r506,fg73r511,fg73r877,fg73r809,fg73r810,fg73r426],[1,11020319,5745976,33848874,5854646,1597886,6120820,9974301145,4987758360,471282,1864126,4378740,7541503,266311,765644,532622,1464811]⟩,⟨[fg73r791,fg73r313,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r405,fg73r395,fg73r400,fg73r633,fg73r575,fg73r705,fg73r28,fg73r878,fg73r353,fg73r879,fg73r55],[350,1165127950,1890992612,13896232000,559260100,1745420226025,295199975,2617350130,8007020580,8014657140,-951363680,267975400,93208850,13640505200,30994038,2142287000,30994038,4565033570]⟩]
private theorem fg73k34:WidePrice73.allOkay73 17 fg73c34=true:=by decide +kernel
@[reducible] private noncomputable def fg73c35:List FQ.C:=[⟨[fg73r713,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r360,fg73r833,fg73r880,fg73r881,fg73r882],[20,11893240,410224,172325790,251604410,60436890,13634920,200156542328,100000000000,67373396,28740563,74312912,67349376,28732042,2477340,4954680,16843349,5943580,16843349]⟩,⟨[fg73r713,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r883,fg73r884,fg73r885,fg73r886,fg73r882],[20,11893240,410224,172325790,251604410,60436890,13634920,200156542328,100000000000,67373396,51524474,74312912,67349376,28732042,4954680,11888669,2477340,5943580,16843349]⟩,⟨[fg73r713,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r887,fg73r883,fg73r888,fg73r889,fg73r882],[20,11893240,410224,172325790,251604410,60436890,13634920,200156542328,100000000000,67373396,69353705,74312912,67349376,28732042,2477340,4954680,9411329,5943580,16843349]⟩,⟨[fg73r713,fg73r26,fg73r783,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r844,fg73r829,fg73r391,fg73r522,fg73r833,fg73r887,fg73r883,fg73r890,fg73r891,fg73r882],[20,172736014,410224,251604410,60436890,13634920,200155311656,100000000000,66963172,11893240,138721035,67759600,28732042,2475831,2477340,2478849,86206152,5943580,16843349]⟩,⟨[fg73r738,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r360,fg73r833,fg73r880,fg73r881,fg73r882],[10,5947070,27506068,86162460,125802160,30218490,7429010,100078271056,50000000000,33686492,14370331,37156274,33674502,14366074,1238620,2477520,8421623,2971700,8421623]⟩,⟨[fg73r738,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r883,fg73r884,fg73r885,fg73r886,fg73r882],[10,5947070,27506068,86162460,125802160,30218490,7429010,100078271056,50000000000,33686492,25761968,37156274,33674502,14366074,2477520,5944103,1238620,2971700,8421623]⟩,⟨[fg73r738,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r887,fg73r883,fg73r888,fg73r889,fg73r882],[10,5947070,27506068,86162460,125802160,30218490,7429010,100078271056,50000000000,33686492,34676365,37156274,33674502,14366074,1238620,2477520,4705483,2971700,8421623]⟩,⟨[fg73r738,fg73r26,fg73r783,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r844,fg73r829,fg73r391,fg73r522,fg73r833,fg73r887,fg73r883,fg73r890,fg73r891,fg73r882],[10,113668528,27506068,125802160,30218490,7429010,99995752852,50000000000,6180424,5947070,69360475,61180570,14366074,1237917,1238620,1239603,43103344,2971700,8421623]⟩,⟨[fg73r738,fg73r358,fg73r714,fg73r715,fg73r26,fg73r316,fg73r313,fg73r362,fg73r363,fg73r892,fg73r893,fg73r716,fg73r825,fg73r407,fg73r725,fg73r731,fg73r720,fg73r836,fg73r28],[6,3568242,743172,1486512,85737674,93612390,4457406,29993163474,6836526,21252586,21252586,2975,15455756,7876222,49041538,9065547,1783020,36708342,115914662]⟩,⟨[fg73r740,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r360,fg73r833,fg73r880,fg73r881,fg73r882],[10,32623150,10514,488910195,461932315,165832815,37422800,100429535588,50000000000,184864196,78842943,203897082,184852186,78838577,6796390,13592770,46216049,16311330,46216049]⟩,⟨[fg73r740,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r884,fg73r885,fg73r542,fg73r886,fg73r882],[10,32623150,10514,488910195,461932315,165832815,37422800,100429535588,50000000000,184864196,141369094,203897082,184852186,78838577,46216049,6796390,13592770,16311330,46216049]⟩,⟨[fg73r740,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r887,fg73r888,fg73r894,fg73r889,fg73r882],[10,32623150,10514,488910195,461932315,165832815,37422800,100429535588,50000000000,184864196,190302465,203897082,184852186,78838577,6796390,39419659,13592770,16311330,46216049]⟩,⟨[fg73r740,fg73r26,fg73r783,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r844,fg73r829,fg73r391,fg73r506,fg73r833,fg73r887,fg73r883,fg73r890,fg73r891,fg73r882],[10,567759286,10514,383093738,244671392,37422800,100429504046,50000000000,184853682,32623150,380608495,184862700,157677154,6795771,6796390,6796999,236520232,16311330,46216049]⟩,⟨[fg73r740,fg73r358,fg73r715,fg73r145,fg73r317,fg73r313,fg73r334,fg73r363,fg73r892,fg73r893,fg73r716,fg73r717,fg73r391,fg73r824,fg73r402,fg73r825,fg73r721,fg73r360,fg73r720],[4,13049260,5437108,459637232,198191868,14969120,39949977200,20000000000,110878788,110878788,1994,208339236,100402172,26457092,316951008,-137335880,79157917,2718556,6524532]⟩,⟨[fg73r741,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r360,fg73r833,fg73r880,fg73r881,fg73r882],[4,600000200,8092,195564130,184772922,66333130,1551732,40171814240,20000000000,73945692,31537157,81558792,73940896,31535418,2718580,5437100,18486423,6524528,18486423]⟩,⟨[fg73r741,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r884,fg73r885,fg73r542,fg73r886,fg73r882],[4,600000200,8092,195564130,184772922,66333130,1551732,40171814240,20000000000,73945692,56547634,81558792,73940896,31535418,18486423,2718580,5437100,6524528,18486423]⟩,⟨[fg73r741,fg73r358,fg73r314,fg73r26,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r829,fg73r830,fg73r391,fg73r522,fg73r887,fg73r888,fg73r894,fg73r889,fg73r882],[4,600000200,8092,195564130,184772922,66333130,1551732,40171814240,20000000000,73945692,76120951,81558792,73940896,31535418,2718580,15767843,5437100,6524528,18486423]⟩,⟨[fg73r741,fg73r26,fg73r783,fg73r316,fg73r317,fg73r313,fg73r334,fg73r363,fg73r828,fg73r844,fg73r829,fg73r391,fg73r506,fg73r833,fg73r887,fg73r883,fg73r890,fg73r891,fg73r882],[4,227107640,8092,153237504,97868548,1551732,40171789964,20000000000,73937600,600000200,739194261,73948988,63070836,2718313,2718580,2718787,681558992,6524528,18486423]⟩,⟨[fg73r741,fg73r358,fg73r715,fg73r145,fg73r317,fg73r313,fg73r334,fg73r363,fg73r892,fg73r893,fg73r716,fg73r717,fg73r391,fg73r824,fg73r402,fg73r825,fg73r721,fg73r360,fg73r720],[12,1800000600,16311300,1378935144,594583420,4655196,119849931492,60000000000,332642280,332642280,6018,625021520,301214332,79367368,950862860,-412009648,237475699,8155740,19573584]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r522,fg73r575,fg73r863,fg73r895,fg73r896,fg73r897],[10,16492940,109271300,56830543,54771616,66224262,413579875,70333435,200,99789117020,49894560260,52719870,160666754,62111589,5745570,4601580,29736033,6739160,29736033]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r390,fg73r522,fg73r575,fg73r863,fg73r895,fg73r896,fg73r898],[2,3298588,21854260,4493109,82715975,14066687,40,10543974,19974094407,9978912052,16271003,21675890,4492709,1149114,920316,9280048,1347832,9280048]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r522,fg73r899,fg73r692,fg73r783,fg73r900,fg73r897],[10,16492940,109271300,56830543,54771616,66224262,413579875,70333435,200,99789117020,49894560260,52719870,160666754,62111589,29736033,5745570,4601580,6739160,29736033]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r390,fg73r522,fg73r899,fg73r692,fg73r783,fg73r900,fg73r898],[2,3298588,21854260,4493109,82715975,14066687,40,10543974,19974094407,9978912052,16271003,21675890,4492709,9280048,1149114,920316,1347832,9280048]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r392,fg73r390,fg73r522,fg73r901,fg73r692,fg73r902,fg73r861,fg73r897],[10,16492940,109271300,56830543,54771616,66224262,413579875,70333435,200,99789117020,49894560260,52719870,160666754,62111589,29736033,5745570,4601580,6739160,29736033]⟩,⟨[fg73r858,fg73r313,fg73r351,fg73r315,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r390,fg73r522,fg73r901,fg73r692,fg73r902,fg73r861,fg73r898],[2,3298588,21854260,4493109,82715975,14066687,40,10543974,19974094407,9978912052,16271003,21675890,4492709,9280048,1149114,920316,1347832,9280048]⟩,⟨[fg73r858,fg73r351,fg73r26,fg73r145,fg73r358,fg73r316,fg73r317,fg73r542,fg73r334,fg73r325,fg73r477,fg73r392,fg73r393,fg73r522,fg73r903,fg73r904,fg73r533,fg73r905,fg73r897],[6,41920528,24641425,13949168,25549206,248147925,42200061,120,59897112464,29936736156,23642252,31631922,9895764,32538503,3447342,2760948,77925114,4043496,14295282]⟩,⟨[fg73r858,fg73r351,fg73r26,fg73r316,fg73r317,fg73r542,fg73r343,fg73r334,fg73r325,fg73r386,fg73r393,fg73r506,fg73r511,fg73r903,fg73r904,fg73r533,fg73r905,fg73r898],[1,10927130,4514754,39111633,9279698,20,5271987,9980263850,4989456026,1352148,1649294,4492709,4514954,574557,460158,3457331,673916,2382547]⟩,⟨[fg73r858,fg73r313,fg73r685,fg73r700,fg73r26,fg73r316,fg73r542,fg73r324,fg73r325,fg73r392,fg73r395,fg73r422,fg73r400,fg73r860,fg73r867,fg73r906,fg73r28,fg73r907,fg73r868],[8,13194352,4596456,3681264,203629620,387130648,160,39915646808,1400,42175896,-34890676,14567640,50266416,5391328,25343153,1457044,380006784,1457044,272187868]⟩]
private theorem fg73k35:WidePrice73.allOkay73 18 fg73c35=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70F32u1078:Rules53 .f 32 ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩:=by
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz re ez ezr t0 l0 y0 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pole.1 re ut t0 l0 y0 d1x0
    ·rcases step53 r (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re un ezr t0 l0 y0 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 0 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay ez erz t0 l0 y0 d0x1 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut t0 l0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 4 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ez erz t0 l0 y0 d2x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz t0 l0 y0 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hv.1 ez kwz tf d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 6 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz un ut uk ez kz kwz y0 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz uk ez kz y0 d0x0 d1x0 d2x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.so h.cz h.pay.pole.1 ut ez y0 d0x0 d1x0 d3x0
      ·rcases step53 a (1) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 1 ζ h.q.hc h.q.hL h.bi h.so h.cz h.pay.pole.1 ut y0 d0x0 d1x0 d2x1 d3x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 9 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 kz kwz y0 d0x0 d5x0 d5x5 ve
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 0 ay d4x0 d5x0)
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 10 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 ut kz y0 d0x0 d1x0 d3x0 d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 11 ζ h.q.hc h.q.hL h.b0 h.bi h.cz h.pay.pole.1 ut ez kz y0 d1x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 12 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez tf y0 d6x0 d7x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez tf y0 d2x1 d2x2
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 1 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut av cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 3 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 2 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hg ie z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 3 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 4 ζ h.q.hL h.q.hv.1 h.bi h.so h.cz un ut cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax3 d0x0
    ·rcases step53 w (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ie hk g0x0 wax1 wax3 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 6 ζ h.q.hc h.q.hs h.bi h.so h.cz re un ut ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 3 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz re un ut cm ie hk lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 6 ζ h.q.hv.1 h.q.hr h.bi h.so h.cz re un ut ie hk lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 7 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut ie hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 8 ζ h.q.hs h.bi h.so h.cz re un ut ie hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 9 ζ h.q.hv.1 h.q.hr h.bi h.so h.cz re un ut cm ie hk lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 12 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f9 fg73k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.highCash64 high with ⟨d1x0,d1x1⟩|d1x0|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av ie high.eq g0x0 wax0 wax2 d0x0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 15 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz un ut ie high.eq g0x0 wax0 wax2 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 16 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hg ie high.eq wax0 wax2 d2x0 d2x1 d2x5
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d1x1 d2x0)
      ·rcases step53 k (20) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ya hg ie high.eq wax0 wax2 d2x0 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 r (23) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f5 fg73k4 0 hg high.eq wax0 d1x1 d3x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 7 ζ h.q.hc h.q.hL h.bi h.so h.cz h.pay.pole.1 ut ie g0x0 wax0 wax2 d3x0 d4x0 d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x1 d4x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz h.pay.pole.1 ut hg high.eq wax0 wax2 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 18 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 19 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 21 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 22 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 23 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ie lm la high.eq high.w2 g0x0 g0x1 y

theorem certJoin70F32u1088:Rules53 .f 32 ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩:=by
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 13 ζ h.q.hc h.bi h.so h.cz re un ez ezr erz t0 l0 y0 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pole.1 ut ez t0 l0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 15 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re un ezr t0 l0 y0 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 24 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ay ez erz t0 l0 y0 d0x1 d1x0 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 16 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut t0 l0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 17 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ez erz t0 l0 y0 d1x0 d2x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 t0 l0 y0 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 9 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 9 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 9 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 9 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 9 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hv.1 ez kwz tf d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 19 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz un ut uk ez kz kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 20 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz un ut ez y0 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 tf y0 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 22 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 kz tf y0 d2x0 d2x5 ve d3x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 25 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 10 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 26 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 10 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 11 ζ h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv cm ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 27 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 28 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·rcases step53 w (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz un ut hk g0x0 wax1 wax3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 13 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut uv ie hk g0x0 wax1 wax3 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 1 h.q.hv.1 h.q.hs re ie hk d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 14 ζ h.q.hc h.q.hr h.bi h.cz re un ut hk hs g0x0 wax0 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 16 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 8 ζ h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz re un ut av cm hk lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 30 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 31 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hk lmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (1) with d4x0|d4x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k5 1 h.q.hv.1 h.q.hs re ie hk d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 0 ζ h.q.hr h.bi h.cz re un ut hk hs y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 1 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 2 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 3 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 5 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut uv hg ie la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg ie la high.eq wax0 wax2 d2x0
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz av high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut hg high.eq wax0 wax2 d0x0 d3x1
       ·exact False.elim (WidePrice73.f9 fg73k8 2 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d0x0 d3x2)
     ·exact False.elim (WidePrice73.f6 fg73k5 2 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 17 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 15 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 17 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70F64u354w0:Rules53 .f 64 ⟨32402856,16200099,-25212982,5595685,7011406,6939190,-2429754,1178919,2153049,50,0,5000000000,-4877768,20,322372,0,119611⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut yn ezr kz l0 y0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut yn ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut yn kz tf y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv yn tf y0 d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 9 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 10 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 11 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 10 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 12 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv yn cm ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 1 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 3 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 5 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 13 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv yn ie hk g0x0 wax1 wax3 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut yn hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 6 ζ h.q.hi h.q.ha h.bi h.so h.cz un ut av yn cm ie hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 7 ζ h.q.hi h.bi h.so h.cz un ut uv yn cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 8 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut yn hk rv g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 9 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut yn hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 10 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm ie hk rv y d0x0 d1x0 d2x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 15 ζ h.q.hc h.q.hv.1 h.q.ha h.so h.cz un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 16 ζ h.q.hc h.q.hL h.q.hv.1 h.so h.cz un ut av yn hg ie la high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 yn hg ie high.eq wax0 wax1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz un ut av yn hg ie la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz un ut av yn hg la high.eq wax0 wax2 d0x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax2 d0x0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·exact False.elim (WidePrice73.f2 fg73k1 3 ya d1x0 d2x1)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 23 ζ h.q.hc h.q.hi h.bi h.cz uv av ay ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f7 fg73k6 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 24 ζ h.q.hc h.q.ha h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact False.elim (WidePrice73.f7 fg73k6 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d2x0 d2x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 3 d0x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d3x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x1 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 27 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 28 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 29 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut yn hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d0x1 d2x0)
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f10 fg73k9 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d0x3 d2x0 d3x0 d4x0)
        ·rcases step53 r (44) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 30 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d5x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k5 4 h.q.he.1 ya hg high.eq d0x1 d2x0 d4x0)
        ·rcases step53 r (44) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 30 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d5x0
     ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d0x1 d2x0)
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f10 fg73k9 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d0x3 d2x0 d3x0 d4x0)
        ·rcases step53 r (44) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 30 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d5x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k5 4 h.q.he.1 ya hg high.eq d0x1 d2x0 d4x0)
        ·rcases step53 r (44) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 30 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d5x0
     ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 2 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 3 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 4 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn ie la high.eq high.w2 g0x0 g0x1 y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70P128u76big {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 27 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 14 ζ h.q.hc h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 13 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin hg ie her z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 13 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 14 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 15 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 16 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 3 ζ h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hmin ie hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 17 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 18 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 15 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 27 ζ h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 18 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 29 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x0 y d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 19 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 30 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x1 y

theorem certJoin70P128u89big {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 29 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 28 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut hmin ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 29 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 31 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 20 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin hg ie her z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 0 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 21 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 22 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs lmu wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 23 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 12 ζ h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hmin ie hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 24 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 13 ζ h.q.hc h.q.hX h.q.hv.1 h.so h.cz un ut yn ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 29 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k31 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 1 ζ h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 5 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut cm hmin ie la high.eq g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 3 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut cm hmin lm la high.w2 g0x0 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 6 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 4 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut cm hmin ie lm la high.eq high.w2 g0x1 y

theorem certJoin70P128u89tiny {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87223937,-134840195,33166565,34254132,-67420097,-21748423,0,150000050,85907344,0,5000000000,-16583148,387933,679645,1359275,1631132⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 30 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 3 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut hmin ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so un ut hmin ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv cm hmin ie her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 9 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 6 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin hg ie her z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 7 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 8 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs lmu wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 9 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 17 ζ h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hmin ie hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 10 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 18 ζ h.q.hc h.q.hX h.q.hv.1 h.so h.cz un ut yn ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 18 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin ie lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 19 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut av cm hmin ie lm high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 20 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut cm hmin ie lm la high.eq high.w2 g0x1 y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
section UnitBranchE64areai0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE64areai0b0x68:EvenRules53 64 ⟨1008817,350,-1793259,484840,412390,3466807,-523727,370137,150826,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so av yn ay ezr d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 ut yn d0x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut yn d0x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 3 ζ h.q.hc h.q.he.1 h.bi h.so h.pay.pole.1 ut ay d0x0 d1x1 d2x0 d3x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 yn d0x0 d1x1 d3x0 d3x1 d3x5 vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 5 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 5 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 5 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 5 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 5 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi un ut yn ay erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so un ut yn hg ie hw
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
  ·rcases splitGap53 h.q.hp (by decide) (25) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 31 ζ h.q.hv.1 h.so un ut yn ya cm hg ie la high.eq d0x0 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases step53 k (38) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.so un ut yn hg ie la high.eq d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ut ay ie high.eq d0x0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 2 ζ h.q.hv.1 h.b0 h.so un ut yn ie la hw high.eq d0x0 d2x0 d2x1
    ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d2x0)
    ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d2x0)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d2x0|d2x0|d2x0
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi av yn ay ie lm high.eq d0x0 d1x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut yn ya hg ie high.eq high.w2 d0x0 d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 3 d3x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut yn ie high.eq d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d5x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ie high.eq d0x0 d1x0 d3x1 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d3x1 d4x0 d5x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay ie high.eq high.w2 d0x0 d1x0 d2x0 d3x1
     ·rcases step53 p (403) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 31 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d2x0 d3x3 d4x0 d5x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d3x1 d6x0
        ·rcases step53 w (86) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 hg ie lm high.eq d2x0 d3x0 d3x1 d7x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 10 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d1x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d2x0 d5x0
     ·rcases step53 p (403) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 31 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d2x0 d3x3 d4x0 d5x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d3x1 d6x0
        ·rcases step53 w (86) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 hg ie lm high.eq d2x0 d3x0 d3x1 d7x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 10 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq d1x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d2x0 d5x0
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 12 ζ h.q.hc h.q.he.1 h.bi un av yn ie lm high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 13 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.pay.pole.1 ut yn hg ie lm high.eq d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un av yn high.eq d0x0 d1x0 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un av yn lm high.eq d0x0 d1x0 d2x0 d3x1
     ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.hv.1 ie lm high.eq d2x0 d3x1)
     ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.hv.1 ie lm high.eq d2x0 d3x1)
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay ie high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d2x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f2 fg73k1 4 ay d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ya ie lm high.w5 d0x0 d1x0 d4x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f2 fg73k1 4 ay d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ya ie lm high.w5 d0x0 d1x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 20 ζ h.q.he.1 h.q.hv.1 h.bi h.so un ut yn ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 21 ζ h.q.he.1 h.q.hv.1 h.bi h.so un ut yn ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 22 ζ h.q.he.1 h.q.hv.1 h.bi h.so un ut yn cm ie lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE64areai0b068

section UnitBranchF64areai0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceF64areai0b0x68:Rules53 .f 64 ⟨22557412,6278831,-25316356,5656995,7001783,-4221496,-2346552,0,2155822,50,0,5000000000,-4830350,20,309362,0,119765⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 23 ζ h.q.hc h.q.he.1 h.b0 h.bi h.so h.cz un ut ezr kwz t0 l0 y0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 25 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ez tf y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 26 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv ez tf y0 d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 10 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 11 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 1 ζ h.q.hL h.b0 h.bi h.so h.cz un ut uv cm ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 16 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 17 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d0x0 d1x0
     ·rcases step53 k (12) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 2 ζ h.q.hc h.b0 h.bi h.so h.cz un ut ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 3 ζ h.q.hc h.q.hi h.bi h.cz un ut uv ie hk g0x0 wax1 wax3 d1x0 d2x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 4 ζ h.q.hc h.q.hr h.q.hs h.bi h.cz re un ut ie hk g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av cm hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 15 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 16 ζ h.q.he.2 h.b0 h.bi h.so h.cz re un ut hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 17 ζ h.q.hr h.q.hs h.bi h.cz re un ut ie hk y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 18 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 19 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut cm hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 20 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (44) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut hg la high.eq wax0 wax2 d1x0 d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 7 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 25 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f5 fg73k4 1 h.q.ha hg high.eq d1x1 d2x0 d3x0)
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 26 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 27 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d3x0 d4x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 12 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact False.elim (WidePrice73.f4 fg73k3 0 h.q.he.2 h.bi d0x0 d1x1 d2x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 19 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 19 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0 d3x0
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 3 d0x4 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k6 3 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 29 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 9 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2)
     ·exact False.elim (WidePrice73.f6 fg73k5 10 ie high.w2 d0x0 d0x1 d1x1)
     ·exact False.elim (WidePrice73.f6 fg73k5 10 ie high.w2 d0x0 d0x1 d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 30 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 31 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchF64areai0b068

section UnitBranchG32rangei0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceG32rangei0b0x68:Rules53 .g 32 ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩:=by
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 1 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz re yn ez ezr erz z0x0 z0x1 z0x3 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x3 d0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 un yn ezr z0x0 z0x1 z0x3 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 4 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ay ez erz z0x0 z0x1 z0x3 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 5 ζ h.q.hc h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d1x0 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 yn z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 7 ζ h.q.hc h.bi h.so h.cz h.pay.pole.1 ut yn ez erz kz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 7 ζ h.q.hc h.bi h.so h.cz h.pay.pole.1 ut yn ez erz kz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 7 ζ h.q.hc h.bi h.so h.cz h.pay.pole.1 ut yn ez erz kz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 7 ζ h.q.hc h.bi h.so h.cz h.pay.pole.1 ut yn ez erz kz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 7 ζ h.q.hc h.bi h.so h.cz h.pay.pole.1 ut yn ez erz kz z0x0 z0x1 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut yn ez erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut yn ez erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut yn ez erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut yn ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 20 ζ h.q.hL h.q.hi h.q.hK h.bi h.so h.cz un ut uv yn cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 21 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 22 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (17) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 23 ζ h.q.hL h.q.hv.1 h.bi h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 24 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm ie z0x0 z0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 25 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm ie gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 0 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 26 ζ h.q.he.1 h.q.hi h.bi h.cz un ut yn cm hg ie ef gr z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 27 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut yn cm ie ef gr hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 28 ζ h.q.hL h.q.hi h.bi h.cz un ut uv yn cm ie ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 29 ζ h.q.hL h.q.hi h.bi h.cz un ut uv yn cm ie ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg ie hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hs hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 23 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg ie hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 25 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg ie hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hs wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz un ut yn ie hs g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 27 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn cm ie hk hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 28 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.oddLimit un ut yn cm ie hk lmu g0x0 y d0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 31 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.cz un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 k (17) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 0 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz un ut ay hg ie la high.eq wax0 wax1 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 1 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz un ut av yn hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut ya hg ie high.eq wax0 wax1 d1x0
   ·rcases step53 r (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.so h.cz un ut yn hg ie high.eq wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn ie g0x0 wax0 wax1 wax3 d0x0
   ·rcases step53 r (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 6 ζ h.q.hc h.q.hL h.q.hv.1 h.so h.cz un ut av yn hg ie la high.eq wax0 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 7 ζ h.q.hc h.q.hL h.bi h.so h.cz av ay ie high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut yn high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pole.1 ut ay hg ie high.eq wax0 wax2 d1x0 d3x1
       ·exact False.elim (WidePrice73.f9 fg73k8 2 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d1x0 d3x2)
      ·exact False.elim (WidePrice73.f6 fg73k5 2 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ie g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 12 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d2x0 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 14 ζ h.q.hc h.b0 h.bi h.cz av yn ay ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 15 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut yn ie lm high.w2 g0x0 wax0 wax1 wax2 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d2x5
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 18 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ay ie high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 19 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 19 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 22 ζ h.q.hL h.q.he.1 h.q.ha h.bi h.so h.cz un ut av yn ie high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 23 ζ h.q.he.1 h.q.ha h.bi h.so h.cz un ut av yn ie high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 24 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 25 ζ h.q.hL h.q.he.1 h.q.ha h.bi h.so h.cz un ut av yn ie high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 26 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut av yn ie high.eq high.w2 g0x0 g0x1 y d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 27 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 28 ζ h.q.hL h.q.he.1 h.bi h.so h.cz un ut yn cm ie lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchG32rangei0b068

section UnitBranchP64gapi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceP64gapi0b0x68:Rules53 .p 64 ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 29 ζ h.q.hc h.q.hv.1 h.bi h.cz h.oddLimit re un ut ue erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 30 ζ h.q.hc h.q.hv.1 h.bi h.oddLimit re un ut ue erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.oddLimit un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.oddLimit un ut erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.oddLimit un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut ez kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 11 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases step53 w (0) with d1x0|d1x0
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut ez kwz z0x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.oddLimit un ut kwz z0x1 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ya kz z0x0 z0x1 d0x0 d3x0 d3x1 d3x5 ve
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with d2x0|d2x0
     ·rcases step53 k (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.cz un ut ez z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut ez z0x0 z0x1 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (16) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k5 12 h.q.hv.1 h.oddLimit ez d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut ez z0x0 z0x1 d3x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut av ya cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k32 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 1 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 2 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut av ya cm hg her z0x0 z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg ef z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv ya cm hg her hw z0x0 z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 20 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 23 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 5 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.oddLimit re un ut hk g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya hs g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 25 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ue ya cm hs lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 26 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz un ut hg la high.eq wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg high.eq wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv ya ie high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv ya ie high.eq high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 w (85) with d4x0|d4x0
         ·exact False.elim (WidePrice73.f5 fg73k4 2 h.q.ha hg high.eq wax0 d3x0 d4x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax1 eq7 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq high.w2 g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 13 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax1 eq7 d1x0 d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 p (1031) with d2x0|d2x0
       ·rcases step53 w (86) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.he.1 h.q.hv.1 hg ie lm d0x1 d3x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f8 fg73k7 14 h.q.hv.1 ay ie lm high.eq g0x0 d3x0 d4x0 d5x0)
          ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 5 h.q.he.2 h.q.hv.1 h.q.hv.2 lm high.eq g0x0 d3x0 d6x0)
           ·exact False.elim (WidePrice73.f6 fg73k5 13 ay high.eq g0x0 d0x1 d4x0 d5x0 d6x0)
         ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 d0x2 d1x0 d5x0 d6x0 d7x0
            ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d5x0 d7x0)
          ·rcases step53 k (69) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 7 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d5x0 d6x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax1 eq7 d0x3 d1x0 d2x0 d6x0
       ·rcases step53 r (43) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f7 fg73k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d3x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
         ·rcases step53 a (2) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f5 fg73k4 3 h.q.he.1 high.eq g0x0 d0x1 d3x0 d5x0)
          ·rcases step53 k (69) with d6x0|d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact False.elim (WidePrice73.f8 fg73k7 16 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 21 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 d0x2 d1x0 d3x0 d4x0 d7x0
           ·exact False.elim (WidePrice73.f7 fg73k6 9 h.q.he.1 ay hg high.eq eq7 d0x1 d4x0 d6x0)
         ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 d0x2 d1x0 d5x0 d6x0 d7x0
            ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d5x0 d7x0)
          ·rcases step53 k (69) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 7 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d5x0 d6x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax1 eq7 d0x2 d1x0 d5x0 d6x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 p (1031) with d2x0|d2x0
       ·rcases step53 w (86) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.he.1 h.q.hv.1 hg ie lm d0x1 d3x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f8 fg73k7 14 h.q.hv.1 ay ie lm high.eq g0x0 d3x0 d4x0 d5x0)
          ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 5 h.q.he.2 h.q.hv.1 h.q.hv.2 lm high.eq g0x0 d3x0 d6x0)
           ·exact False.elim (WidePrice73.f6 fg73k5 13 ay high.eq g0x0 d0x1 d4x0 d5x0 d6x0)
         ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 d0x2 d1x0 d5x0 d6x0 d7x0
            ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d5x0 d7x0)
          ·rcases step53 k (69) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 7 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d5x0 d6x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k35 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax1 eq7 d0x3 d1x0 d2x0 d6x0
       ·rcases step53 r (43) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f7 fg73k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d3x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
         ·rcases step53 a (2) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f5 fg73k4 3 h.q.he.1 high.eq g0x0 d0x1 d3x0 d5x0)
          ·rcases step53 k (69) with d6x0|d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact False.elim (WidePrice73.f8 fg73k7 16 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 21 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 d0x2 d1x0 d3x0 d4x0 d7x0
           ·exact False.elim (WidePrice73.f7 fg73k6 9 h.q.he.1 ay hg high.eq eq7 d0x1 d4x0 d6x0)
         ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 d0x2 d1x0 d5x0 d6x0 d7x0
            ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d5x0 d7x0)
          ·rcases step53 k (69) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f7 fg73k6 7 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d5x0 d6x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax1 eq7 d0x2 d1x0 d5x0 d6x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv ya ie high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 25 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya la high.eq g0x0 g0x1 y d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ya lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 27 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 28 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k33 31 ζ h.q.hi h.bi h.so h.cz un ut ya lm la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 0 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 1 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv ya ie high.eq high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya cm lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchP64gapi0b068
end
section
section UnitBranchA32variationi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceA32variationi0b0x68:Rules53 .a 32 ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 27 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 28 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut ezr erz z0x0 z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 14 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz uk z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 12 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ay ez z0x0 z0x2 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d2x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 3 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut z0x0 z0x2 d0x0 d1x0 d1x1 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f5 fg73k4 4 z0x0 d1x1 d2x0 ve d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d2x5 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.so un ut ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 11 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 14 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 12 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 17 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hk g0x0 wax1 wax3 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 15 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut hk g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 16 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut hs g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d1x0)
     ·rcases step53 k (2) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 15 h.q.hi ie hk d0x0 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hk g0x0 wax0 wax2 d0x0 d0x5 d1x0 d2x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 13 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hk rv lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 18 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 19 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hk lmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 20 ζ h.q.hi h.q.hr h.bi h.cz re un ut hk y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 21 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut hs y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d4x0)
       ·rcases step53 k (2) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k5 15 h.q.hi ie hk d3x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 22 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 23 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 24 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut uv av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 27 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg ie la high.eq wax0 wax2 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut hg la high.eq wax0 wax2 d1x0 d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 2 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm high.eq g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 31 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 0 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 1 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA32variationi0b068

section UnitBranchA64gapi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceA64gapi0b0x68:Rules53 .a 64 ⟨69400428,29696908,-38972872,7330552,24161883,-11020369,-10233386,-6120820,3328937,50,0,5000000000,-7057190,1597886,765644,0,266311⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 2 ζ h.q.hc h.q.hs h.bi h.so h.cz h.oddLimit re un ut erz z0x0 z0x1 z0x3 d0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ya kz z0x1 z0x3 d0x0 d0x1 d0x5 ve vr vw
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 4 ζ h.q.hc h.q.hs h.bi h.so h.oddLimit re un ut erz z0x0 z0x1 z0x3 z0x4 d0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ya kz z0x1 z0x3 z0x4 d0x0 d0x1 d0x5 ve vr vw
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.oddLimit un ut ya erz z0x0 z0x1 d0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya z0x0 z0x1 d0x0 d0x1 d0x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.oddLimit un ut uv ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.oddLimit un ut uv ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut ez kz kwz z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 11 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.oddLimit un ut ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 12 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 14 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 15 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 17 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 19 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut av ya cm hg her z0x0 z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 20 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv cm hg ef hw z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 21 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya cm hg her hw z0x0 z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hg hs hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs wax0 wax1 wax3 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (9) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hk wax0 d0x0 d2x0)
      ·rcases step53 w (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 8 ζ h.q.hc h.q.he.2 h.bi h.cz h.oddLimit un ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 22 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.limit h.oddLimit un ut ya hk g0x0 wax1 wax3 d1x0 d3x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ya hg hk wax0 wax1 wax3 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 23 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut hk g0x0 wax0 wax2 d0x0 d1x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut hk g0x0 wax0 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 25 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.limit h.oddLimit un ut ya hk g0x0 wax0 wax2 d0x0 d2x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya hk g0x0 wax0 wax2 d0x0 d0x1 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 10 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut ue ya cm hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 11 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hs lmu g0x0 y d0x0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hs lmu y d0x0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hk lmu y d0x0 d1x0 d2x1
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 14 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv hs rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 15 ζ h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut hk y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 16 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut hk y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 17 ζ h.q.he.2 h.bi h.so h.cz h.limit h.oddLimit un ut ya hk y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 18 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x1 d3x5 vr
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 19 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 27 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz av ya lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f7 fg73k6 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 1 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 2 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x0 d1x2 d2x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 20 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.he.1 h.q.hv.1 hg ie lm d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·rcases step53 r (44) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ya hg ie lm d2x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 5 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k34 20 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.he.1 h.q.hv.1 hg ie lm d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·rcases step53 r (44) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ya hg ie lm d2x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 5 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 10 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya lm high.eq high.w2 high.w5 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 11 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya lm high.eq high.w2 high.w5 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya lm high.eq high.w2 high.w5 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA64gapi0b068

section UnitBranchE128den67
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE128denx67:EvenRules53 128 ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 8 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.oddLimit un ut erz hz.hw d0x0
  ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
   rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un kz d0x0 ve vr vw d1x0
   ·exact False.elim (WidePrice73.f2 fg73k1 5 ya d0x1 d1x0)
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 10 ζ h.q.hc h.bi h.oddLimit re un ut uk hg ie hw d0x0 d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 12 ζ h.q.hc h.q.he.2 h.b0 h.so un ut hg hw d0x0 d2x0 d3x0 d4x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.limit un ut ya hg d2x0 d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.oddLimit un ut hg d1x0 d2x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 15 ζ h.q.hc h.q.he.2 h.bi h.oddLimit un ut hg hw d0x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.limit un ut ya hg ie d1x0 d5x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.oddLimit un ut hg hw d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.oddLimit un ut hg hw d0x0 d2x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (-1) with d4x0|d4x0
      ·rcases step53 k (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x2 d0x3 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x2 d1x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f4 fg73k3 1 h.q.he.2 d0x3 d3x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 21 ζ h.q.hc h.q.hv.2 h.b0 h.so h.pay.pole.1 un hg ie d0x0 d1x0 d2x0 d5x0
     ·exact False.elim (WidePrice73.f5 fg73k4 5 h.q.hv.2 hw d0x0 d2x0 d3x0)
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 23 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un hg hw d0x0 d1x0 d3x0 d4x0
     ·rcases step53 k (3) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x3 d1x0 d2x0 d5x0
       ·exact False.elim (WidePrice73.f5 fg73k4 6 h.q.hv.2 hw d0x0 d4x0 d5x0)
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 26 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un hg hw d0x0 d1x0 d5x0 d6x0
       ·rcases step53 k (4) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un hg ie d0x0 d0x3 d1x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg hw d0x0 d1x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 29 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un hg ie hw d0x0 d1x0 d7x0
   ·exact False.elim (WidePrice73.f2 fg73k1 5 ya d0x1 d1x0)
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
   ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f9 fg73k8 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0)
    ·rcases step53 k (76) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 30 ζ h.b0 h.so un ut ya cm hg ie high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 31 ζ h.q.he.2 h.q.hi h.so un ut cm hg la high.eq d0x0 d1x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 0 ζ h.q.he.2 h.b0 h.so un ut ya cm hg high.eq d0x0 d1x0 d3x0 d4x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 1 ζ h.q.hc h.q.he.1 h.bi un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 4 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d4x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 5 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d5x0
       ·exact False.elim (WidePrice73.f5 fg73k4 7 h.q.he.1 high.eq d2x0 d3x1 d4x0 d5x0)
       ·rcases step53 p (810) with d6x0|d6x0
        ·rcases step53 r (89) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d6x0 d7x0
        ·rcases step53 r (89) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d5x0 d7x0)
         ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 6 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d7x0 d8x0
          ·rcases step53 k (107) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 8 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 9 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d9x0
     ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 4 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d4x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 5 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d5x0
       ·exact False.elim (WidePrice73.f5 fg73k4 7 h.q.he.1 high.eq d2x0 d3x1 d4x0 d5x0)
       ·rcases step53 p (810) with d6x0|d6x0
        ·rcases step53 r (89) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d6x0 d7x0
        ·rcases step53 r (89) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d5x0 d7x0)
         ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 6 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d7x0 d8x0
          ·rcases step53 k (107) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 8 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 9 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d9x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 10 ζ h.q.he.2 h.b0 h.so un ut ya lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f6 fg73k5 16 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 11 ζ h.b0 h.so un ut ya lm la high.eq high.w2 d0x0 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 12 ζ h.q.he.2 h.b0 h.so un ut ya cm lm la high.eq high.w2 d0x0 d2x1
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f6 fg73k5 17 h.q.he.2 hg high.eq d0x1 d0x3 d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 13 ζ h.q.hi h.b0 h.so h.pay.pole.1 un cm ie high.eq d0x0 d0x1 d1x0 d2x0 d3x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 15 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d3x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f7 fg73k6 11 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 16 ζ h.q.hi h.b0 h.so h.pay.pole.1 un ie high.eq d0x0 d0x1 d1x0 d3x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 17 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un cm high.eq high.w2 d0x0 d0x1 d1x0 d3x1
   ·exact False.elim (WidePrice73.f2 fg73k1 5 ya d0x1 d1x0)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE128den67

section UnitBranchE128spread67
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE128spreadx67:EvenRules53 128 ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 10 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 11 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 12 ζ h.q.hc h.q.hv.1 h.b0 h.pay.pole.1 un ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f5 fg73k4 8 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 14 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f5 fg73k4 8 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 14 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f5 fg73k4 8 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 14 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f5 fg73k4 8 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 14 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f5 fg73k4 8 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 14 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k10 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 18 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so un ut ue yn hg ie hw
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
  ·rcases step53 r (102) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f9 fg73k8 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d2x0)
    ·exact False.elim (WidePrice73.f9 fg73k8 6 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq d0x0 d1x0 d2x0)
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 19 ζ h.q.hv.1 h.b0 h.so un ut ay cm hg la high.eq d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 20 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so un ut ay cm hg high.eq d0x0 d2x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 21 ζ h.q.hc h.q.hi h.b0 un uv ay ie high.eq high.w2 high.w5 d0x0 d1x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 22 ζ h.q.hc h.q.ha h.b0 h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x1 d2x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 23 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 24 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d3x0 d3x1
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 3 d2x0 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (42) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f6 fg73k5 18 h.q.he.2 h.q.ha hg lm d2x1 d3x0 d6x0)
        ·exact False.elim (WidePrice73.f7 fg73k6 12 h.q.hi high.eq d1x0 d2x1 d2x2 d3x0 d5x0 d6x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 25 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x1 d3x0 d5x1 d5x2
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (373) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f8 fg73k7 17 h.q.he.2 lm high.eq d0x0 d1x0 d2x1 d3x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 22 ζ h.q.hc h.q.he.2 h.b0 h.pay.pole.1 un ay lm high.eq d1x0 d3x0 d5x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f3 fg73k2 1 h.q.hi d2x1 d3x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 26 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d3x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f2 fg73k1 6 ay d6x0 d7x0)
         ·rcases step53 r (87) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f6 fg73k5 19 h.q.he.2 hg lm d2x1 d3x0 d6x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 27 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x0 d8x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 28 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x1 d3x0 d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 3 d2x0 d5x0)
       ·exact False.elim (WidePrice73.f1 fg73k0 4 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 29 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x1 d3x0 d4x0 d5x2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 4 ay d4x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f6 fg73k5 20 h.q.he.2 hg lm d2x1 d3x0 d4x0 d7x0)
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 30 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d7x0 d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 13 h.q.hi high.eq d1x0 d2x1 d2x2 d3x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 31 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d8x0
     ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.hi high.w2 d2x2 d3x0 d3x1)
    ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d3x0|d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d2x1 d5x0)
       ·rcases step53 k (106) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 0 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie lm high.eq high.w5 d0x0 d1x0 d4x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 1 ζ h.q.hc h.b0 h.pay.pole.1 un ie high.eq d1x0 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 p (821) with d8x0|d8x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f10 fg73k9 1 h.q.hv.1 ie high.eq d0x0 d1x0 d2x0 d2x3 d3x0 d7x0 d8x0 d9x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f2 fg73k1 7 ay d9x0 d10x0)
            ·rcases step53 r (88) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f8 fg73k7 18 h.q.hv.1 hg ie high.eq d2x0 d3x0 d7x0 d9x0 d11x0)
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x2 d4x0 d6x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 3 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x0 d4x0 d6x0 d12x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·rcases step53 p (827) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f10 fg73k9 2 h.q.hv.1 ie high.eq d0x0 d1x0 d2x0 d2x3 d3x0 d7x0 d9x0 d10x0)
            ·rcases step53 k (107) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f9 fg73k8 7 h.q.hv.1 ie high.eq d0x0 d1x0 d2x0 d3x0 d7x0 d9x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un ay high.eq d1x0 d3x0 d4x0 d9x0 d11x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f2 fg73k1 7 ay d9x0 d10x0)
            ·rcases step53 r (88) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f8 fg73k7 18 h.q.hv.1 hg ie high.eq d2x0 d3x0 d7x0 d9x0 d11x0)
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x2 d4x0 d6x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 3 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x0 d4x0 d6x0 d12x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d2x1 d4x0 d4x1)
     ·exact False.elim (WidePrice73.f7 fg73k6 14 h.q.hv.1 ie lm high.eq d2x1 d3x0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 4 ay d3x0 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 5 ζ h.q.hc h.b0 h.pay.pole.1 un ie lm high.w5 d0x0 d1x0 d3x0 d4x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (107) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f8 fg73k7 19 h.q.hv.1 ie d0x0 d1x0 d2x0 d6x0 d7x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un ay high.eq d0x0 d1x0 d4x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 7 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x2 d4x0 d6x0 d8x0
         ·exact False.elim (WidePrice73.f5 fg73k4 7 h.q.he.1 high.eq d1x0 d2x1 d6x0 d7x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f2 fg73k1 8 ay d7x0 d8x0)
          ·rcases step53 p (810) with d9x0|d9x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d10x0)
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d4x0 d10x0 d11x0
             ·exact False.elim (WidePrice73.f9 fg73k8 8 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d2x3 d9x0 d10x0 d11x0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·exact False.elim (WidePrice73.f2 fg73k1 9 ay d11x0 d12x0)
              ·rcases step53 k (107) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ h.q.hc h.b0 h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d4x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 23 ζ h.q.hc h.q.hv.1 h.b0 h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d2x3 d9x0 d13x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d10x0)
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un high.eq d0x0 d1x0 d4x0 d8x0 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·exact False.elim (WidePrice73.f2 fg73k1 9 ay d11x0 d12x0)
              ·rcases step53 k (107) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ h.q.hc h.b0 h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d4x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d4x0 d13x0
      ·exact False.elim (WidePrice73.f1 fg73k0 5 d3x0 d4x1)
    ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d3x0|d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 ay ie lm high.eq d2x1 d5x0)
       ·rcases step53 k (106) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 0 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie lm high.eq high.w5 d0x0 d1x0 d4x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 1 ζ h.q.hc h.b0 h.pay.pole.1 un ie high.eq d1x0 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 p (821) with d8x0|d8x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f10 fg73k9 1 h.q.hv.1 ie high.eq d0x0 d1x0 d2x0 d2x3 d3x0 d7x0 d8x0 d9x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f2 fg73k1 7 ay d9x0 d10x0)
            ·rcases step53 r (88) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f8 fg73k7 18 h.q.hv.1 hg ie high.eq d2x0 d3x0 d7x0 d9x0 d11x0)
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x2 d4x0 d6x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 3 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x0 d4x0 d6x0 d12x0
          ·rcases step53 a (5) with d9x0|d9x0
           ·rcases step53 p (827) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f10 fg73k9 2 h.q.hv.1 ie high.eq d0x0 d1x0 d2x0 d2x3 d3x0 d7x0 d9x0 d10x0)
            ·rcases step53 k (107) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f9 fg73k8 7 h.q.hv.1 ie high.eq d0x0 d1x0 d2x0 d3x0 d7x0 d9x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un ay high.eq d1x0 d3x0 d4x0 d9x0 d11x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f2 fg73k1 7 ay d9x0 d10x0)
            ·rcases step53 r (88) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f8 fg73k7 18 h.q.hv.1 hg ie high.eq d2x0 d3x0 d7x0 d9x0 d11x0)
             ·rcases splitGap53 h.q.hp (by decide) (44) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x2 d4x0 d6x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 3 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x0 d4x0 d6x0 d12x0
      ·exact False.elim (WidePrice73.f6 fg73k5 5 ie high.w2 d2x1 d4x0 d4x1)
     ·exact False.elim (WidePrice73.f7 fg73k6 14 h.q.hv.1 ie lm high.eq d2x1 d3x0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 4 ay d3x0 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 5 ζ h.q.hc h.b0 h.pay.pole.1 un ie lm high.w5 d0x0 d1x0 d3x0 d4x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (107) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f8 fg73k7 19 h.q.hv.1 ie d0x0 d1x0 d2x0 d6x0 d7x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un ay high.eq d0x0 d1x0 d4x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 7 ζ h.q.hc h.b0 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x2 d4x0 d6x0 d8x0
         ·exact False.elim (WidePrice73.f5 fg73k4 7 h.q.he.1 high.eq d1x0 d2x1 d6x0 d7x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f2 fg73k1 8 ay d7x0 d8x0)
          ·rcases step53 p (810) with d9x0|d9x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d10x0)
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d4x0 d10x0 d11x0
             ·exact False.elim (WidePrice73.f9 fg73k8 8 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d2x3 d9x0 d10x0 d11x0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·exact False.elim (WidePrice73.f2 fg73k1 9 ay d11x0 d12x0)
              ·rcases step53 k (107) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ h.q.hc h.b0 h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d4x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 23 ζ h.q.hc h.q.hv.1 h.b0 h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d2x3 d9x0 d13x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d10x0)
            ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ h.q.hc h.b0 h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un high.eq d0x0 d1x0 d4x0 d8x0 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·exact False.elim (WidePrice73.f2 fg73k1 9 ay d11x0 d12x0)
              ·rcases step53 k (107) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ h.q.hc h.b0 h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d4x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d4x0 d13x0
      ·exact False.elim (WidePrice73.f1 fg73k0 5 d3x0 d4x1)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 12 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 13 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 14 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so un ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE128spread67
end
