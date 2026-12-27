import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fg73r1:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def fg73r2:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r3:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r6:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 64))
private noncomputable def fg73r9:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 63))
private noncomputable def fg73r11:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 0)
private noncomputable def fg73r12:FQ.R:=.eq (.v 0) (.mul (2) (.k 128))
private noncomputable def fg73r13:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def fg73r14:FQ.R:=.le (.v 1) (.k 129)
private noncomputable def fg73r15:FQ.R:=.eq (.v 0) (.mul (3) (.k 128))
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.k 128)) (.v 0)
private noncomputable def fg73r17:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 2)) (.k 0)
private noncomputable def fg73r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r19:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r22:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r23:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r25:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r26:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r27:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r28:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (0) (.k 128))
private noncomputable def fg73r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (1) (.k 128))
private noncomputable def fg73r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (4) (.k 128))
private noncomputable def fg73r33:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (5) (.k 128))
private noncomputable def fg73r34:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.k 128))
private noncomputable def fg73r35:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r36:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 70))
private noncomputable def fg73r37:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fg73r38:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 1)) (.add (.v 2) (.v 3))
private noncomputable def fg73r39:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def fg73r40:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def fg73r41:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r42:FQ.R:=.le (.v 3) (.k 129)
private noncomputable def fg73r43:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r44:FQ.R:=.eq (.v 1) (.k 0)
private noncomputable def fg73r45:FQ.R:=.le (.v 0) (.add (.v 2) (.v 3))
private noncomputable def fg73r46:FQ.R:=.le (.sub (.v 4) (.v 1)) (.mul (2) (.k 16))
private noncomputable def fg73r47:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 4)) (.v 3))) (.neg (.k 128))
private noncomputable def fg73r48:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 2))
private noncomputable def fg73r49:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r51:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r52:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r53:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r54:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fg73r55:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 1)
private noncomputable def fg73r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (2) (.k 128))
private noncomputable def fg73r57:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.v 1)) (.v 2))
private noncomputable def fg73r58:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 15))
private noncomputable def fg73r59:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r60:FQ.R:=.le (.add (.add (.v 4) (.v 2)) (.v 5)) (.k 1)
private noncomputable def fg73r61:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 3)) (.v 1))) (.neg (.k 128))
private noncomputable def fg73r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 128)
private noncomputable def fg73r63:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r64:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul (2) (.k 70))
private noncomputable def fg73r65:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r66:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r67:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 5)) (.add (.v 3) (.v 2))
private noncomputable def fg73r68:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r69:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r70:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r71:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r72:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r73:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.mul (4) (.v 0)))
private noncomputable def fg73r74:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 2)) (.v 1)) (.k 1)) (.v 4)) (.v 5)) (.k 0)
private noncomputable def fg73r75:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r76:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r77:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r78:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 2)
private noncomputable def fg73r79:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r80:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 0))) (.v 5)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r81:FQ.R:=.le (.v 1) (.k 57)
private noncomputable def fg73r82:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r83:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 2)
private noncomputable def fg73r84:FQ.R:=.le (.v 0) (.k 56)
private noncomputable def fg73r85:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r86:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r87:FQ.R:=.le (.add (.v 4) (.v 3)) (.k 1)
private noncomputable def fg73r88:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 1)
private noncomputable def fg73r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 2)) (.v 1))) (.k 128)
private noncomputable def fg73r90:FQ.R:=.le (.add (.mul (2) (.v 5)) (.v 4)) (.add (.v 1) (.v 2))
private noncomputable def fg73r91:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 70))
private noncomputable def fg73r92:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fg73r93:FQ.R:=.le (.v 0) (.k 59)
private noncomputable def fg73r94:FQ.R:=.le (.add (.v 4) (.v 3)) (.v 5)
private noncomputable def fg73r95:FQ.R:=.le (.mul (2) (.add (.k 70) (.k 1))) (.sub (.v 2) (.v 5))
private noncomputable def fg73r96:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r97:FQ.R:=.le (.v 3) (.k 66)
private noncomputable def fg73r98:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r99:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def fg73r100:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r101:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r102:FQ.R:=.le (.v 0) (.k 2)
private noncomputable def fg73r103:FQ.R:=.le (.add (.v 4) (.v 5)) (.v 3)
private noncomputable def fg73r104:FQ.R:=.eq (.v 0) (.sub (.v 2) (.v 1))
private noncomputable def fg73r105:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 0)) (.v 4))
private noncomputable def fg73r106:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r107:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 5)
private noncomputable def fg73r108:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r109:FQ.R:=.le (.add (.add (.v 6) (.v 2)) (.v 1)) (.k 1)
private noncomputable def fg73r110:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def fg73r111:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r112:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r113:FQ.R:=.le (.v 5) (.neg (.k 1))
private noncomputable def fg73r114:FQ.R:=.eq (.v 5) (.sub (.v 3) (.v 6))
private noncomputable def fg73r115:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 0)
private noncomputable def fg73r116:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r117:FQ.R:=.le (.v 5) (.k 83)
private noncomputable def fg73r118:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r119:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 6))) (.mul (5) (.k 128))
private noncomputable def fg73r120:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r121:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def fg73r122:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r123:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r124:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def fg73r125:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r126:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r127:FQ.R:=.le (.add (.v 4) (.v 3)) (.v 6)
private noncomputable def fg73r128:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 1) (.v 6))
private noncomputable def fg73r129:FQ.R:=.eq (.v 0) (.sub (.v 1) (.v 2))
private noncomputable def fg73r130:FQ.R:=.le (.v 3) (.v 1)
private noncomputable def fg73r131:FQ.R:=.le (.add (.v 4) (.v 5)) (.k 1)
private noncomputable def fg73r132:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r133:FQ.R:=.le (.v 0) (.neg (.k 1))
private noncomputable def fg73r134:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 4))) (.v 6)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r135:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r136:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def fg73r137:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r138:FQ.R:=.le (.v 2) (.k 140)
private noncomputable def fg73r139:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r140:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r141:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r142:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r143:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r144:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r145:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r146:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r147:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r148:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r149:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r150:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r151:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fg73r152:FQ.R:=.le (.v 7) (.k 127)
private noncomputable def fg73r153:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fg73r154:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r155:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 0)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r156:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r157:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r158:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 4)
private noncomputable def fg73r159:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r160:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 6))
private noncomputable def fg73r161:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.k 0)
private noncomputable def fg73r162:FQ.R:=.le (.sub (.v 3) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r163:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 7)))
private noncomputable def fg73r164:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 6)
private noncomputable def fg73r165:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.k 0)
private noncomputable def fg73r166:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fg73r167:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 1))
private noncomputable def fg73r168:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 7))) (.v 3))
private noncomputable def fg73r169:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 3)
private noncomputable def fg73r170:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 0))
private noncomputable def fg73r171:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r172:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 4))) (.v 7)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r173:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r174:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 128)
private noncomputable def fg73r175:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r176:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul (2) (.k 69))
private noncomputable def fg73r177:FQ.R:=.le (.add (.mul (2) (.v 8)) (.v 7)) (.add (.v 4) (.v 5))
private noncomputable def fg73r178:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fg73r179:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r180:FQ.R:=.le (.add (.v 6) (.v 5)) (.v 8)
private noncomputable def fg73r181:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def fg73r182:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 2) (.v 8))
private noncomputable def fg73r183:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fg73r184:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 4))) (.v 7)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r185:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r186:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r187:FQ.R:=.le (.sub (.v 2) (.v 8)) (.mul (2) (.k 70))
private noncomputable def fg73r188:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fg73r189:FQ.R:=.le (.add (.v 6) (.v 5)) (.k 1)
private noncomputable def fg73r190:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r191:FQ.R:=.le (.add (.mul (2) (.v 3)) (.v 0)) (.add (.v 4) (.v 5))
private noncomputable def fg73r192:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r193:FQ.R:=.le (.v 7) (.k 64)
private noncomputable def fg73r194:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r195:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 6))) (.v 8)) (.sub (.mul (2) (.v 7)) (.v 4))
private noncomputable def fg73r196:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fg73r197:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 4)))
private noncomputable def fg73r198:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21293781504) (.sub (.v 0) (.v 1))) (.mul (3481619456) (.v 1))) (.mul (-55705911296) (.v 2))) (.mul (14748901168) (.v 3))) (.mul (13104054480) (.sub (.v 4) (.v 5)))) (.mul (-25078588928) (.v 6))) (.mul (-3770513616) (.sub (.v 7) (.v 5)))) (.mul (5534756257) (.v 8))) (.mul (3279587072) (.v 9))) (.mul (2915577000) (.v 10))) (.mul (724568288) (.v 11))) (.mul (136729678) (.v 12))) (.mul (156999218) (.v 13))) (.mul (485929500) (.v 14))) (.k 0)
private noncomputable def fg73r199:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r200:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r201:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r202:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r203:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r204:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r205:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r206:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r207:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r208:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r209:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r210:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r211:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r212:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r213:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def fg73r214:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r215:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r216:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r217:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r218:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r219:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r220:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r221:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r222:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fg73r223:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fg73r224:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def fg73r225:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fg73r226:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def fg73r227:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fg73r228:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fg73r229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r230:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fg73r231:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r232:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fg73r233:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r234:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r235:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r236:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fg73r237:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r238:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r239:FQ.R:=.le (.v 4) (.k 32)
private noncomputable def fg73r240:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r241:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 4)
private noncomputable def fg73r242:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r243:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r244:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r245:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r246:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r247:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r248:FQ.R:=.le (.mul (2) (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r249:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r250:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r251:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r252:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r253:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (577280) (.sub (.v 0) (.v 1))) (.mul (577280) (.v 1))) (.mul (-1786880) (.v 2))) (.mul (461260) (.v 3))) (.mul (432180) (.sub (.v 4) (.v 5)))) (.mul (-893440) (.v 6))) (.mul (-116020) (.sub (.v 7) (.v 5)))) (.mul (187225) (.v 8))) (.mul (158080) (.v 9))) (.mul (97812) (.v 10))) (.mul (25235) (.v 11))) (.mul (2104) (.v 12))) (.mul (5166) (.v 13))) (.mul (16302) (.v 14))) (.k 0)
private noncomputable def fg73r254:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r255:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7770415360) (.sub (.v 0) (.v 1))) (.mul (7770415360) (.v 1))) (.mul (-23798785920) (.v 2))) (.mul (6210230580) (.v 3))) (.mul (5689162380) (.sub (.v 4) (.v 5)))) (.mul (-11899392960) (.v 6))) (.mul (-1560184780) (.sub (.v 7) (.v 5)))) (.mul (2368665290) (.v 8))) (.mul (2064488800) (.v 9))) (.mul (1256452218) (.v 10))) (.mul (307340755) (.v 11))) (.mul (56743061) (.v 12))) (.mul (73523989) (.v 13))) (.mul (209408703) (.v 14))) (.k 0)
private noncomputable def fg73r256:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (618240) (.sub (.v 0) (.v 1))) (.mul (618240) (.v 1))) (.mul (-1851520) (.v 2))) (.mul (490580) (.v 3))) (.mul (435180) (.sub (.v 4) (.v 5)))) (.mul (-925760) (.v 6))) (.mul (-127660) (.sub (.v 7) (.v 5)))) (.mul (160995) (.v 8))) (.mul (153760) (.v 9))) (.mul (87924) (.v 10))) (.mul (24125) (.v 11))) (.mul (7748) (.v 12))) (.mul (6102) (.v 13))) (.mul (14654) (.v 14))) (.k 0)
private noncomputable def fg73r257:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def fg73r258:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r259:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fg73r260:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r261:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def fg73r262:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r263:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21293781504) (.sub (.v 0) (.v 1))) (.mul (3481619456) (.v 1))) (.mul (-55705911296) (.v 2))) (.mul (14748901168) (.v 3))) (.mul (13104054480) (.sub (.v 4) (.v 5)))) (.mul (-25078588928) (.v 6))) (.mul (-3770513616) (.sub (.v 7) (.v 5)))) (.mul (5534756257) (.v 8))) (.mul (15037795328) (.v 6))) (.mul (3279587072) (.v 9))) (.mul (-12010397648) (.v 10))) (.mul (2915577000) (.v 11))) (.mul (724568288) (.v 12))) (.mul (136729678) (.v 13))) (.mul (156999218) (.v 14))) (.mul (485929500) (.v 15))) (.k 0)
private noncomputable def fg73r264:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r265:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r266:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r267:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r268:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r269:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fg73r270:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def fg73r271:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 8)
private noncomputable def fg73r272:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 4)
private noncomputable def fg73r273:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def fg73r274:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 14)
private noncomputable def fg73r275:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r276:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r277:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def fg73r278:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r279:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r280:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r281:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r282:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r283:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r284:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fg73r285:FQ.R:=.le (.mul (3) (.k 128)) (.v 15)
private noncomputable def fg73r286:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r287:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r288:FQ.R:=.le (.mul (9) (.k 128)) (.v 14)
private noncomputable def fg73r289:FQ.R:=.le (.mul (3) (.k 128)) (.v 13)
private noncomputable def fg73r290:FQ.R:=.le (.mul (4) (.k 128)) (.v 12)
private noncomputable def fg73r291:FQ.R:=.le (.mul (15) (.k 128)) (.v 15)
private noncomputable def fg73r292:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r293:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r294:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r295:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 4)
private noncomputable def fg73r296:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r297:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def fg73r298:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (577280) (.sub (.v 0) (.v 1))) (.mul (577280) (.v 1))) (.mul (-1786880) (.v 2))) (.mul (461260) (.v 3))) (.mul (432180) (.sub (.v 4) (.v 5)))) (.mul (-893440) (.v 6))) (.mul (-116020) (.sub (.v 7) (.v 5)))) (.mul (187225) (.v 8))) (.mul (1786880) (.v 6))) (.mul (158080) (.v 9))) (.mul (-398276) (.v 10))) (.mul (97812) (.v 11))) (.mul (25235) (.v 12))) (.mul (2104) (.v 13))) (.mul (5166) (.v 14))) (.mul (16302) (.v 15))) (.k 0)
private noncomputable def fg73r299:FQ.R:=.le (.mul (2) (.add (.k 70) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r300:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def fg73r301:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fg73r302:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r303:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r304:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7770415360) (.sub (.v 0) (.v 1))) (.mul (7770415360) (.v 1))) (.mul (-23798785920) (.v 2))) (.mul (6210230580) (.v 3))) (.mul (5689162380) (.sub (.v 4) (.v 5)))) (.mul (-11899392960) (.v 6))) (.mul (-1560184780) (.sub (.v 7) (.v 5)))) (.mul (2368665290) (.v 8))) (.mul (7965868160) (.v 6))) (.mul (2064488800) (.v 9))) (.mul (-5202438649) (.v 10))) (.mul (1256452218) (.v 11))) (.mul (307340755) (.v 12))) (.mul (56743061) (.v 13))) (.mul (73523989) (.v 14))) (.mul (209408703) (.v 15))) (.k 0)
private noncomputable def fg73r305:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r306:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r307:FQ.R:=.le (.add (.k 56) (.k 1)) (.v 3)
private noncomputable def fg73r308:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 3)
private noncomputable def fg73r309:FQ.R:=.le (.add (.k 59) (.k 1)) (.v 3)
private noncomputable def fg73r310:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r311:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r312:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r313:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r314:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r315:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fg73r316:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r317:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (618240) (.sub (.v 0) (.v 1))) (.mul (618240) (.v 1))) (.mul (-1851520) (.v 2))) (.mul (490580) (.v 3))) (.mul (435180) (.sub (.v 4) (.v 5)))) (.mul (-925760) (.v 6))) (.mul (-127660) (.sub (.v 7) (.v 5)))) (.mul (160995) (.v 8))) (.mul (153760) (.v 9))) (.mul (-394472) (.v 10))) (.mul (87924) (.v 11))) (.mul (24125) (.v 12))) (.mul (7748) (.v 13))) (.mul (6102) (.v 14))) (.mul (14654) (.v 15))) (.k 0)
private noncomputable def fg73r318:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def fg73r319:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def fg73r320:FQ.R:=.le (.add (.k 66) (.k 1)) (.v 3)
private noncomputable def fg73r321:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r322:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fg73r323:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def fg73r324:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fg73r325:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r326:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r327:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fg73r328:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r329:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fg73r330:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r331:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r332:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r333:FQ.R:=.eq (.v 10) (.mul (2) (.k 128))
private noncomputable def fg73r334:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r335:FQ.R:=.eq (.v 10) (.mul (3) (.k 128))
private noncomputable def fg73r336:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r337:FQ.R:=.le (.mul (4) (.k 128)) (.v 10)
private noncomputable def fg73r338:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r339:FQ.R:=.le (.mul (2) (.k 128)) (.v 10)
private noncomputable def fg73r340:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r341:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fg73r342:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fg73r343:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def fg73r344:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def fg73r345:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def fg73r346:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def fg73r347:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 13)
private noncomputable def fg73r348:FQ.R:=.le (.mul (2) (.k 128)) (.v 14)
private noncomputable def fg73r349:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def fg73r350:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def fg73r351:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 16)) (.v 4))
private noncomputable def fg73r352:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r353:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r354:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fg73r355:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r356:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r357:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r358:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fg73r359:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r360:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r361:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fg73r362:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r363:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fg73r364:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 70))
private noncomputable def fg73r365:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r366:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fg73r367:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r368:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r369:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r370:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r371:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fg73r372:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def fg73r373:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def fg73r374:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 13)
private noncomputable def fg73r375:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r376:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r377:FQ.R:=.le (.v 3) (.k 20)
private noncomputable def fg73r378:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r379:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 3)
private noncomputable def fg73r380:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def fg73r381:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def fg73r382:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def fg73r383:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def fg73r384:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def fg73r385:FQ.R:=.le (.mul (4) (.v 10)) (.v 16)
private noncomputable def fg73r386:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def fg73r387:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def fg73r388:FQ.R:=.le (.mul (4) (.v 10)) (.v 17)
private noncomputable def fg73r389:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 16))) (.v 14)
private noncomputable def fg73r390:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fg73r391:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r392:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fg73r393:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r394:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fg73r395:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def fg73r396:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r397:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r398:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 12)
private noncomputable def fg73r399:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 128))) (.v 13)
private noncomputable def fg73r400:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def fg73r401:FQ.R:=.le (.k 0) (.v 17)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r2,fg73r4,fg73r5],[1,2,1]⟩,⟨[fg73r2,fg73r6,fg73r7],[1,1,1]⟩,⟨[fg73r8,fg73r6,fg73r9],[1,1,1]⟩,⟨[fg73r10,fg73r6,fg73r11],[1,1,1]⟩,⟨[fg73r12,fg73r13,fg73r14],[-1,1,1]⟩,⟨[fg73r13,fg73r14,fg73r15],[1,1,-1]⟩,⟨[fg73r13,fg73r14,fg73r16],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r17,fg73r18],[4,-1]⟩,⟨[fg73r17,fg73r19],[4,1]⟩,⟨[fg73r17,fg73r20],[-4,1]⟩,⟨[fg73r17,fg73r21],[-4,1]⟩,⟨[fg73r18,fg73r19],[1,1]⟩,⟨[fg73r20,fg73r18],[1,-1]⟩,⟨[fg73r18,fg73r21],[-1,1]⟩,⟨[fg73r17,fg73r22],[4,-1]⟩,⟨[fg73r18,fg73r22],[1,-1]⟩,⟨[fg73r20,fg73r22],[1,-1]⟩,⟨[fg73r21,fg73r22],[1,-1]⟩,⟨[fg73r17,fg73r23],[4,1]⟩,⟨[fg73r18,fg73r23],[1,1]⟩,⟨[fg73r20,fg73r23],[1,1]⟩,⟨[fg73r21,fg73r23],[1,1]⟩,⟨[fg73r17,fg73r24],[-4,1]⟩,⟨[fg73r18,fg73r24],[-1,1]⟩,⟨[fg73r24,fg73r19],[1,1]⟩,⟨[fg73r25,fg73r22],[1,-1]⟩,⟨[fg73r25,fg73r23],[1,1]⟩,⟨[fg73r18,fg73r25],[-1,1]⟩,⟨[fg73r25,fg73r19],[1,1]⟩,⟨[fg73r26,fg73r19],[1,1]⟩,⟨[fg73r25,fg73r27],[1,1]⟩,⟨[fg73r26,fg73r27],[1,1]⟩,⟨[fg73r22,fg73r27],[1,1]⟩,⟨[fg73r25,fg73r28],[1,1]⟩,⟨[fg73r26,fg73r28],[1,1]⟩,⟨[fg73r22,fg73r28],[1,1]⟩,⟨[fg73r29,fg73r22],[1,-1]⟩,⟨[fg73r30,fg73r22],[1,-1]⟩,⟨[fg73r22,fg73r31],[1,-1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r22,fg73r32],[1,-1]⟩,⟨[fg73r22,fg73r33],[1,-1]⟩,⟨[fg73r22,fg73r34],[1,-1]⟩,⟨[fg73r29,fg73r31],[1,-1]⟩,⟨[fg73r30,fg73r31],[1,-1]⟩,⟨[fg73r31,fg73r32],[1,-1]⟩,⟨[fg73r31,fg73r33],[1,-1]⟩,⟨[fg73r31,fg73r34],[1,-1]⟩,⟨[fg73r31,fg73r28],[1,1]⟩,⟨[fg73r29,fg73r32],[1,-1]⟩,⟨[fg73r30,fg73r32],[1,-1]⟩,⟨[fg73r32,fg73r33],[1,-1]⟩,⟨[fg73r32,fg73r34],[1,-1]⟩,⟨[fg73r32,fg73r28],[1,1]⟩,⟨[fg73r29,fg73r33],[1,-1]⟩,⟨[fg73r30,fg73r33],[1,-1]⟩,⟨[fg73r33,fg73r34],[1,-1]⟩,⟨[fg73r33,fg73r28],[1,1]⟩,⟨[fg73r29,fg73r34],[1,-1]⟩,⟨[fg73r30,fg73r34],[1,-1]⟩,⟨[fg73r34,fg73r28],[1,1]⟩,⟨[fg73r29,fg73r28],[1,1]⟩,⟨[fg73r30,fg73r28],[1,1]⟩,⟨[fg73r29,fg73r35],[1,1]⟩,⟨[fg73r30,fg73r35],[1,1]⟩,⟨[fg73r22,fg73r35],[1,1]⟩,⟨[fg73r31,fg73r35],[1,1]⟩,⟨[fg73r32,fg73r35],[1,1]⟩,⟨[fg73r33,fg73r35],[1,1]⟩,⟨[fg73r34,fg73r35],[1,1]⟩,⟨[fg73r13,fg73r36,fg73r37,fg73r12],[1,1,1,-1]⟩,⟨[fg73r13,fg73r37,fg73r36,fg73r15],[1,1,1,-1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 3 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r13,fg73r37,fg73r36,fg73r16],[1,1,1,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 3 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r38,fg73r39,fg73r40,fg73r41,fg73r42],[1,1,1,2,2]⟩]
private theorem fg73k5:WidePrice73.allOkay73 4 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r43,fg73r44,fg73r45,fg73r46,fg73r47],[-4,4,4,4,1]⟩,⟨[fg73r38,fg73r48,fg73r49,fg73r41,fg73r42,fg73r50],[6,2,-6,12,10,1]⟩,⟨[fg73r51,fg73r52,fg73r53,fg73r54,fg73r55,fg73r56],[2,-1,2,-1,5,1]⟩]
private theorem fg73k6:WidePrice73.allOkay73 5 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r57,fg73r58,fg73r59,fg73r60,fg73r61],[4,4,4,4,1]⟩,⟨[fg73r41,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66,fg73r67],[12,1,10,10,2,-6,6]⟩,⟨[fg73r68,fg73r69,fg73r70,fg73r71,fg73r66,fg73r72],[1,1,1,2,-3,1]⟩,⟨[fg73r43,fg73r73,fg73r74,fg73r75,fg73r66],[-5,1,1,1,1]⟩,⟨[fg73r76,fg73r72,fg73r77,fg73r78,fg73r79],[1,-5,1,1,1]⟩,⟨[fg73r3,fg73r62,fg73r80,fg73r81,fg73r82,fg73r59,fg73r83],[12,-1,4,12,16,4,4]⟩,⟨[fg73r18,fg73r84,fg73r85,fg73r86,fg73r59,fg73r87,fg73r88],[-1,12,28,4,4,12,4]⟩,⟨[fg73r51,fg73r89,fg73r71,fg73r72,fg73r90,fg73r91,fg73r92],[2,1,10,-6,6,10,12]⟩,⟨[fg73r51,fg73r89,fg73r93,fg73r79,fg73r82,fg73r94,fg73r95],[4,-1,12,-4,4,4,4]⟩,⟨[fg73r96,fg73r68,fg73r97,fg73r98,fg73r99,fg73r49,fg73r100],[4,4,12,4,4,-4,1]⟩,⟨[fg73r51,fg73r101,fg73r102,fg73r82,fg73r103,fg73r104,fg73r66],[1,1,3,1,1,-1,-1]⟩]
private theorem fg73k7:WidePrice73.allOkay73 6 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r3,fg73r105,fg73r106,fg73r107,fg73r108,fg73r85,fg73r109,fg73r110],[12,4,28,4,12,4,12,-1]⟩,⟨[fg73r111,fg73r40,fg73r106,fg73r96,fg73r82,fg73r112,fg73r113,fg73r114],[2,1,7,1,1,1,3,-1]⟩,⟨[fg73r111,fg73r40,fg73r106,fg73r82,fg73r112,fg73r114,fg73r113,fg73r96],[2,1,7,1,1,-1,3,1]⟩,⟨[fg73r3,fg73r106,fg73r115,fg73r116,fg73r85,fg73r117,fg73r118,fg73r119],[12,4,12,4,28,12,4,-1]⟩,⟨[fg73r68,fg73r120,fg73r121,fg73r122,fg73r123,fg73r124,fg73r125,fg73r126],[14,2,2,2,2,6,4,1]⟩,⟨[fg73r18,fg73r84,fg73r86,fg73r85,fg73r59,fg73r127,fg73r87,fg73r128],[-1,12,4,28,4,4,8,4]⟩,⟨[fg73r129,fg73r130,fg73r131,fg73r103,fg73r132,fg73r133,fg73r134,fg73r59],[-1,1,2,1,1,3,1,7]⟩]
private theorem fg73k8:WidePrice73.allOkay73 7 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r68,fg73r62,fg73r135,fg73r132,fg73r136,fg73r59,fg73r137,fg73r138,fg73r139],[14,1,2,6,6,2,6,10,12]⟩,⟨[fg73r140,fg73r141,fg73r82,fg73r142,fg73r132,fg73r143,fg73r85,fg73r144,fg73r145],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r68,fg73r106,fg73r146,fg73r147,fg73r132,fg73r148,fg73r149,fg73r150,fg73r139],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r120,fg73r68,fg73r125,fg73r122,fg73r59,fg73r151,fg73r152,fg73r153,fg73r154],[2,14,6,2,6,12,10,-6,1]⟩,⟨[fg73r68,fg73r106,fg73r155,fg73r156,fg73r151,fg73r157,fg73r153,fg73r158,fg73r154],[2,14,2,1,2,6,-1,5,1]⟩,⟨[fg73r68,fg73r159,fg73r160,fg73r161,fg73r162,fg73r163,fg73r164],[3,2,1,2,1,1,3]⟩,⟨[fg73r68,fg73r165,fg73r166,fg73r167,fg73r168,fg73r169,fg73r170],[3,2,1,2,1,3,1]⟩,⟨[fg73r41,fg73r62,fg73r81,fg73r171,fg73r59,fg73r172,fg73r173,fg73r132,fg73r67],[8,-1,20,24,4,8,8,32,4]⟩]
private theorem fg73k9:WidePrice73.allOkay73 8 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r120,fg73r174,fg73r175,fg73r173,fg73r125,fg73r122,fg73r176,fg73r177,fg73r68,fg73r178],[2,1,10,6,6,2,10,6,14,12]⟩,⟨[fg73r41,fg73r62,fg73r138,fg73r82,fg73r179,fg73r173,fg73r180,fg73r181,fg73r59,fg73r182],[12,1,16,6,2,2,6,6,14,6]⟩,⟨[fg73r41,fg73r62,fg73r131,fg73r183,fg73r184,fg73r173,fg73r59,fg73r185,fg73r186,fg73r187],[12,1,6,6,2,2,14,6,10,10]⟩,⟨[fg73r41,fg73r62,fg73r188,fg73r59,fg73r179,fg73r173,fg73r186,fg73r181,fg73r187,fg73r189],[12,1,6,14,2,2,10,6,10,6]⟩,⟨[fg73r190,fg73r122,fg73r191,fg73r192,fg73r193,fg73r194,fg73r53,fg73r195,fg73r196,fg73r197],[4,32,4,24,20,8,8,8,4,1]⟩]
private theorem fg73k10:WidePrice73.allOkay73 9 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r198,fg73r199,fg73r200,fg73r194,fg73r201,fg73r122,fg73r202,fg73r203,fg73r175,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r209,fg73r210],[3,-7207873936,18519414784,16604268771,34917071360,26593971200,46520037376,32519726080,2121758208,8746731000,2173704864,410189034,470997654,1457788500,26593971200,42358487296]⟩,⟨[fg73r198,fg73r209,fg73r199,fg73r211,fg73r212,fg73r202,fg73r194,fg73r201,fg73r200,fg73r59,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r213],[3,27301223936,-8622379408,13650611968,2121758208,32162172672,16604268771,35624324096,17812162048,56001245184,8746731000,2173704864,410189034,470997654,1457788500,9838761216]⟩,⟨[fg73r198,fg73r214,fg73r82,fg73r211,fg73r194,fg73r200,fg73r122,fg73r199,fg73r215,fg73r216,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r217],[1,34917071360,2067113984,25078588928,5534756257,17812162048,50459808256,-14041648432,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,37691438080]⟩,⟨[fg73r198,fg73r199,fg73r218,fg73r212,fg73r202,fg73r194,fg73r201,fg73r171,fg73r219,fg73r220,fg73r211,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208],[1,288894160,39409131520,3481619456,4666770432,5534756257,17812162048,12263428608,15037795328,3279587072,16930199040,2915577000,724568288,136729678,156999218,485929500]⟩,⟨[fg73r198,fg73r219,fg73r192,fg73r200,fg73r199,fg73r194,fg73r201,fg73r218,fg73r221,fg73r222,fg73r216,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208],[1,13296985600,25078588928,1740809728,2029703888,5534756257,16071352320,48742672384,11074350592,1387183360,4666770432,2915577000,724568288,136729678,156999218,485929500]⟩,⟨[fg73r198,fg73r199,fg73r200,fg73r194,fg73r201,fg73r122,fg73r202,fg73r203,fg73r175,fg73r210,fg73r205,fg73r206,fg73r207,fg73r223,fg73r209,fg73r224],[3,-7207873936,18519414784,16604268771,34917071360,26593971200,46520037376,32519726080,2121758208,42358487296,2173704864,410189034,470997654,1457788500,26593971200,8746731000]⟩,⟨[fg73r198,fg73r209,fg73r199,fg73r211,fg73r212,fg73r202,fg73r194,fg73r201,fg73r200,fg73r59,fg73r213,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[3,27301223936,-8622379408,13650611968,2121758208,32162172672,16604268771,35624324096,17812162048,56001245184,9838761216,2173704864,410189034,470997654,1457788500,8746731000]⟩,⟨[fg73r198,fg73r214,fg73r82,fg73r211,fg73r194,fg73r200,fg73r122,fg73r199,fg73r215,fg73r216,fg73r217,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[1,34917071360,2067113984,25078588928,5534756257,17812162048,50459808256,-14041648432,2774366720,3279587072,37691438080,724568288,136729678,156999218,485929500,2915577000]⟩,⟨[fg73r198,fg73r199,fg73r218,fg73r212,fg73r202,fg73r194,fg73r201,fg73r171,fg73r219,fg73r220,fg73r211,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[1,288894160,39409131520,3481619456,4666770432,5534756257,17812162048,12263428608,15037795328,3279587072,16930199040,724568288,136729678,156999218,485929500,2915577000]⟩,⟨[fg73r198,fg73r219,fg73r192,fg73r200,fg73r199,fg73r194,fg73r201,fg73r218,fg73r221,fg73r222,fg73r216,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[1,13296985600,25078588928,1740809728,2029703888,5534756257,16071352320,48742672384,11074350592,1387183360,4666770432,724568288,136729678,156999218,485929500,2915577000]⟩,⟨[fg73r198,fg73r209,fg73r220,fg73r216,fg73r194,fg73r201,fg73r212,fg73r214,fg73r82,fg73r202,fg73r204,fg73r225,fg73r226,fg73r227,fg73r228,fg73r229],[1,4744530944,427459840,2852127232,5534756257,17812162048,18519414784,10293264384,7518897664,1814643200,2915577000,724568288,136729678,156999218,485929500,-3687225292]⟩,⟨[fg73r198,fg73r224,fg73r209,fg73r220,fg73r216,fg73r194,fg73r201,fg73r212,fg73r214,fg73r82,fg73r202,fg73r225,fg73r226,fg73r227,fg73r223,fg73r229],[1,2915577000,4744530944,427459840,2852127232,5534756257,17812162048,18519414784,10293264384,7518897664,1814643200,724568288,136729678,156999218,485929500,-3687225292]⟩,⟨[fg73r198,fg73r209,fg73r220,fg73r216,fg73r194,fg73r201,fg73r212,fg73r214,fg73r82,fg73r202,fg73r204,fg73r225,fg73r226,fg73r230,fg73r223,fg73r231],[1,4744530944,427459840,2852127232,5534756257,17812162048,18519414784,10293264384,7518897664,1814643200,2915577000,724568288,136729678,156999218,485929500,-3687225292]⟩,⟨[fg73r198,fg73r209,fg73r82,fg73r220,fg73r216,fg73r194,fg73r201,fg73r212,fg73r214,fg73r202,fg73r204,fg73r225,fg73r226,fg73r232,fg73r223,fg73r233],[1,4744530944,7518897664,427459840,2852127232,5534756257,17812162048,18519414784,10293264384,1814643200,2915577000,724568288,136729678,156999218,485929500,3687225292]⟩,⟨[fg73r198,fg73r213,fg73r200,fg73r234,fg73r218,fg73r194,fg73r201,fg73r235,fg73r209,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r175,fg73r238],[3,9838761216,18519414784,46520037376,66446103552,16604268771,34917071360,8323100160,26593971200,8746731000,2173704864,410189034,470997654,1457788500,2121758208,-3214961446]⟩,⟨[fg73r198,fg73r217,fg73r200,fg73r132,fg73r234,fg73r194,fg73r122,fg73r214,fg73r215,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,37691438080,17812162048,2067113984,27145702912,5534756257,50459808256,34917071360,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,-3981409762]⟩,⟨[fg73r198,fg73r235,fg73r239,fg73r234,fg73r218,fg73r194,fg73r201,fg73r200,fg73r219,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,2774366720,14004238336,25078588928,48742672384,5534756257,16071352320,1740809728,13296985600,3279587072,2915577000,724568288,136729678,156999218,485929500,36428318]⟩,⟨[fg73r198,fg73r200,fg73r234,fg73r217,fg73r194,fg73r122,fg73r214,fg73r132,fg73r215,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,17812162048,27145702912,37691438080,5534756257,50459808256,34917071360,2067113984,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,-3981409762]⟩,⟨[fg73r198,fg73r200,fg73r234,fg73r239,fg73r194,fg73r201,fg73r219,fg73r218,fg73r215,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,353626368,25078588928,15391421696,5534756257,17458535680,14684168960,54291405824,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,383224158]⟩,⟨[fg73r198,fg73r241,fg73r200,fg73r192,fg73r218,fg73r194,fg73r201,fg73r235,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r214,fg73r238],[3,46520037376,18519414784,75235766784,66446103552,16604268771,34917071360,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,26593971200,-3214961446]⟩,⟨[fg73r198,fg73r218,fg73r209,fg73r234,fg73r68,fg73r194,fg73r201,fg73r242,fg73r235,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,39960863232,15745048064,9333540864,19226667520,5534756257,17812162048,18519414784,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,471630750]⟩,⟨[fg73r198,fg73r175,fg73r234,fg73r210,fg73r194,fg73r201,fg73r243,fg73r218,fg73r209,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r244,fg73r240],[1,707252736,9333540864,3279587072,5534756257,17812162048,18519414784,40668115968,15037795328,2915577000,724568288,136729678,156999218,485929500,9333540864,471630750]⟩,⟨[fg73r198,fg73r173,fg73r216,fg73r68,fg73r194,fg73r201,fg73r200,fg73r52,fg73r209,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r245,fg73r240],[1,23260018688,3279587072,707252736,5534756257,3885684224,13926477824,-27852955648,25078588928,2915577000,724568288,136729678,156999218,485929500,2774366720,2805015966]⟩,⟨[fg73r198,fg73r246,fg73r247,fg73r234,fg73r194,fg73r201,fg73r68,fg73r216,fg73r218,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r244,fg73r238],[1,18519414784,2774366720,25078588928,5534756257,17812162048,3481619456,3279587072,52931544576,2915577000,724568288,136729678,156999218,485929500,2774366720,-3464631266]⟩,⟨[fg73r198,fg73r132,fg73r216,fg73r248,fg73r68,fg73r194,fg73r201,fg73r246,fg73r52,fg73r245,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,2774366720,3279587072,27852955648,3481619456,5534756257,17812162048,18519414784,52931544576,2774366720,2915577000,724568288,136729678,156999218,485929500,-4158222946]⟩,⟨[fg73r198,fg73r224,fg73r209,fg73r249,fg73r194,fg73r201,fg73r122,fg73r250,fg73r215,fg73r216,fg73r175,fg73r225,fg73r226,fg73r237,fg73r223,fg73r240],[1,2915577000,24371336192,9333540864,5534756257,17812162048,155521024,15745048064,2774366720,3279587072,707252736,724568288,136729678,156999218,485929500,2805015966]⟩,⟨[fg73r198,fg73r175,fg73r209,fg73r249,fg73r194,fg73r201,fg73r122,fg73r250,fg73r215,fg73r216,fg73r204,fg73r225,fg73r226,fg73r237,fg73r251,fg73r252],[1,707252736,24371336192,9333540864,5534756257,17812162048,155521024,15745048064,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,2805015966]⟩,⟨[fg73r253,fg73r199,fg73r212,fg73r202,fg73r194,fg73r220,fg73r59,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208],[1,-461260,577280,316160,187225,158080,316160,97812,25235,2104,5166,16302]⟩,⟨[fg73r253,fg73r199,fg73r212,fg73r202,fg73r194,fg73r220,fg73r59,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[1,-461260,577280,316160,187225,158080,316160,25235,2104,5166,16302,97812]⟩,⟨[fg73r253,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r227,fg73r228,fg73r229],[1,158080,316160,187225,577280,316160,97812,25235,2104,5166,16302,-115315]⟩,⟨[fg73r253,fg73r224,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r225,fg73r226,fg73r227,fg73r223,fg73r229],[1,97812,158080,316160,187225,577280,316160,25235,2104,5166,16302,-115315]⟩,⟨[fg73r253,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r230,fg73r223,fg73r231],[1,158080,316160,187225,577280,316160,97812,25235,2104,5166,16302,-115315]⟩]
private theorem fg73k11:WidePrice73.allOkay73 15 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r253,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r232,fg73r223,fg73r233],[1,158080,316160,187225,577280,316160,97812,25235,2104,5166,16302,115315]⟩,⟨[fg73r253,fg73r213,fg73r200,fg73r234,fg73r218,fg73r194,fg73r106,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r175,fg73r238],[3,474240,577280,1525760,3051520,561675,577280,293436,75705,6312,15498,48906,1154560,-103799]⟩,⟨[fg73r253,fg73r239,fg73r234,fg73r218,fg73r194,fg73r254,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,577280,893440,1786880,187225,577280,158080,97812,25235,2104,5166,16302,13507]⟩,⟨[fg73r253,fg73r234,fg73r239,fg73r194,fg73r250,fg73r218,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,893440,577280,187225,577280,632320,158080,97812,25235,2104,5166,16302,13507]⟩,⟨[fg73r253,fg73r200,fg73r192,fg73r241,fg73r218,fg73r194,fg73r106,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[3,577280,2680320,1525760,3051520,561675,577280,474240,293436,75705,6312,15498,48906,-103799]⟩,⟨[fg73r253,fg73r218,fg73r209,fg73r234,fg73r68,fg73r194,fg73r242,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,1209600,577280,316160,1154560,187225,577280,158080,97812,25235,2104,5166,16302,13507]⟩,⟨[fg73r253,fg73r175,fg73r234,fg73r210,fg73r194,fg73r243,fg73r218,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r244,fg73r240],[1,577280,316160,158080,187225,577280,1786880,97812,25235,2104,5166,16302,316160,13507]⟩,⟨[fg73r253,fg73r173,fg73r216,fg73r68,fg73r194,fg73r106,fg73r200,fg73r52,fg73r209,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,762880,158080,130560,187225,446720,446720,-893440,893440,97812,25235,2104,5166,16302,92547]⟩,⟨[fg73r253,fg73r246,fg73r234,fg73r194,fg73r68,fg73r216,fg73r218,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,577280,893440,187225,577280,158080,1786880,97812,25235,2104,5166,16302,-130813]⟩,⟨[fg73r253,fg73r216,fg73r248,fg73r68,fg73r194,fg73r246,fg73r52,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,158080,893440,577280,187225,577280,1786880,97812,25235,2104,5166,16302,-130813]⟩,⟨[fg73r253,fg73r224,fg73r209,fg73r249,fg73r194,fg73r68,fg73r250,fg73r216,fg73r175,fg73r225,fg73r226,fg73r237,fg73r223,fg73r240],[1,97812,632320,316160,187225,316160,577280,158080,261120,25235,2104,5166,16302,92547]⟩,⟨[fg73r253,fg73r175,fg73r209,fg73r249,fg73r194,fg73r68,fg73r250,fg73r216,fg73r204,fg73r225,fg73r226,fg73r237,fg73r251,fg73r252],[1,261120,632320,316160,187225,316160,577280,158080,97812,25235,2104,5166,16302,92547]⟩,⟨[fg73r255,fg73r199,fg73r212,fg73r202,fg73r194,fg73r220,fg73r59,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208],[1,-6210230580,7770415360,4128977600,2368665290,2064488800,4128977600,1256452218,307340755,56743061,73523989,209408703]⟩,⟨[fg73r255,fg73r199,fg73r212,fg73r202,fg73r194,fg73r220,fg73r59,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[1,-6210230580,7770415360,4128977600,2368665290,2064488800,4128977600,307340755,56743061,73523989,209408703,1256452218]⟩,⟨[fg73r255,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r227,fg73r228,fg73r229],[1,2064488800,4128977600,2368665290,7770415360,4128977600,1256452218,307340755,56743061,73523989,209408703,-1552557645]⟩,⟨[fg73r255,fg73r224,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r225,fg73r226,fg73r227,fg73r223,fg73r229],[1,1256452218,2064488800,4128977600,2368665290,7770415360,4128977600,307340755,56743061,73523989,209408703,-1552557645]⟩,⟨[fg73r255,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r230,fg73r223,fg73r231],[1,2064488800,4128977600,2368665290,7770415360,4128977600,1256452218,307340755,56743061,73523989,209408703,-1552557645]⟩,⟨[fg73r255,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r232,fg73r223,fg73r233],[1,2064488800,4128977600,2368665290,7770415360,4128977600,1256452218,307340755,56743061,73523989,209408703,1552557645]⟩,⟨[fg73r255,fg73r213,fg73r200,fg73r234,fg73r218,fg73r194,fg73r106,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r175,fg73r238],[3,6193466400,7770415360,20157348160,40314696320,7105995870,7770415360,3769356654,922022265,170229183,220571967,628226109,15540830720,-1434181156]⟩,⟨[fg73r255,fg73r239,fg73r234,fg73r218,fg73r194,fg73r254,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,7770415360,11899392960,23798785920,2368665290,7770415360,2064488800,1256452218,307340755,56743061,73523989,209408703,169474228]⟩,⟨[fg73r255,fg73r234,fg73r239,fg73r194,fg73r250,fg73r218,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,11899392960,7770415360,2368665290,7770415360,8257955200,2064488800,1256452218,307340755,56743061,73523989,209408703,169474228]⟩,⟨[fg73r255,fg73r200,fg73r192,fg73r241,fg73r218,fg73r194,fg73r106,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[3,7770415360,35698178880,20157348160,40314696320,7105995870,7770415360,6193466400,3769356654,922022265,170229183,220571967,628226109,-1434181156]⟩,⟨[fg73r255,fg73r218,fg73r209,fg73r234,fg73r68,fg73r194,fg73r242,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,16028370560,7770415360,4128977600,15540830720,2368665290,7770415360,2064488800,1256452218,307340755,56743061,73523989,209408703,169474228]⟩,⟨[fg73r255,fg73r175,fg73r234,fg73r210,fg73r194,fg73r243,fg73r218,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r244,fg73r240],[1,7770415360,4128977600,2064488800,2368665290,7770415360,23798785920,1256452218,307340755,56743061,73523989,209408703,4128977600,169474228]⟩,⟨[fg73r255,fg73r173,fg73r216,fg73r68,fg73r194,fg73r106,fg73r200,fg73r52,fg73r209,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,10078674080,2064488800,1820718880,2368665290,5949696480,5949696480,-11899392960,11899392960,1256452218,307340755,56743061,73523989,209408703,1201718628]⟩,⟨[fg73r255,fg73r246,fg73r234,fg73r194,fg73r68,fg73r216,fg73r218,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,7770415360,11899392960,2368665290,7770415360,2064488800,23798785920,1256452218,307340755,56743061,73523989,209408703,-1773129612]⟩,⟨[fg73r255,fg73r216,fg73r248,fg73r68,fg73r194,fg73r246,fg73r52,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,2064488800,11899392960,7770415360,2368665290,7770415360,23798785920,1256452218,307340755,56743061,73523989,209408703,-1773129612]⟩,⟨[fg73r255,fg73r224,fg73r209,fg73r249,fg73r194,fg73r68,fg73r250,fg73r216,fg73r175,fg73r225,fg73r226,fg73r237,fg73r223,fg73r240],[1,1256452218,8257955200,4128977600,2368665290,4128977600,7770415360,2064488800,3641437760,307340755,56743061,73523989,209408703,1201718628]⟩,⟨[fg73r255,fg73r175,fg73r209,fg73r249,fg73r194,fg73r68,fg73r250,fg73r216,fg73r204,fg73r225,fg73r226,fg73r237,fg73r251,fg73r252],[1,3641437760,8257955200,4128977600,2368665290,4128977600,7770415360,2064488800,1256452218,307340755,56743061,73523989,209408703,1201718628]⟩,⟨[fg73r256,fg73r199,fg73r212,fg73r202,fg73r194,fg73r220,fg73r59,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208],[1,-490580,618240,307520,160995,153760,307520,87924,24125,7748,6102,14654]⟩,⟨[fg73r256,fg73r199,fg73r212,fg73r202,fg73r194,fg73r220,fg73r59,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[1,-490580,618240,307520,160995,153760,307520,24125,7748,6102,14654,87924]⟩,⟨[fg73r256,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r227,fg73r228,fg73r229],[1,153760,307520,160995,618240,307520,87924,24125,7748,6102,14654,-122645]⟩]
private theorem fg73k12:WidePrice73.allOkay73 15 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r256,fg73r224,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r225,fg73r226,fg73r227,fg73r223,fg73r229],[1,87924,153760,307520,160995,618240,307520,24125,7748,6102,14654,-122645]⟩,⟨[fg73r256,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r230,fg73r223,fg73r231],[1,153760,307520,160995,618240,307520,87924,24125,7748,6102,14654,-122645]⟩,⟨[fg73r256,fg73r220,fg73r202,fg73r194,fg73r212,fg73r59,fg73r204,fg73r225,fg73r226,fg73r232,fg73r223,fg73r233],[1,153760,307520,160995,618240,307520,87924,24125,7748,6102,14654,122645]⟩,⟨[fg73r256,fg73r213,fg73r200,fg73r234,fg73r218,fg73r194,fg73r106,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r175,fg73r238],[1,153760,206080,513600,1027200,160995,206080,87924,24125,7748,6102,14654,412160,-37911]⟩,⟨[fg73r256,fg73r239,fg73r234,fg73r218,fg73r194,fg73r254,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,618240,925760,1851520,160995,618240,153760,87924,24125,7748,6102,14654,13609]⟩,⟨[fg73r256,fg73r234,fg73r239,fg73r194,fg73r250,fg73r218,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,925760,618240,160995,618240,615040,153760,87924,24125,7748,6102,14654,13609]⟩,⟨[fg73r256,fg73r200,fg73r192,fg73r241,fg73r218,fg73r194,fg73r106,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,206080,925760,513600,1027200,160995,206080,153760,87924,24125,7748,6102,14654,-37911]⟩,⟨[fg73r256,fg73r218,fg73r209,fg73r234,fg73r68,fg73r194,fg73r242,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,1233280,618240,307520,1236480,160995,618240,153760,87924,24125,7748,6102,14654,13609]⟩,⟨[fg73r256,fg73r175,fg73r234,fg73r210,fg73r194,fg73r243,fg73r218,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r244,fg73r240],[1,618240,307520,153760,160995,618240,1851520,87924,24125,7748,6102,14654,307520,13609]⟩,⟨[fg73r256,fg73r173,fg73r216,fg73r68,fg73r194,fg73r106,fg73r200,fg73r52,fg73r209,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,770400,153760,155360,160995,462880,462880,-925760,925760,87924,24125,7748,6102,14654,90489]⟩,⟨[fg73r256,fg73r216,fg73r248,fg73r68,fg73r194,fg73r246,fg73r52,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r238],[1,153760,925760,618240,160995,618240,1851520,87924,24125,7748,6102,14654,-140951]⟩,⟨[fg73r256,fg73r224,fg73r209,fg73r249,fg73r194,fg73r68,fg73r250,fg73r216,fg73r175,fg73r225,fg73r226,fg73r237,fg73r223,fg73r240],[1,87924,615040,307520,160995,307520,618240,153760,310720,24125,7748,6102,14654,90489]⟩,⟨[fg73r256,fg73r175,fg73r209,fg73r249,fg73r194,fg73r68,fg73r250,fg73r216,fg73r204,fg73r225,fg73r226,fg73r237,fg73r251,fg73r252],[1,310720,615040,307520,160995,307520,618240,153760,87924,24125,7748,6102,14654,90489]⟩]
private theorem fg73k13:WidePrice73.allOkay73 15 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r198,fg73r199,fg73r257,fg73r209,fg73r258,fg73r214,fg73r194,fg73r201,fg73r68,fg73r245,fg73r216,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r259],[1,-33268315952,18519414784,25078588928,46372370432,27852955648,5534756257,17812162048,56413164032,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,18519414784]⟩,⟨[fg73r198,fg73r200,fg73r260,fg73r209,fg73r199,fg73r194,fg73r201,fg73r212,fg73r261,fg73r220,fg73r59,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r202],[5,20586528768,54602447872,54602447872,22030999568,27673781285,68474281472,30837487616,27301223936,16397935360,33238313984,14577885000,3622841440,683648390,784996090,2429647500,39953009152]⟩,⟨[fg73r198,fg73r261,fg73r209,fg73r199,fg73r216,fg73r194,fg73r201,fg73r262,fg73r68,fg73r220,fg73r200,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r260],[7,78872907264,175550122496,170601288624,5960931072,38743293799,75538397184,17804307968,101627984384,16996178432,49146737152,20409039000,5071978016,957107746,1098994526,3401506500,175550122496]⟩,⟨[fg73r198,fg73r261,fg73r209,fg73r199,fg73r194,fg73r201,fg73r214,fg73r68,fg73r222,fg73r216,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r200,fg73r260],[3,46520037376,75235766784,85832200816,16604268771,34917071360,17804307968,66446103552,4161550080,14000311296,8746731000,2173704864,410189034,470997654,1457788500,18519414784,93040074752]⟩,⟨[fg73r198,fg73r261,fg73r209,fg73r199,fg73r194,fg73r201,fg73r68,fg73r132,fg73r212,fg73r222,fg73r216,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r260],[1,9333540864,18667081728,3918180560,5534756257,17812162048,3629286400,12107907584,18519414784,1387183360,4666770432,2915577000,724568288,136729678,156999218,485929500,18667081728]⟩,⟨[fg73r198,fg73r199,fg73r257,fg73r209,fg73r258,fg73r214,fg73r194,fg73r201,fg73r68,fg73r245,fg73r216,fg73r205,fg73r206,fg73r207,fg73r223,fg73r259,fg73r224],[1,-33268315952,18519414784,25078588928,46372370432,27852955648,5534756257,17812162048,56413164032,2774366720,3279587072,724568288,136729678,156999218,485929500,18519414784,2915577000]⟩,⟨[fg73r198,fg73r200,fg73r260,fg73r209,fg73r199,fg73r194,fg73r201,fg73r212,fg73r261,fg73r220,fg73r59,fg73r202,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[5,20586528768,54602447872,54602447872,22030999568,27673781285,68474281472,30837487616,27301223936,16397935360,33238313984,39953009152,3622841440,683648390,784996090,2429647500,14577885000]⟩,⟨[fg73r198,fg73r261,fg73r209,fg73r199,fg73r216,fg73r194,fg73r201,fg73r262,fg73r68,fg73r220,fg73r200,fg73r260,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[7,78872907264,175550122496,170601288624,5960931072,38743293799,75538397184,17804307968,101627984384,16996178432,49146737152,175550122496,5071978016,957107746,1098994526,3401506500,20409039000]⟩,⟨[fg73r198,fg73r261,fg73r209,fg73r199,fg73r194,fg73r201,fg73r214,fg73r68,fg73r222,fg73r216,fg73r260,fg73r205,fg73r206,fg73r207,fg73r223,fg73r200,fg73r224],[3,46520037376,75235766784,85832200816,16604268771,34917071360,17804307968,66446103552,4161550080,14000311296,93040074752,2173704864,410189034,470997654,1457788500,18519414784,8746731000]⟩,⟨[fg73r198,fg73r261,fg73r209,fg73r199,fg73r194,fg73r201,fg73r68,fg73r132,fg73r212,fg73r222,fg73r216,fg73r260,fg73r205,fg73r206,fg73r207,fg73r223,fg73r224],[1,9333540864,18667081728,3918180560,5534756257,17812162048,3629286400,12107907584,18519414784,1387183360,4666770432,18667081728,724568288,136729678,156999218,485929500,2915577000]⟩,⟨[fg73r198,fg73r209,fg73r68,fg73r200,fg73r260,fg73r194,fg73r201,fg73r261,fg73r218,fg73r235,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[3,75235766784,48641795584,18519414784,93040074752,16604268771,34917071360,46520037376,17804307968,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,20045057242]⟩,⟨[fg73r198,fg73r209,fg73r200,fg73r260,fg73r194,fg73r201,fg73r261,fg73r175,fg73r235,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r218,fg73r240],[3,26593971200,18519414784,93040074752,16604268771,34917071360,46520037376,48641795584,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,66446103552,20045057242]⟩,⟨[fg73r198,fg73r209,fg73r218,fg73r200,fg73r260,fg73r194,fg73r201,fg73r261,fg73r235,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r175,fg73r240],[3,26593971200,66446103552,18519414784,93040074752,16604268771,34917071360,46520037376,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,48641795584,20045057242]⟩,⟨[fg73r198,fg73r175,fg73r218,fg73r200,fg73r260,fg73r194,fg73r201,fg73r261,fg73r235,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r209,fg73r240],[3,48641795584,66446103552,18519414784,93040074752,16604268771,34917071360,46520037376,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,26593971200,20045057242]⟩,⟨[fg73r263,fg73r254,fg73r264,fg73r175,fg73r68,fg73r200,fg73r194,fg73r201,fg73r214,fg73r245,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[1,12859845784,11220063864,10040793600,21014116384,1886523000,5534756257,15925639048,45385452576,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,10429730080]⟩,⟨[fg73r263,fg73r200,fg73r268,fg73r175,fg73r68,fg73r214,fg73r194,fg73r201,fg73r264,fg73r245,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[3,18519414784,3214961446,30122380800,11602966016,84716974592,16604268771,34917071360,46520037376,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,57008881808]⟩,⟨[fg73r263,fg73r200,fg73r229,fg73r214,fg73r68,fg73r194,fg73r201,fg73r175,fg73r264,fg73r245,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r224],[3,18519414784,-1801968484,84716974592,11602966016,16604268771,34917071360,30122380800,46520037376,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,57008881808]⟩,⟨[fg73r263,fg73r271,fg73r229,fg73r218,fg73r214,fg73r175,fg73r272,fg73r273,fg73r201,fg73r200,fg73r235,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269],[3,16604268771,-1801968484,66446103552,26593971200,30122380800,46520037376,19426924173,34917071360,18519414784,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r264,fg73r175,fg73r68,fg73r194,fg73r201,fg73r224,fg73r214,fg73r245,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[3,18519414784,46520037376,30122380800,11602966016,16604268771,34917071360,57008881808,84716974592,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,3214961446]⟩,⟨[fg73r263,fg73r175,fg73r271,fg73r200,fg73r276,fg73r277,fg73r273,fg73r201,fg73r68,fg73r245,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[3,114839355392,16604268771,18519414784,84716974592,46520037376,19426924173,34917071360,58123003392,8323100160,9838761216,8746731000,2173704864,410189034,470997654,1457788500,3214961446]⟩,⟨[fg73r263,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r201,fg73r271,fg73r68,fg73r245,fg73r216,fg73r205,fg73r236,fg73r265,fg73r274,fg73r269,fg73r233],[1,18519414784,52931544576,60114438703,2857899473,6475641391,17812162048,5534756257,56413164032,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,4158222946]⟩,⟨[fg73r263,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r201,fg73r216,fg73r271,fg73r245,fg73r68,fg73r205,fg73r236,fg73r265,fg73r228,fg73r269,fg73r281],[1,18519414784,52931544576,60114438703,2857899473,6475641391,17812162048,3279587072,5534756257,2774366720,56413164032,2915577000,724568288,136729678,156999218,485929500,3687225292]⟩,⟨[fg73r263,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r201,fg73r245,fg73r271,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r282],[1,18519414784,52931544576,60114438703,2857899473,6475641391,17812162048,2774366720,5534756257,56413164032,3279587072,2915577000,724568288,136729678,156999218,485929500,3687225292]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r273,fg73r201,fg73r276,fg73r245,fg73r216,fg73r205,fg73r271,fg73r285,fg73r286,fg73r287,fg73r288],[3,18519414784,-7207873936,68319318016,58123003392,410189034,19426924173,34917071360,16397656576,8323100160,9838761216,8746731000,16604268771,1457788500,2173704864,46520037376,470997654]⟩,⟨[fg73r263,fg73r211,fg73r235,fg73r218,fg73r219,fg73r273,fg73r201,fg73r200,fg73r215,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r283,fg73r291],[1,10040793600,707252736,52876900352,14330542592,6475641391,17104909312,707252736,2067113984,3279587072,2915577000,136729678,5534756257,724568288,156999218,3063260880,485929500]⟩,⟨[fg73r263,fg73r215,fg73r283,fg73r175,fg73r210,fg73r273,fg73r201,fg73r245,fg73r214,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r292,fg73r293,fg73r291],[1,18519414784,3770513616,10040793600,3279587072,6475641391,17812162048,31334575104,24371336192,2915577000,136729678,5534756257,724568288,156999218,9333540864,59187530752,485929500]⟩,⟨[fg73r263,fg73r294,fg73r276,fg73r68,fg73r273,fg73r201,fg73r200,fg73r245,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r283,fg73r175,fg73r291],[3,46520037376,84716974592,58123003392,19426924173,34917071360,18519414784,8323100160,9838761216,8746731000,410189034,16604268771,2173704864,470997654,-7207873936,68319318016,1457788500]⟩,⟨[fg73r263,fg73r122,fg73r200,fg73r216,fg73r271,fg73r295,fg73r273,fg73r175,fg73r214,fg73r235,fg73r296,fg73r205,fg73r206,fg73r265,fg73r297,fg73r269,fg73r231],[1,47685441536,17812162048,3279587072,5534756257,27145702912,6475641391,10040793600,32142704640,2774366720,34917071360,2915577000,724568288,136729678,156999218,485929500,5218855732]⟩,⟨[fg73r253,fg73r209,fg73r68,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r218,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[3,2680320,2680320,577280,3051520,561675,577280,1525760,371200,474240,293436,75705,6312,15498,48906,659081]⟩,⟨[fg73r253,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r175,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r218,fg73r240],[3,577280,3051520,561675,577280,1525760,2680320,474240,293436,75705,6312,15498,48906,3051520,659081]⟩,⟨[fg73r253,fg73r175,fg73r218,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[3,2680320,3051520,577280,3051520,561675,577280,1525760,474240,293436,75705,6312,15498,48906,659081]⟩,⟨[fg73r298,fg73r254,fg73r264,fg73r276,fg73r68,fg73r200,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[1,415196,370188,1570768,1200580,54028,187225,54028,677328,158080,97812,25235,2104,5166,16302,342100]⟩]
private theorem fg73k14:WidePrice73.allOkay73 16 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r298,fg73r200,fg73r268,fg73r276,fg73r68,fg73r214,fg73r194,fg73r106,fg73r264,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[3,577280,103799,2680320,1525760,371200,561675,577280,1525760,474240,293436,75705,6312,15498,48906,1856692]⟩,⟨[fg73r298,fg73r200,fg73r229,fg73r214,fg73r68,fg73r194,fg73r106,fg73r276,fg73r264,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r224],[3,577280,-57305,371200,1525760,561675,577280,2680320,1525760,474240,293436,75705,6312,15498,48906,1856692]⟩,⟨[fg73r298,fg73r271,fg73r229,fg73r276,fg73r299,fg73r273,fg73r106,fg73r68,fg73r132,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r200],[3,561675,-57305,3051520,1525760,633153,577280,3051520,1154560,474240,293436,75705,6312,15498,48906,577280]⟩,⟨[fg73r298,fg73r200,fg73r276,fg73r279,fg73r280,fg73r106,fg73r271,fg73r68,fg73r194,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[3,577280,3051520,371200,1154560,577280,40268,3051520,521407,474240,293436,75705,6312,15498,48906,103799]⟩,⟨[fg73r298,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r271,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r274,fg73r269,fg73r233],[1,577280,1786880,788331,105109,211051,187225,2364160,158080,97812,25235,2104,5166,16302,130813]⟩,⟨[fg73r298,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r216,fg73r271,fg73r68,fg73r205,fg73r236,fg73r265,fg73r228,fg73r269,fg73r281],[1,577280,1786880,788331,105109,211051,158080,187225,2364160,97812,25235,2104,5166,16302,115315]⟩,⟨[fg73r298,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r271,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r282],[1,577280,1786880,788331,105109,211051,187225,2364160,158080,97812,25235,2104,5166,16302,115315]⟩,⟨[fg73r298,fg73r254,fg73r82,fg73r106,fg73r211,fg73r276,fg73r273,fg73r68,fg73r200,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r291],[1,229220,2820,116020,429360,1322800,211051,1322800,116020,158080,97812,2104,187225,25235,5166,16302]⟩,⟨[fg73r298,fg73r108,fg73r218,fg73r273,fg73r106,fg73r271,fg73r116,fg73r200,fg73r216,fg73r205,fg73r236,fg73r207,fg73r300,fg73r301,fg73r302],[3,2680320,3051520,633153,577280,561675,1525760,577280,474240,293436,75705,6312,15498,48906,-57305]⟩,⟨[fg73r298,fg73r132,fg73r68,fg73r116,fg73r303,fg73r273,fg73r218,fg73r271,fg73r216,fg73r205,fg73r236,fg73r207,fg73r300,fg73r301,fg73r302],[1,893440,577280,316160,577280,211051,1786880,187225,158080,97812,25235,2104,5166,16302,29005]⟩,⟨[fg73r255,fg73r209,fg73r68,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r218,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[3,35698178880,35698178880,7770415360,40314696320,7105995870,7770415360,20157348160,4616517440,6193466400,3769356654,922022265,170229183,220571967,628226109,8644492924]⟩,⟨[fg73r255,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r175,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r218,fg73r240],[3,7770415360,40314696320,7105995870,7770415360,20157348160,35698178880,6193466400,3769356654,922022265,170229183,220571967,628226109,40314696320,8644492924]⟩,⟨[fg73r255,fg73r175,fg73r218,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[3,35698178880,40314696320,7770415360,40314696320,7105995870,7770415360,20157348160,6193466400,3769356654,922022265,170229183,220571967,628226109,8644492924]⟩,⟨[fg73r304,fg73r254,fg73r264,fg73r175,fg73r68,fg73r200,fg73r194,fg73r106,fg73r214,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[1,5736724624,4806874512,3933524800,16280323760,677896912,2368665290,677896912,21087198272,2064488800,1256452218,307340755,56743061,73523989,209408703,4411310375]⟩,⟨[fg73r304,fg73r200,fg73r268,fg73r175,fg73r68,fg73r214,fg73r194,fg73r106,fg73r264,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[3,7770415360,1434181156,11800574400,20157348160,40314696320,7105995870,7770415360,20157348160,6193466400,3769356654,922022265,170229183,220571967,628226109,24707380373]⟩,⟨[fg73r304,fg73r200,fg73r229,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r264,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r224],[3,7770415360,-772465255,40314696320,20157348160,7105995870,7770415360,11800574400,20157348160,6193466400,3769356654,922022265,170229183,220571967,628226109,24707380373]⟩,⟨[fg73r304,fg73r305,fg73r229,fg73r306,fg73r271,fg73r273,fg73r214,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r307,fg73r272],[1,31569201280,390046195,3933524800,2368665290,2833773359,23798785920,2064488800,1256452218,307340755,56743061,73523989,209408703,7770415360,195452800]⟩,⟨[fg73r304,fg73r271,fg73r229,fg73r272,fg73r68,fg73r218,fg73r273,fg73r308,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r306],[1,2368665290,390046195,195452800,7770415360,23798785920,2833773359,7770415360,2064488800,1256452218,307340755,56743061,73523989,209408703,3933524800]⟩,⟨[fg73r304,fg73r271,fg73r229,fg73r216,fg73r132,fg73r273,fg73r106,fg73r218,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r200,fg73r299],[3,7105995870,-772465255,6193466400,8356773760,8501320077,7770415360,40314696320,3769356654,922022265,170229183,220571967,628226109,7770415360,20157348160]⟩,⟨[fg73r304,fg73r68,fg73r229,fg73r214,fg73r271,fg73r273,fg73r276,fg73r309,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r299],[1,31569201280,390046195,23603333120,2368665290,2833773359,195452800,7770415360,2064488800,1256452218,307340755,56743061,73523989,209408703,4128977600]⟩,⟨[fg73r304,fg73r200,fg73r264,fg73r175,fg73r68,fg73r194,fg73r106,fg73r224,fg73r214,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[3,7770415360,20157348160,11800574400,20157348160,7105995870,7770415360,24707380373,40314696320,6193466400,3769356654,922022265,170229183,220571967,628226109,1434181156]⟩,⟨[fg73r304,fg73r271,fg73r175,fg73r218,fg73r273,fg73r106,fg73r310,fg73r277,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[1,2368665290,1990920960,16028370560,2833773359,1942603840,1942603840,6071581440,2064488800,1256452218,307340755,56743061,73523989,209408703,801827692]⟩,⟨[fg73r304,fg73r175,fg73r271,fg73r276,fg73r200,fg73r273,fg73r106,fg73r311,fg73r68,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[3,31957922560,7105995870,40314696320,7770415360,8501320077,7770415360,20157348160,40314696320,6193466400,3769356654,922022265,170229183,220571967,628226109,1434181156]⟩,⟨[fg73r304,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r271,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r274,fg73r269,fg73r233],[1,7770415360,23798785920,26437106479,1295204241,2833773359,2368665290,31569201280,2064488800,1256452218,307340755,56743061,73523989,209408703,1773129612]⟩,⟨[fg73r304,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r216,fg73r271,fg73r68,fg73r205,fg73r236,fg73r265,fg73r228,fg73r269,fg73r281],[1,7770415360,23798785920,26437106479,1295204241,2833773359,2064488800,2368665290,31569201280,1256452218,307340755,56743061,73523989,209408703,1552557645]⟩,⟨[fg73r304,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r271,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r282],[1,7770415360,23798785920,26437106479,1295204241,2833773359,2368665290,31569201280,2064488800,1256452218,307340755,56743061,73523989,209408703,1552557645]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r273,fg73r106,fg73r276,fg73r216,fg73r205,fg73r271,fg73r285,fg73r286,fg73r287,fg73r288],[3,7770415360,-3089861020,31957922560,40314696320,170229183,8501320077,7770415360,8356773760,6193466400,3769356654,7105995870,628226109,922022265,20157348160,220571967]⟩,⟨[fg73r304,fg73r211,fg73r218,fg73r254,fg73r273,fg73r106,fg73r200,fg73r312,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r291],[1,3933524800,14046771640,3089861020,2833773359,1560184780,1560184780,1755637580,2064488800,1256452218,56743061,2368665290,307340755,73523989,209408703]⟩,⟨[fg73r304,fg73r294,fg73r276,fg73r68,fg73r273,fg73r106,fg73r200,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r283,fg73r175,fg73r291],[3,20157348160,40314696320,40314696320,8501320077,7770415360,7770415360,6193466400,3769356654,170229183,7105995870,922022265,220571967,-3089861020,31957922560,628226109]⟩,⟨[fg73r304,fg73r68,fg73r214,fg73r175,fg73r273,fg73r313,fg73r271,fg73r314,fg73r216,fg73r205,fg73r236,fg73r265,fg73r315,fg73r269,fg73r282],[3,14565751040,14565751040,8159136640,15784195597,1820718880,7105995870,14207651680,6193466400,3769356654,922022265,170229183,220571967,628226109,4657672935]⟩,⟨[fg73r304,fg73r316,fg73r175,fg73r214,fg73r68,fg73r273,fg73r313,fg73r271,fg73r314,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269],[3,4657672935,8159136640,14565751040,14565751040,15784195597,1820718880,7105995870,14207651680,6193466400,3769356654,922022265,170229183,220571967,628226109]⟩,⟨[fg73r256,fg73r209,fg73r68,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r218,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,925760,925760,206080,1027200,160995,206080,513600,101440,153760,87924,24125,7748,6102,14654,218889]⟩]
private theorem fg73k15:WidePrice73.allOkay73 16 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r256,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r175,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r218,fg73r240],[1,206080,1027200,160995,206080,513600,925760,153760,87924,24125,7748,6102,14654,1027200,218889]⟩,⟨[fg73r256,fg73r175,fg73r218,fg73r200,fg73r260,fg73r194,fg73r106,fg73r261,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r240],[1,925760,1027200,206080,1027200,160995,206080,513600,153760,87924,24125,7748,6102,14654,218889]⟩,⟨[fg73r317,fg73r254,fg73r264,fg73r175,fg73r68,fg73r200,fg73r194,fg73r106,fg73r214,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[1,454932,361956,925760,1271820,54436,160995,54436,1633776,153760,87924,24125,7748,6102,14654,329440]⟩,⟨[fg73r317,fg73r200,fg73r268,fg73r175,fg73r68,fg73r214,fg73r194,fg73r106,fg73r264,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[1,206080,37911,925760,513600,1027200,160995,206080,513600,153760,87924,24125,7748,6102,14654,632728]⟩,⟨[fg73r317,fg73r200,fg73r229,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r264,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r224],[1,206080,-19605,1027200,513600,160995,206080,925760,513600,153760,87924,24125,7748,6102,14654,632728]⟩,⟨[fg73r317,fg73r271,fg73r229,fg73r305,fg73r276,fg73r273,fg73r175,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r307,fg73r306],[1,160995,31915,2469760,1851520,233477,2469760,153760,87924,24125,7748,6102,14654,618240,307520]⟩,⟨[fg73r317,fg73r271,fg73r229,fg73r68,fg73r175,fg73r216,fg73r273,fg73r308,fg73r218,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r306],[1,160995,31915,618240,618240,153760,233477,618240,1851520,87924,24125,7748,6102,14654,307520]⟩,⟨[fg73r317,fg73r271,fg73r229,fg73r175,fg73r216,fg73r273,fg73r106,fg73r200,fg73r218,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r299],[1,160995,-19605,412160,153760,233477,206080,206080,1027200,87924,24125,7748,6102,14654,513600]⟩,⟨[fg73r317,fg73r68,fg73r229,fg73r214,fg73r271,fg73r273,fg73r175,fg73r309,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r299],[1,2469760,31915,1851520,160995,233477,618240,618240,153760,87924,24125,7748,6102,14654,307520]⟩,⟨[fg73r317,fg73r200,fg73r264,fg73r175,fg73r68,fg73r194,fg73r106,fg73r224,fg73r214,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[1,206080,513600,925760,513600,160995,206080,632728,1027200,153760,87924,24125,7748,6102,14654,37911]⟩,⟨[fg73r317,fg73r279,fg73r106,fg73r310,fg73r3,fg73r273,fg73r271,fg73r218,fg73r318,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[1,616640,309120,309120,618240,233477,160995,615040,618240,153760,87924,24125,7748,6102,14654,140951]⟩,⟨[fg73r317,fg73r175,fg73r218,fg73r278,fg73r279,fg73r305,fg73r273,fg73r271,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[1,618240,1851520,618240,307520,618240,233477,160995,153760,87924,24125,7748,6102,14654,140951]⟩,⟨[fg73r317,fg73r271,fg73r218,fg73r279,fg73r305,fg73r273,fg73r278,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r175,fg73r275],[1,160995,1851520,307520,618240,233477,618240,153760,87924,24125,7748,6102,14654,618240,140951]⟩,⟨[fg73r317,fg73r218,fg73r279,fg73r68,fg73r273,fg73r175,fg73r271,fg73r319,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r231],[1,1851520,307520,618240,233477,618240,160995,618240,153760,87924,24125,7748,6102,14654,13609]⟩,⟨[fg73r317,fg73r271,fg73r175,fg73r218,fg73r273,fg73r106,fg73r310,fg73r277,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[1,160995,771200,1233280,233477,154560,154560,462080,153760,87924,24125,7748,6102,14654,63671]⟩,⟨[fg73r317,fg73r175,fg73r271,fg73r276,fg73r320,fg73r273,fg73r311,fg73r68,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r231],[1,2469760,160995,1851520,618240,233477,307520,2469760,153760,87924,24125,7748,6102,14654,13609]⟩,⟨[fg73r317,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r271,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r274,fg73r269,fg73r233],[1,618240,1851520,2703237,74043,233477,160995,2469760,153760,87924,24125,7748,6102,14654,140951]⟩,⟨[fg73r317,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r216,fg73r271,fg73r68,fg73r205,fg73r236,fg73r265,fg73r228,fg73r269,fg73r281],[1,618240,1851520,2703237,74043,233477,153760,160995,2469760,87924,24125,7748,6102,14654,122645]⟩,⟨[fg73r317,fg73r278,fg73r276,fg73r175,fg73r279,fg73r280,fg73r271,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r282],[1,618240,1851520,2703237,74043,233477,160995,2469760,153760,87924,24125,7748,6102,14654,122645]⟩,⟨[fg73r317,fg73r211,fg73r122,fg73r3,fg73r283,fg73r273,fg73r106,fg73r200,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r321,fg73r291],[1,925760,621440,1236480,-490580,233477,618240,618240,153760,87924,7748,160995,24125,6102,1236480,14654]⟩,⟨[fg73r317,fg73r219,fg73r211,fg73r276,fg73r273,fg73r283,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r305,fg73r175,fg73r291],[1,618240,307520,1851520,233477,127660,153760,87924,7748,160995,24125,6102,2469760,2469760,14654]⟩,⟨[fg73r317,fg73r283,fg73r211,fg73r218,fg73r273,fg73r68,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r242,fg73r175,fg73r291],[1,127660,307520,1851520,233477,618240,153760,87924,7748,160995,24125,6102,618240,618240,14654]⟩,⟨[fg73r317,fg73r294,fg73r175,fg73r273,fg73r283,fg73r52,fg73r68,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r322,fg73r216,fg73r291],[1,307520,618240,233477,127660,1851520,618240,87924,7748,160995,24125,6102,618240,153760,14654]⟩,⟨[fg73r317,fg73r68,fg73r214,fg73r175,fg73r273,fg73r313,fg73r271,fg73r314,fg73r216,fg73r205,fg73r236,fg73r265,fg73r315,fg73r269,fg73r282],[3,1242880,1242880,2466560,1321871,155360,482985,1077920,461280,263772,72375,23244,18306,43962,367935]⟩,⟨[fg73r317,fg73r316,fg73r175,fg73r214,fg73r68,fg73r273,fg73r313,fg73r271,fg73r314,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269],[3,367935,2466560,1242880,1242880,1321871,155360,482985,1077920,461280,263772,72375,23244,18306,43962]⟩]
private theorem fg73k16:WidePrice73.allOkay73 16 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r198,fg73r257,fg73r199,fg73r323,fg73r218,fg73r194,fg73r201,fg73r324,fg73r209,fg73r222,fg73r216,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r212,fg73r221],[1,4239310592,-18988211760,4239310592,16347218176,5534756257,17812162048,4239310592,10798484736,1387183360,4666770432,2915577000,724568288,136729678,156999218,485929500,14280104192,17812162048]⟩,⟨[fg73r198,fg73r199,fg73r212,fg73r108,fg73r194,fg73r201,fg73r209,fg73r122,fg73r325,fg73r216,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208,fg73r326,fg73r327],[1,-14748901168,18519414784,20586528768,5534756257,17812162048,24371336192,5704254464,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,3279587072,3279587072]⟩,⟨[fg73r198,fg73r257,fg73r199,fg73r323,fg73r218,fg73r194,fg73r201,fg73r324,fg73r209,fg73r222,fg73r216,fg73r221,fg73r205,fg73r206,fg73r207,fg73r223,fg73r212,fg73r224],[1,4239310592,-18988211760,4239310592,16347218176,5534756257,17812162048,4239310592,10798484736,1387183360,4666770432,17812162048,724568288,136729678,156999218,485929500,14280104192,2915577000]⟩,⟨[fg73r198,fg73r199,fg73r212,fg73r108,fg73r194,fg73r201,fg73r209,fg73r122,fg73r325,fg73r216,fg73r327,fg73r205,fg73r206,fg73r207,fg73r223,fg73r326,fg73r224],[1,-14748901168,18519414784,20586528768,5534756257,17812162048,24371336192,5704254464,2774366720,3279587072,3279587072,724568288,136729678,156999218,485929500,3279587072,2915577000]⟩,⟨[fg73r198,fg73r218,fg73r175,fg73r241,fg73r324,fg73r194,fg73r201,fg73r257,fg73r68,fg73r235,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r323,fg73r238],[1,55705911296,25078588928,46372370432,18519414784,5534756257,17812162048,18519414784,3481619456,2774366720,3279587072,2915577000,724568288,136729678,156999218,485929500,18519414784,-8788076642]⟩,⟨[fg73r263,fg73r328,fg73r329,fg73r175,fg73r200,fg73r122,fg73r194,fg73r201,fg73r214,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[5,2395070486,46520037376,50203968000,46372370432,28816606208,27673781285,42688439808,75336643584,46520037376,16397935360,92892407808,14577885000,3622841440,683648390,784996090,2429647500,32988086512]⟩,⟨[fg73r263,fg73r200,fg73r328,fg73r175,fg73r214,fg73r122,fg73r194,fg73r201,fg73r330,fg73r329,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[5,46372370432,2395070486,50203968000,75336643584,28816606208,27673781285,42688439808,46520037376,46520037376,16397935360,92892407808,14577885000,3622841440,683648390,784996090,2429647500,32988086512]⟩,⟨[fg73r263,fg73r224,fg73r229,fg73r175,fg73r331,fg73r210,fg73r200,fg73r194,fg73r201,fg73r218,fg73r329,fg73r214,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r244],[5,32988086512,4750058756,50203968000,46520037376,16397935360,46372370432,27673781285,42688439808,17703431168,46520037376,75336643584,14577885000,3622841440,683648390,784996090,2429647500,46667704320]⟩,⟨[fg73r263,fg73r330,fg73r229,fg73r332,fg73r122,fg73r329,fg73r175,fg73r201,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r333],[5,46520037376,4750058756,-27673781285,28816606208,46520037376,50203968000,42688439808,46372370432,75336643584,16397935360,92892407808,14577885000,3622841440,683648390,784996090,2429647500,-60661867797]⟩,⟨[fg73r263,fg73r334,fg73r214,fg73r200,fg73r122,fg73r329,fg73r229,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r335],[15,27673781285,226009930752,139117111296,86449818624,139560112128,14250176268,128065319424,150611904000,139560112128,49193806080,278677223424,43733655000,10868524320,2050945170,2354988270,7288942500,-154311822106]⟩,⟨[fg73r263,fg73r229,fg73r214,fg73r200,fg73r122,fg73r336,fg73r329,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r337],[5,4750058756,75336643584,46372370432,28816606208,27673781285,46520037376,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,3622841440,683648390,784996090,2429647500,32988086512]⟩,⟨[fg73r263,fg73r68,fg73r229,fg73r214,fg73r338,fg73r271,fg73r200,fg73r201,fg73r276,fg73r329,fg73r245,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r299],[4,51594772292,-244077515,95409518282,-12951282782,22139025028,29009647306,42239000886,278070798,12951282782,11097466880,13118348288,11662308000,2898273152,546918712,627996872,1943718000,40441245198]⟩,⟨[fg73r263,fg73r330,fg73r229,fg73r271,fg73r175,fg73r122,fg73r329,fg73r201,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r339],[5,46520037376,4750058756,27673781285,50203968000,28816606208,46520037376,42688439808,46372370432,75336643584,16397935360,92892407808,14577885000,3622841440,683648390,784996090,2429647500,60661867797]⟩,⟨[fg73r263,fg73r279,fg73r329,fg73r218,fg73r175,fg73r280,fg73r310,fg73r201,fg73r278,fg73r271,fg73r330,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r275],[3,12055317875,2774366720,150416889344,14585443469,13878190733,3481619456,49954866688,44406133248,16604268771,2774366720,9838761216,8746731000,2173704864,410189034,470997654,1457788500,10733859110]⟩,⟨[fg73r263,fg73r333,fg73r200,fg73r52,fg73r214,fg73r332,fg73r175,fg73r338,fg73r201,fg73r329,fg73r245,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r231],[5,-60661867797,46372370432,3831597568,75336643584,-27673781285,50203968000,-46520037376,42688439808,46520037376,13871833600,16397935360,14577885000,3622841440,683648390,784996090,2429647500,2395070486]⟩,⟨[fg73r263,fg73r329,fg73r334,fg73r214,fg73r338,fg73r231,fg73r200,fg73r201,fg73r68,fg73r175,fg73r245,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r335],[15,139560112128,27673781285,237504723456,-139560112128,7185211458,139117111296,128065319424,11494792704,150611904000,41615500800,49193806080,43733655000,10868524320,2050945170,2354988270,7288942500,-154311822106]⟩,⟨[fg73r263,fg73r231,fg73r200,fg73r175,fg73r214,fg73r336,fg73r329,fg73r201,fg73r330,fg73r338,fg73r220,fg73r52,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r337],[5,2395070486,46372370432,50203968000,75336643584,27673781285,46520037376,42688439808,15555901440,-30964135936,16397935360,2147529728,14577885000,3622841440,683648390,784996090,2429647500,32988086512]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r341,fg73r342,fg73r343,fg73r301,fg73r344,fg73r224],[3,18519414784,-7207873936,84716974592,11602966016,23260018688,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,21086313824,410189034,470997654,1457788500,2173704864,57008881808]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r224,fg73r345,fg73r343,fg73r346,fg73r347,fg73r286],[3,18519414784,-7207873936,84716974592,11602966016,23260018688,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,57008881808,22849829654,470997654,1457788500,410189034,2173704864]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r224,fg73r343,fg73r286,fg73r341,fg73r340,fg73r285],[3,18519414784,-7207873936,84716974592,11602966016,410189034,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,57008881808,470997654,2173704864,23260018688,23260018688,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r341,fg73r340,fg73r291],[3,18519414784,-7207873936,84716974592,11602966016,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,410189034,57008881808,470997654,2173704864,23260018688,23260018688,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r341,fg73r286],[3,18519414784,-7207873936,84716974592,11602966016,23260018688,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,470997654,410189034,57008881808,1457788500,23260018688,2173704864]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r348,fg73r345,fg73r224,fg73r346,fg73r347,fg73r286],[3,18519414784,-7207873936,84716974592,11602966016,23260018688,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,470997654,22849829654,57008881808,1457788500,410189034,2173704864]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r348,fg73r224,fg73r286,fg73r345,fg73r340,fg73r285],[3,18519414784,-7207873936,84716974592,11602966016,410189034,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,470997654,57008881808,2173704864,23260018688,23260018688,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r345,fg73r340,fg73r291],[3,18519414784,-7207873936,84716974592,11602966016,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,410189034,470997654,57008881808,2173704864,23260018688,23260018688,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r301,fg73r341,fg73r288],[3,18519414784,-7207873936,84716974592,11602966016,410189034,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,57008881808,23260018688,2173704864,1457788500,23260018688,470997654]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r346,fg73r345,fg73r288],[3,18519414784,-7207873936,84716974592,11602966016,410189034,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,57008881808,23260018688,2173704864,1457788500,23260018688,470997654]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r288,fg73r349,fg73r340,fg73r291],[3,18519414784,-7207873936,84716974592,11602966016,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,410189034,57008881808,2173704864,470997654,23260018688,23260018688,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r341,fg73r288],[3,18519414784,-7207873936,84716974592,11602966016,23260018688,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,410189034,57008881808,2173704864,1457788500,23260018688,470997654]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r345,fg73r288],[3,18519414784,-7207873936,84716974592,11602966016,23260018688,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,410189034,57008881808,2173704864,1457788500,23260018688,470997654]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r201,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r349,fg73r288],[3,18519414784,-7207873936,84716974592,11602966016,23260018688,16604268771,34917071360,30122380800,8323100160,9838761216,8746731000,410189034,1457788500,2173704864,57008881808,23260018688,470997654]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r175,fg73r218,fg73r340,fg73r273,fg73r201,fg73r214,fg73r235,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r291],[3,18519414784,-7207873936,30122380800,19926066176,23260018688,19426924173,34917071360,73114008576,8323100160,9838761216,8746731000,410189034,16604268771,2173704864,470997654,23260018688,1457788500]⟩]
private theorem fg73k17:WidePrice73.allOkay73 17 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r263,fg73r200,fg73r175,fg73r218,fg73r283,fg73r273,fg73r201,fg73r214,fg73r235,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r340,fg73r291],[3,18519414784,30122380800,19926066176,-7207873936,19426924173,34917071360,73114008576,8323100160,9838761216,8746731000,410189034,16604268771,2173704864,470997654,23260018688,23260018688,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r340,fg73r273,fg73r201,fg73r68,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r291],[3,18519414784,-7207873936,84716974592,23260018688,19426924173,34917071360,11602966016,30122380800,8323100160,9838761216,8746731000,410189034,16604268771,2173704864,470997654,23260018688,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r214,fg73r283,fg73r273,fg73r201,fg73r68,fg73r175,fg73r245,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r340,fg73r291],[3,18519414784,84716974592,-7207873936,19426924173,34917071360,11602966016,30122380800,8323100160,9838761216,8746731000,410189034,16604268771,2173704864,470997654,23260018688,23260018688,1457788500]⟩,⟨[fg73r263,fg73r175,fg73r351,fg73r200,fg73r214,fg73r352,fg73r194,fg73r201,fg73r330,fg73r224,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r223,fg73r346,fg73r353],[5,21387361792,-46520037376,17555764224,75336643584,28816606208,27673781285,13871833600,17703431168,32988086512,16397935360,6442589184,14577885000,3622841440,683648390,784996090,2429647500,4750058756]⟩,⟨[fg73r263,fg73r201,fg73r351,fg73r200,fg73r214,fg73r352,fg73r194,fg73r175,fg73r285,fg73r330,fg73r220,fg73r59,fg73r205,fg73r206,fg73r342,fg73r354,fg73r224,fg73r355],[5,13871833600,-46520037376,17555764224,75336643584,28816606208,27673781285,21387361792,2429647500,17703431168,16397935360,6442589184,14577885000,3622841440,683648390,784996090,32988086512,4750058756]⟩,⟨[fg73r263,fg73r200,fg73r352,fg73r330,fg73r214,fg73r351,fg73r194,fg73r201,fg73r224,fg73r175,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r300,fg73r301,fg73r302],[5,17555764224,28816606208,17703431168,75336643584,-46520037376,27673781285,13871833600,32988086512,21387361792,16397935360,6442589184,14577885000,3622841440,683648390,784996090,2429647500,4750058756]⟩,⟨[fg73r263,fg73r330,fg73r214,fg73r314,fg73r356,fg73r273,fg73r201,fg73r175,fg73r271,fg73r351,fg73r210,fg73r218,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r357],[3,9333540864,54446926848,9333540864,18519414784,37798672013,53436486144,11602966016,16604268771,46224703488,9838761216,66003102720,8746731000,2173704864,410189034,470997654,1457788500,-11061675876]⟩,⟨[fg73r263,fg73r358,fg73r175,fg73r122,fg73r351,fg73r273,fg73r201,fg73r271,fg73r276,fg73r330,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r314,fg73r357],[3,11960240640,54089652224,33153145344,9185873920,37798672013,53436486144,16604268771,47887752704,2774366720,9838761216,8746731000,2173704864,410189034,470997654,1457788500,34412129792,-11061675876]⟩,⟨[fg73r263,fg73r271,fg73r359,fg73r356,fg73r273,fg73r201,fg73r175,fg73r360,fg73r218,fg73r222,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r351,fg73r357],[3,16604268771,14000311296,23186185216,37798672013,53436486144,95606741504,29556848640,196674582528,4161550080,14000311296,8746731000,2173704864,410189034,470997654,1457788500,55558244352,-11061675876]⟩,⟨[fg73r263,fg73r175,fg73r271,fg73r351,fg73r356,fg73r361,fg73r273,fg73r201,fg73r362,fg73r222,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,44048858624,16604268771,83558866944,37186496512,28000622592,37798672013,53436486144,22001034240,4161550080,14000311296,8746731000,2173704864,410189034,470997654,1457788500,145116699648,-11061675876]⟩,⟨[fg73r263,fg73r362,fg73r175,fg73r361,fg73r351,fg73r273,fg73r201,fg73r271,fg73r356,fg73r222,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,22001034240,44048858624,28000622592,83558866944,37798672013,53436486144,16604268771,37186496512,4161550080,14000311296,8746731000,2173704864,410189034,470997654,1457788500,145116699648,-11061675876]⟩,⟨[fg73r263,fg73r356,fg73r214,fg73r351,fg73r273,fg73r201,fg73r175,fg73r271,fg73r314,fg73r313,fg73r216,fg73r205,fg73r236,fg73r265,fg73r315,fg73r269,fg73r245,fg73r282],[3,8346495232,45113385984,25039485696,37798672013,53436486144,20936506880,16604268771,28420311936,419689344,9838761216,8746731000,2173704864,410189034,470997654,1457788500,8323100160,11061675876]⟩,⟨[fg73r263,fg73r316,fg73r175,fg73r356,fg73r351,fg73r273,fg73r201,fg73r313,fg73r271,fg73r314,fg73r214,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r245],[3,11061675876,20936506880,8346495232,25039485696,37798672013,53436486144,419689344,16604268771,28420311936,45113385984,9838761216,8746731000,2173704864,410189034,470997654,1457788500,8323100160]⟩,⟨[fg73r263,fg73r330,fg73r351,fg73r214,fg73r332,fg73r314,fg73r356,fg73r352,fg73r175,fg73r200,fg73r201,fg73r216,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r333],[3,2774366720,-18754079120,44080887296,-16604268771,7942268216,778924648,18316486344,11026969808,3806865408,12996648048,9838761216,8746731000,2173704864,410189034,470997654,1457788500,-21196932659]⟩,⟨[fg73r263,fg73r330,fg73r334,fg73r214,fg73r314,fg73r356,fg73r351,fg73r352,fg73r175,fg73r200,fg73r201,fg73r216,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r335],[3,2774366720,5534756257,44080887296,7942268216,778924648,-18754079120,18316486344,11026969808,3806865408,12996648048,9838761216,8746731000,2173704864,410189034,470997654,1457788500,-15662176402]⟩,⟨[fg73r263,fg73r330,fg73r351,fg73r214,fg73r314,fg73r336,fg73r356,fg73r352,fg73r175,fg73r200,fg73r201,fg73r216,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r337],[3,2774366720,-18754079120,44080887296,7942268216,16604268771,778924648,18316486344,11026969808,3806865408,12996648048,9838761216,8746731000,2173704864,410189034,470997654,1457788500,4592663888]⟩,⟨[fg73r253,fg73r218,fg73r175,fg73r241,fg73r324,fg73r194,fg73r257,fg73r68,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r323,fg73r238],[1,1786880,893440,1470720,577280,187225,577280,577280,158080,97812,25235,2104,5166,16302,577280,-275133]⟩,⟨[fg73r298,fg73r328,fg73r329,fg73r276,fg73r200,fg73r359,fg73r194,fg73r106,fg73r132,fg73r68,fg73r216,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[1,16259,305152,610304,294144,305152,187225,294144,283136,305152,158080,97812,25235,2104,5166,16302,212028]⟩,⟨[fg73r298,fg73r200,fg73r328,fg73r276,fg73r132,fg73r194,fg73r106,fg73r330,fg73r329,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[1,294144,16259,305152,588288,187225,294144,305152,305152,158080,599296,97812,25235,2104,5166,16302,212028]⟩,⟨[fg73r298,fg73r271,fg73r229,fg73r272,fg73r214,fg73r218,fg73r200,fg73r106,fg73r329,fg73r359,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r364],[12,2246700,-18169,14713810,1266306,9251366,2731222,2731222,1266306,1266306,1896960,1173744,302820,25248,61992,195624,10721280]⟩,⟨[fg73r298,fg73r68,fg73r229,fg73r332,fg73r359,fg73r329,fg73r276,fg73r106,fg73r200,fg73r132,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r333],[1,305152,31757,-187225,305152,305152,610304,294144,294144,283136,158080,97812,25235,2104,5166,16302,-399253]⟩,⟨[fg73r298,fg73r334,fg73r132,fg73r200,fg73r359,fg73r329,fg73r229,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r335],[3,187225,849408,882432,915456,915456,95271,882432,1830912,915456,474240,293436,75705,6312,15498,48906,-1010534]⟩,⟨[fg73r298,fg73r229,fg73r132,fg73r200,fg73r359,fg73r336,fg73r329,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r337],[1,31757,283136,294144,305152,187225,305152,294144,610304,305152,158080,97812,25235,2104,5166,16302,212028]⟩,⟨[fg73r298,fg73r68,fg73r229,fg73r271,fg73r276,fg73r359,fg73r329,fg73r106,fg73r200,fg73r132,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r339],[1,305152,31757,187225,610304,305152,305152,294144,294144,283136,158080,97812,25235,2104,5166,16302,399253]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r341,fg73r342,fg73r343,fg73r301,fg73r344,fg73r224],[3,577280,-229220,371200,1525760,762880,561675,577280,2680320,474240,293436,687175,6312,15498,48906,75705,1856692]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r224,fg73r345,fg73r343,fg73r346,fg73r347,fg73r286],[3,577280,-229220,371200,1525760,762880,561675,577280,2680320,474240,293436,1856692,756568,15498,48906,6312,75705]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r224,fg73r343,fg73r286,fg73r341,fg73r340,fg73r285],[3,577280,-229220,371200,1525760,6312,561675,577280,2680320,474240,293436,1856692,15498,75705,762880,762880,48906]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r341,fg73r340,fg73r291],[3,577280,-229220,371200,1525760,561675,577280,2680320,474240,293436,6312,1856692,15498,75705,762880,762880,48906]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r341,fg73r286],[3,577280,-229220,371200,1525760,762880,561675,577280,2680320,474240,293436,15498,6312,1856692,48906,762880,75705]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r348,fg73r345,fg73r224,fg73r346,fg73r347,fg73r286],[3,577280,-229220,371200,1525760,762880,561675,577280,2680320,474240,293436,15498,756568,1856692,48906,6312,75705]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r348,fg73r224,fg73r286,fg73r345,fg73r340,fg73r285],[3,577280,-229220,371200,1525760,6312,561675,577280,2680320,474240,293436,15498,1856692,75705,762880,762880,48906]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r345,fg73r340,fg73r291],[3,577280,-229220,371200,1525760,561675,577280,2680320,474240,293436,6312,15498,1856692,75705,762880,762880,48906]⟩]
private theorem fg73k18:WidePrice73.allOkay73 17 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r301,fg73r341,fg73r288],[3,577280,-229220,371200,1525760,6312,561675,577280,2680320,474240,293436,1856692,762880,75705,48906,762880,15498]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r346,fg73r345,fg73r288],[3,577280,-229220,371200,1525760,6312,561675,577280,2680320,474240,293436,1856692,762880,75705,48906,762880,15498]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r349,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r224,fg73r340,fg73r285,fg73r347,fg73r344,fg73r288],[3,577280,-229220,371200,1525760,680863,561675,577280,2680320,474240,293436,1856692,762880,48906,6312,75705,15498]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r341,fg73r288],[3,577280,-229220,371200,1525760,762880,561675,577280,2680320,474240,293436,6312,1856692,75705,48906,762880,15498]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r345,fg73r288],[3,577280,-229220,371200,1525760,762880,561675,577280,2680320,474240,293436,6312,1856692,75705,48906,762880,15498]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r276,fg73r216,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r349,fg73r288],[3,577280,-229220,371200,1525760,762880,561675,577280,2680320,474240,293436,6312,48906,75705,1856692,762880,15498]⟩,⟨[fg73r298,fg73r296,fg73r330,fg73r59,fg73r220,fg73r276,fg73r200,fg73r194,fg73r106,fg73r122,fg73r224,fg73r351,fg73r205,fg73r206,fg73r265,fg73r297,fg73r269,fg73r231],[1,490240,403200,893440,158080,893440,490240,187225,490240,1470720,408124,-403200,97812,25235,2104,5166,16302,129805]⟩,⟨[fg73r298,fg73r276,fg73r351,fg73r200,fg73r132,fg73r194,fg73r106,fg73r330,fg73r224,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r223,fg73r346,fg73r353],[1,305152,-305152,294144,588288,187225,294144,305152,212028,158080,599296,97812,25235,2104,5166,16302,31757]⟩,⟨[fg73r298,fg73r106,fg73r351,fg73r200,fg73r132,fg73r194,fg73r276,fg73r285,fg73r330,fg73r220,fg73r59,fg73r205,fg73r206,fg73r342,fg73r354,fg73r224,fg73r355],[1,294144,-305152,294144,588288,187225,305152,16302,305152,158080,599296,97812,25235,2104,5166,212028,31757]⟩,⟨[fg73r298,fg73r122,fg73r200,fg73r365,fg73r359,fg73r351,fg73r194,fg73r106,fg73r224,fg73r276,fg73r216,fg73r205,fg73r236,fg73r207,fg73r300,fg73r301,fg73r302],[1,1067520,490240,980480,893440,-893440,187225,490240,1388604,893440,158080,97812,25235,2104,5166,16302,129805]⟩,⟨[fg73r298,fg73r276,fg73r351,fg73r68,fg73r200,fg73r338,fg73r194,fg73r52,fg73r106,fg73r224,fg73r216,fg73r205,fg73r236,fg73r207,fg73r300,fg73r301,fg73r302],[1,893440,-305152,588288,294144,-305152,187225,-283136,294144,212028,158080,97812,25235,2104,5166,16302,31757]⟩,⟨[fg73r298,fg73r245,fg73r132,fg73r351,fg73r273,fg73r276,fg73r271,fg73r356,fg73r203,fg73r330,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r210,fg73r357],[1,1470720,980480,577280,385131,158080,187225,245120,814400,158080,97812,25235,2104,5166,16302,972480,-115315]⟩,⟨[fg73r298,fg73r132,fg73r314,fg73r356,fg73r273,fg73r276,fg73r271,fg73r351,fg73r213,fg73r68,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r357],[1,458240,316160,87040,385131,522240,187225,261120,158080,522240,97812,25235,2104,5166,16302,-115315]⟩,⟨[fg73r298,fg73r330,fg73r214,fg73r366,fg73r356,fg73r194,fg73r224,fg73r175,fg73r220,fg73r59,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r367,fg73r357],[3,4412160,948480,1731840,893440,561675,2378932,4302080,474240,12288000,293436,75705,6312,15498,48906,6144000,-345945]⟩,⟨[fg73r298,fg73r351,fg73r218,fg73r132,fg73r68,fg73r273,fg73r366,fg73r271,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r368,fg73r357],[1,288640,1786880,1209600,577280,788331,288640,187225,158080,97812,25235,2104,5166,16302,604800,-115315]⟩,⟨[fg73r298,fg73r351,fg73r314,fg73r52,fg73r68,fg73r273,fg73r276,fg73r271,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r338,fg73r357],[1,87040,490240,-1067520,980480,385131,893440,187225,158080,97812,25235,2104,5166,16302,87040,-115315]⟩,⟨[fg73r298,fg73r271,fg73r359,fg73r356,fg73r273,fg73r68,fg73r360,fg73r218,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r351,fg73r357],[1,187225,158080,245120,385131,600960,379520,2166400,158080,97812,25235,2104,5166,16302,577280,-115315]⟩,⟨[fg73r298,fg73r132,fg73r224,fg73r361,fg73r218,fg73r68,fg73r194,fg73r351,fg73r369,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r357],[1,1209600,234044,316160,1786880,577280,187225,-316160,1209600,158080,97812,25235,2104,5166,16302,187085]⟩,⟨[fg73r298,fg73r369,fg73r351,fg73r276,fg73r361,fg73r357,fg73r194,fg73r218,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r68,fg73r224],[1,1209600,-316160,1209600,316160,187085,187225,577280,158080,97812,25235,2104,5166,16302,1786880,234044]⟩,⟨[fg73r298,fg73r68,fg73r356,fg73r351,fg73r276,fg73r273,fg73r132,fg73r271,fg73r314,fg73r216,fg73r205,fg73r236,fg73r265,fg73r315,fg73r269,fg73r282],[1,522240,87040,261120,522240,385131,458240,187225,316160,158080,97812,25235,2104,5166,16302,115315]⟩,⟨[fg73r298,fg73r316,fg73r351,fg73r356,fg73r68,fg73r276,fg73r273,fg73r132,fg73r271,fg73r314,fg73r216,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269],[1,115315,261120,87040,522240,522240,385131,458240,187225,316160,158080,97812,25235,2104,5166,16302]⟩,⟨[fg73r298,fg73r68,fg73r351,fg73r132,fg73r332,fg73r359,fg73r356,fg73r106,fg73r276,fg73r200,fg73r216,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r333],[3,1772895,-343830,246025,-561675,820185,158785,691890,2593080,691890,474240,293436,75705,6312,15498,48906,-689647]⟩,⟨[fg73r298,fg73r68,fg73r334,fg73r132,fg73r359,fg73r356,fg73r351,fg73r106,fg73r276,fg73r200,fg73r216,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r335],[3,1772895,187225,246025,820185,158785,-343830,691890,2593080,691890,474240,293436,75705,6312,15498,48906,-502422]⟩,⟨[fg73r298,fg73r68,fg73r351,fg73r132,fg73r359,fg73r336,fg73r356,fg73r106,fg73r276,fg73r200,fg73r216,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r337],[3,1772895,-343830,246025,820185,561675,158785,691890,2593080,691890,474240,293436,75705,6312,15498,48906,127972]⟩,⟨[fg73r255,fg73r218,fg73r175,fg73r241,fg73r324,fg73r194,fg73r257,fg73r68,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r323,fg73r238],[1,23798785920,11899392960,19669808320,7770415360,2368665290,7770415360,7770415360,2064488800,1256452218,307340755,56743061,73523989,209408703,7770415360,-3715733452]⟩,⟨[fg73r304,fg73r328,fg73r329,fg73r175,fg73r200,fg73r194,fg73r106,fg73r214,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[1,193851220,4031469632,3933524800,3933961664,2368665290,3933961664,4031469632,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,2860500615]⟩,⟨[fg73r304,fg73r200,fg73r328,fg73r175,fg73r214,fg73r194,fg73r106,fg73r330,fg73r329,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[1,3933961664,193851220,3933524800,4031469632,2368665290,3933961664,4031469632,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,2860500615]⟩,⟨[fg73r304,fg73r330,fg73r229,fg73r332,fg73r329,fg73r175,fg73r106,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r333],[1,4031469632,414423187,-2368665290,4031469632,3933524800,3933961664,3933961664,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,-5229165905]⟩,⟨[fg73r304,fg73r334,fg73r214,fg73r200,fg73r329,fg73r229,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r335],[3,2368665290,12094408896,11801884992,12094408896,1243269561,11801884992,11800574400,12094408896,6193466400,23896293888,3769356654,922022265,170229183,220571967,628226109,-13318832425]⟩,⟨[fg73r304,fg73r229,fg73r214,fg73r200,fg73r336,fg73r329,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r337],[1,414423187,4031469632,3933961664,2368665290,4031469632,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,2860500615]⟩,⟨[fg73r304,fg73r330,fg73r229,fg73r271,fg73r175,fg73r329,fg73r106,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r339],[1,4031469632,414423187,2368665290,3933524800,4031469632,3933961664,3933961664,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,5229165905]⟩,⟨[fg73r304,fg73r329,fg73r218,fg73r279,fg73r276,fg73r310,fg73r200,fg73r106,fg73r271,fg73r275,fg73r216,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r359],[4,5667546718,48470838554,15445006566,5667546718,5956639352,4307550250,10264189602,9474661160,1960423647,8257955200,5025808872,1229363020,226972244,294095956,837634812,5667546718]⟩]
private theorem fg73k19:WidePrice73.allOkay73 17 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r304,fg73r333,fg73r200,fg73r330,fg73r332,fg73r214,fg73r106,fg73r175,fg73r329,fg73r220,fg73r59,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r231],[1,-5229165905,3933961664,4031469632,-2368665290,4031469632,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,193851220]⟩,⟨[fg73r304,fg73r329,fg73r334,fg73r214,fg73r231,fg73r200,fg73r106,fg73r330,fg73r175,fg73r220,fg73r59,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r335],[3,12094408896,2368665290,12094408896,581553660,11801884992,11801884992,12094408896,11800574400,6193466400,23896293888,3769356654,922022265,170229183,220571967,628226109,-13318832425]⟩,⟨[fg73r304,fg73r330,fg73r231,fg73r175,fg73r336,fg73r329,fg73r106,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r337],[1,4031469632,193851220,3933524800,2368665290,4031469632,3933961664,3933961664,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,2860500615]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r341,fg73r342,fg73r343,fg73r301,fg73r344,fg73r224],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,7105995870,7770415360,11800574400,6193466400,3769356654,9156651815,170229183,220571967,628226109,922022265,24707380373]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r345,fg73r343,fg73r346,fg73r347,fg73r286],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,7105995870,7770415360,11800574400,6193466400,3769356654,24707380373,9908444897,220571967,628226109,170229183,922022265]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r343,fg73r286,fg73r341,fg73r340,fg73r285],[3,7770415360,-3089861020,40314696320,20157348160,170229183,7105995870,7770415360,11800574400,6193466400,3769356654,24707380373,220571967,922022265,10078674080,10078674080,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r341,fg73r340,fg73r291],[3,7770415360,-3089861020,40314696320,20157348160,7105995870,7770415360,11800574400,6193466400,3769356654,170229183,24707380373,220571967,922022265,10078674080,10078674080,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r341,fg73r286],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,7105995870,7770415360,11800574400,6193466400,3769356654,220571967,170229183,24707380373,628226109,10078674080,922022265]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r348,fg73r345,fg73r224,fg73r346,fg73r347,fg73r286],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,7105995870,7770415360,11800574400,6193466400,3769356654,220571967,9908444897,24707380373,628226109,170229183,922022265]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r348,fg73r224,fg73r286,fg73r345,fg73r340,fg73r285],[3,7770415360,-3089861020,40314696320,20157348160,170229183,7105995870,7770415360,11800574400,6193466400,3769356654,220571967,24707380373,922022265,10078674080,10078674080,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r345,fg73r340,fg73r291],[3,7770415360,-3089861020,40314696320,20157348160,7105995870,7770415360,11800574400,6193466400,3769356654,170229183,220571967,24707380373,922022265,10078674080,10078674080,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r301,fg73r341,fg73r288],[3,7770415360,-3089861020,40314696320,20157348160,170229183,7105995870,7770415360,11800574400,6193466400,3769356654,24707380373,10078674080,922022265,628226109,10078674080,220571967]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r346,fg73r345,fg73r288],[3,7770415360,-3089861020,40314696320,20157348160,170229183,7105995870,7770415360,11800574400,6193466400,3769356654,24707380373,10078674080,922022265,628226109,10078674080,220571967]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r288,fg73r349,fg73r340,fg73r291],[3,7770415360,-3089861020,40314696320,20157348160,7105995870,7770415360,11800574400,6193466400,3769356654,170229183,24707380373,922022265,220571967,10078674080,10078674080,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r341,fg73r288],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,7105995870,7770415360,11800574400,6193466400,3769356654,170229183,24707380373,922022265,628226109,10078674080,220571967]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r345,fg73r288],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,7105995870,7770415360,11800574400,6193466400,3769356654,170229183,24707380373,922022265,628226109,10078674080,220571967]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r349,fg73r288],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,7105995870,7770415360,11800574400,6193466400,3769356654,170229183,628226109,922022265,24707380373,10078674080,220571967]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r273,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r291],[3,7770415360,-3089861020,40314696320,20157348160,10078674080,8501320077,7770415360,11800574400,6193466400,3769356654,170229183,7105995870,922022265,220571967,10078674080,628226109]⟩,⟨[fg73r304,fg73r200,fg73r214,fg73r283,fg73r273,fg73r106,fg73r68,fg73r175,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r340,fg73r291],[3,7770415360,40314696320,-3089861020,8501320077,7770415360,20157348160,11800574400,6193466400,3769356654,170229183,7105995870,922022265,220571967,10078674080,10078674080,628226109]⟩,⟨[fg73r304,fg73r175,fg73r351,fg73r200,fg73r214,fg73r194,fg73r106,fg73r330,fg73r224,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r223,fg73r346,fg73r353],[1,3933524800,-4031469632,3933961664,4031469632,2368665290,3933961664,4031469632,2860500615,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,414423187]⟩,⟨[fg73r304,fg73r106,fg73r351,fg73r200,fg73r214,fg73r194,fg73r175,fg73r285,fg73r330,fg73r220,fg73r59,fg73r205,fg73r206,fg73r342,fg73r354,fg73r224,fg73r355],[1,3933961664,-4031469632,3933961664,4031469632,2368665290,3933524800,209408703,4031469632,2064488800,7965431296,1256452218,307340755,56743061,73523989,2860500615,414423187]⟩,⟨[fg73r304,fg73r200,fg73r330,fg73r214,fg73r351,fg73r194,fg73r106,fg73r224,fg73r175,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r300,fg73r301,fg73r302],[1,3933961664,4031469632,4031469632,-4031469632,2368665290,3933961664,2860500615,3933524800,2064488800,7965431296,1256452218,307340755,56743061,73523989,209408703,414423187]⟩,⟨[fg73r304,fg73r330,fg73r214,fg73r314,fg73r356,fg73r273,fg73r175,fg73r271,fg73r351,fg73r210,fg73r218,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r357],[3,4128977600,4128977600,4128977600,7770415360,15784195597,4030159040,7105995870,19182268480,6193466400,46622492160,3769356654,922022265,170229183,220571967,628226109,-4657672935]⟩,⟨[fg73r304,fg73r214,fg73r218,fg73r175,fg73r356,fg73r351,fg73r273,fg73r271,fg73r359,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r357],[3,6193466400,65202891360,1965670240,9834904160,23311246080,15784195597,7105995870,6193466400,6193466400,3769356654,922022265,170229183,220571967,628226109,-4657672935]⟩,⟨[fg73r304,fg73r52,fg73r314,fg73r68,fg73r351,fg73r273,fg73r271,fg73r175,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r338,fg73r357],[3,-7282875520,19669808320,3641437760,3641437760,15784195597,7105995870,11800574400,6193466400,3769356654,922022265,170229183,220571967,628226109,3641437760,-4657672935]⟩,⟨[fg73r304,fg73r271,fg73r359,fg73r356,fg73r273,fg73r175,fg73r360,fg73r218,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r351,fg73r357],[3,7105995870,6193466400,9834904160,15784195597,11255869840,3096733200,74493090960,6193466400,3769356654,922022265,170229183,220571967,628226109,23311246080,-4657672935]⟩,⟨[fg73r304,fg73r68,fg73r271,fg73r351,fg73r356,fg73r361,fg73r273,fg73r362,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,5536270560,7105995870,35698178880,16028370560,12386932800,15784195597,13695407200,6193466400,3769356654,922022265,170229183,220571967,628226109,57700950560,-4657672935]⟩,⟨[fg73r304,fg73r362,fg73r68,fg73r361,fg73r351,fg73r273,fg73r271,fg73r356,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,13695407200,5536270560,12386932800,35698178880,15784195597,7105995870,16028370560,6193466400,3769356654,922022265,170229183,220571967,628226109,57700950560,-4657672935]⟩,⟨[fg73r304,fg73r330,fg73r351,fg73r214,fg73r332,fg73r314,fg73r106,fg73r175,fg73r200,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r333],[3,8779023400,-8779023400,8779023400,-7105995870,4144231870,9315345870,11800574400,9315345870,6193466400,13950137400,3769356654,922022265,170229183,220571967,628226109,-9056726723]⟩,⟨[fg73r304,fg73r330,fg73r334,fg73r214,fg73r314,fg73r351,fg73r106,fg73r175,fg73r200,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r335],[3,8779023400,2368665290,8779023400,4144231870,-8779023400,9315345870,11800574400,9315345870,6193466400,13950137400,3769356654,922022265,170229183,220571967,628226109,-6688061433]⟩,⟨[fg73r304,fg73r330,fg73r351,fg73r214,fg73r314,fg73r336,fg73r106,fg73r175,fg73r200,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r337],[3,8779023400,-8779023400,8779023400,4144231870,7105995870,9315345870,11800574400,9315345870,6193466400,13950137400,3769356654,922022265,170229183,220571967,628226109,1950730853]⟩,⟨[fg73r256,fg73r218,fg73r175,fg73r241,fg73r324,fg73r194,fg73r257,fg73r68,fg73r216,fg73r204,fg73r225,fg73r236,fg73r237,fg73r228,fg73r323,fg73r238],[1,1851520,925760,1544000,618240,160995,618240,618240,153760,87924,24125,7748,6102,14654,618240,-295511]⟩]
private theorem fg73k20:WidePrice73.allOkay73 17 fg73c20=true:=by decide +kernel
@[reducible] private noncomputable def fg73c21:List FQ.C:=[⟨[fg73r317,fg73r328,fg73r329,fg73r175,fg73r200,fg73r194,fg73r106,fg73r214,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r266,fg73r267,fg73r224],[1,13449,308160,925760,308800,160995,308800,308160,308160,153760,616960,87924,24125,7748,6102,14654,221848]⟩,⟨[fg73r317,fg73r200,fg73r328,fg73r175,fg73r214,fg73r194,fg73r106,fg73r330,fg73r329,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r266,fg73r269,fg73r224],[1,308800,13449,925760,308160,160995,308800,308160,308160,153760,616960,87924,24125,7748,6102,14654,221848]⟩,⟨[fg73r317,fg73r330,fg73r229,fg73r332,fg73r329,fg73r175,fg73r106,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r333],[1,308160,31755,-160995,308160,925760,308800,308800,308160,153760,616960,87924,24125,7748,6102,14654,-382843]⟩,⟨[fg73r317,fg73r334,fg73r214,fg73r200,fg73r329,fg73r229,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r335],[1,53665,308160,308800,308160,31755,308800,925760,308160,153760,616960,87924,24125,7748,6102,14654,-329178]⟩,⟨[fg73r317,fg73r229,fg73r214,fg73r200,fg73r336,fg73r329,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r270,fg73r269,fg73r337],[1,31755,308160,308800,160995,308160,308800,925760,308160,153760,616960,87924,24125,7748,6102,14654,221848]⟩,⟨[fg73r317,fg73r330,fg73r229,fg73r271,fg73r175,fg73r329,fg73r106,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r270,fg73r269,fg73r339],[1,308160,31755,160995,925760,308160,308800,308800,308160,153760,616960,87924,24125,7748,6102,14654,382843]⟩,⟨[fg73r317,fg73r333,fg73r200,fg73r330,fg73r332,fg73r214,fg73r106,fg73r175,fg73r329,fg73r220,fg73r59,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r231],[1,-382843,308800,308160,-160995,308160,308800,925760,308160,153760,616960,87924,24125,7748,6102,14654,13449]⟩,⟨[fg73r317,fg73r329,fg73r334,fg73r214,fg73r231,fg73r200,fg73r106,fg73r330,fg73r175,fg73r220,fg73r59,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r335],[1,308160,53665,308160,13449,308800,308800,308160,925760,153760,616960,87924,24125,7748,6102,14654,-329178]⟩,⟨[fg73r317,fg73r330,fg73r231,fg73r175,fg73r336,fg73r329,fg73r106,fg73r200,fg73r214,fg73r220,fg73r59,fg73r205,fg73r206,fg73r265,fg73r274,fg73r269,fg73r337],[1,308160,13449,925760,160995,308160,308800,308800,308160,153760,616960,87924,24125,7748,6102,14654,221848]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r341,fg73r342,fg73r343,fg73r301,fg73r344,fg73r224],[1,206080,-78420,1027200,513600,256800,160995,206080,925760,153760,87924,232675,7748,6102,14654,24125,632728]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r345,fg73r343,fg73r346,fg73r347,fg73r286],[1,206080,-78420,1027200,513600,256800,160995,206080,925760,153760,87924,632728,249052,6102,14654,7748,24125]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r343,fg73r286,fg73r341,fg73r340,fg73r285],[1,206080,-78420,1027200,513600,7748,160995,206080,925760,153760,87924,632728,6102,24125,256800,256800,14654]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r341,fg73r340,fg73r291],[1,206080,-78420,1027200,513600,160995,206080,925760,153760,87924,7748,632728,6102,24125,256800,256800,14654]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r341,fg73r286],[1,206080,-78420,1027200,513600,256800,160995,206080,925760,153760,87924,6102,7748,632728,14654,256800,24125]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r348,fg73r345,fg73r224,fg73r346,fg73r347,fg73r286],[1,206080,-78420,1027200,513600,256800,160995,206080,925760,153760,87924,6102,249052,632728,14654,7748,24125]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r348,fg73r224,fg73r286,fg73r345,fg73r340,fg73r285],[1,206080,-78420,1027200,513600,7748,160995,206080,925760,153760,87924,6102,632728,24125,256800,256800,14654]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r345,fg73r340,fg73r291],[1,206080,-78420,1027200,513600,160995,206080,925760,153760,87924,7748,6102,632728,24125,256800,256800,14654]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r301,fg73r341,fg73r288],[1,206080,-78420,1027200,513600,7748,160995,206080,925760,153760,87924,632728,256800,24125,14654,256800,6102]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r284,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r340,fg73r286,fg73r346,fg73r345,fg73r288],[1,206080,-78420,1027200,513600,7748,160995,206080,925760,153760,87924,632728,256800,24125,14654,256800,6102]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r349,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r224,fg73r340,fg73r285,fg73r347,fg73r344,fg73r288],[1,206080,-78420,1027200,513600,224927,160995,206080,925760,153760,87924,632728,256800,14654,7748,24125,6102]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r288,fg73r349,fg73r340,fg73r291],[1,206080,-78420,1027200,513600,160995,206080,925760,153760,87924,7748,632728,24125,6102,256800,256800,14654]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r341,fg73r288],[1,206080,-78420,1027200,513600,256800,160995,206080,925760,153760,87924,7748,632728,24125,14654,256800,6102]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r345,fg73r288],[1,206080,-78420,1027200,513600,256800,160995,206080,925760,153760,87924,7748,632728,24125,14654,256800,6102]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r194,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r349,fg73r288],[1,206080,-78420,1027200,513600,256800,160995,206080,925760,153760,87924,7748,14654,24125,632728,256800,6102]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r273,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r291],[1,206080,-78420,1027200,513600,256800,233477,206080,925760,153760,87924,7748,160995,24125,6102,256800,14654]⟩,⟨[fg73r317,fg73r200,fg73r214,fg73r218,fg73r283,fg73r273,fg73r106,fg73r175,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r340,fg73r291],[1,206080,513600,513600,-78420,233477,206080,925760,153760,87924,7748,160995,24125,6102,256800,256800,14654]⟩,⟨[fg73r317,fg73r200,fg73r214,fg73r283,fg73r273,fg73r106,fg73r68,fg73r175,fg73r216,fg73r205,fg73r289,fg73r271,fg73r290,fg73r288,fg73r350,fg73r340,fg73r291],[1,206080,1027200,-78420,233477,206080,513600,925760,153760,87924,7748,160995,24125,6102,256800,256800,14654]⟩,⟨[fg73r317,fg73r175,fg73r351,fg73r200,fg73r214,fg73r194,fg73r106,fg73r330,fg73r224,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r223,fg73r346,fg73r353],[1,925760,-308160,308800,308160,160995,308800,308160,221848,153760,616960,87924,24125,7748,6102,14654,31755]⟩,⟨[fg73r317,fg73r106,fg73r351,fg73r200,fg73r214,fg73r194,fg73r175,fg73r285,fg73r330,fg73r220,fg73r59,fg73r205,fg73r206,fg73r342,fg73r354,fg73r224,fg73r355],[1,308800,-308160,308800,308160,160995,925760,14654,308160,153760,616960,87924,24125,7748,6102,221848,31755]⟩,⟨[fg73r317,fg73r200,fg73r330,fg73r214,fg73r351,fg73r194,fg73r106,fg73r224,fg73r175,fg73r220,fg73r59,fg73r205,fg73r236,fg73r207,fg73r300,fg73r301,fg73r302],[1,308800,308160,308160,-308160,160995,308800,221848,925760,153760,616960,87924,24125,7748,6102,14654,31755]⟩,⟨[fg73r317,fg73r330,fg73r214,fg73r314,fg73r356,fg73r273,fg73r175,fg73r271,fg73r351,fg73r210,fg73r218,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r357],[3,307520,307520,307520,618240,1321871,2159040,482985,1547200,461280,3709440,263772,72375,23244,18306,43962,-367935]⟩,⟨[fg73r317,fg73r214,fg73r218,fg73r359,fg73r356,fg73r351,fg73r273,fg73r271,fg73r175,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r357],[3,461280,5093280,461280,772000,1854720,1321871,482985,2005280,461280,263772,72375,23244,18306,43962,-367935]⟩]
private theorem fg73k21:WidePrice73.allOkay73 17 fg73c21=true:=by decide +kernel
@[reducible] private noncomputable def fg73c22:List FQ.C:=[⟨[fg73r317,fg73r52,fg73r314,fg73r68,fg73r351,fg73r273,fg73r271,fg73r175,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r338,fg73r357],[3,-621440,1544000,310720,310720,1321871,482985,2777280,461280,263772,72375,23244,18306,43962,310720,-367935]⟩,⟨[fg73r317,fg73r271,fg73r359,fg73r356,fg73r273,fg73r175,fg73r360,fg73r218,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r351,fg73r357],[3,482985,461280,772000,1321871,2697200,230640,5785200,461280,263772,72375,23244,18306,43962,1854720,-367935]⟩,⟨[fg73r317,fg73r175,fg73r271,fg73r351,fg73r356,fg73r361,fg73r273,fg73r362,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,1230080,482985,2777280,1233280,922560,1321871,1236480,461280,263772,72375,23244,18306,43962,4318080,-367935]⟩,⟨[fg73r317,fg73r362,fg73r175,fg73r361,fg73r351,fg73r273,fg73r271,fg73r356,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,1236480,1230080,922560,2777280,1321871,482985,1233280,461280,263772,72375,23244,18306,43962,4318080,-367935]⟩,⟨[fg73r317,fg73r330,fg73r351,fg73r214,fg73r332,fg73r314,fg73r106,fg73r175,fg73r200,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r333],[1,223480,-223480,223480,-160995,105850,245290,925760,245290,153760,362920,87924,24125,7748,6102,14654,-213483]⟩,⟨[fg73r317,fg73r330,fg73r334,fg73r214,fg73r314,fg73r351,fg73r106,fg73r175,fg73r200,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r335],[1,223480,53665,223480,105850,-223480,245290,925760,245290,153760,362920,87924,24125,7748,6102,14654,-159818]⟩,⟨[fg73r317,fg73r330,fg73r351,fg73r214,fg73r314,fg73r336,fg73r106,fg73r175,fg73r200,fg73r220,fg73r59,fg73r205,fg73r236,fg73r265,fg73r354,fg73r363,fg73r337],[1,223480,-223480,223480,105850,160995,245290,925760,245290,153760,362920,87924,24125,7748,6102,14654,52488]⟩]
private theorem fg73k22:WidePrice73.allOkay73 17 fg73c22=true:=by decide +kernel
@[reducible] private noncomputable def fg73c23:List FQ.C:=[⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r371,fg73r342,fg73r343,fg73r301,fg73r372,fg73r224],[5,19000235024,75336643584,46372370432,28816606208,11630009344,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,8007167904,683648390,784996090,2429647500,3622841440,32988086512]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r373,fg73r343,fg73r346,fg73r374,fg73r286],[5,19000235024,75336643584,46372370432,28816606208,11630009344,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,32988086512,10946360954,784996090,2429647500,683648390,3622841440]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r349,fg73r194,fg73r201,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r343,fg73r347,fg73r344,fg73r285],[5,19000235024,75336643584,46372370432,28816606208,7323519514,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,32988086512,11630009344,784996090,683648390,3622841440,2429647500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r122,fg73r284,fg73r194,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r343,fg73r286,fg73r371,fg73r330,fg73r285],[5,46372370432,19000235024,75336643584,28816606208,683648390,27673781285,42688439808,50203968000,16397935360,92892407808,14577885000,32988086512,11630009344,784996090,3622841440,11630009344,46520037376,2429647500]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r211,fg73r271,fg73r343,fg73r374,fg73r372,fg73r291],[3,-317490208,33484354928,21964606648,17719688388,2583893898,1244227011,31471879496,18547991132,10335575592,9838761216,3006104184,8746731000,11574389668,15360041760,470997654,410189034,2173704864,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r371,fg73r330,fg73r291],[5,46372370432,19000235024,75336643584,28816606208,11630009344,27673781285,42688439808,50203968000,16397935360,92892407808,14577885000,683648390,32988086512,784996090,3622841440,11630009344,46520037376,2429647500]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r371,fg73r286],[5,19000235024,75336643584,46372370432,28816606208,11630009344,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,784996090,683648390,32988086512,2429647500,11630009344,3622841440]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r373,fg73r224,fg73r346,fg73r374,fg73r286],[5,19000235024,75336643584,46372370432,28816606208,11630009344,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,784996090,10946360954,32988086512,2429647500,683648390,3622841440]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r349,fg73r194,fg73r201,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r348,fg73r376,fg73r224,fg73r347,fg73r344,fg73r285],[5,19000235024,75336643584,46372370432,28816606208,7323519514,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,784996090,11630009344,32988086512,683648390,3622841440,2429647500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r122,fg73r284,fg73r194,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r348,fg73r370,fg73r224,fg73r286,fg73r373,fg73r330,fg73r285],[5,46372370432,19000235024,75336643584,28816606208,683648390,27673781285,42688439808,50203968000,16397935360,92892407808,14577885000,784996090,11630009344,32988086512,3622841440,11630009344,46520037376,2429647500]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r211,fg73r348,fg73r271,fg73r374,fg73r372,fg73r291],[3,-317490208,33484354928,21964606648,17719688388,2583893898,1244227011,31471879496,18547991132,10335575592,9838761216,3006104184,8746731000,11574389668,470997654,15360041760,410189034,2173704864,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r373,fg73r330,fg73r291],[5,46372370432,19000235024,75336643584,28816606208,11630009344,27673781285,42688439808,50203968000,16397935360,92892407808,14577885000,683648390,784996090,32988086512,3622841440,11630009344,46520037376,2429647500]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r284,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r286,fg73r301,fg73r371,fg73r288],[5,19000235024,75336643584,46372370432,28816606208,683648390,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,32988086512,11630009344,3622841440,2429647500,11630009344,784996090]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r284,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r286,fg73r346,fg73r373,fg73r288],[5,19000235024,75336643584,46372370432,28816606208,683648390,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,32988086512,11630009344,3622841440,2429647500,11630009344,784996090]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r349,fg73r194,fg73r201,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r285,fg73r347,fg73r344,fg73r288],[5,19000235024,75336643584,46372370432,28816606208,7323519514,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,32988086512,11630009344,2429647500,683648390,3622841440,784996090]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r122,fg73r349,fg73r194,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r285,fg73r347,fg73r344,fg73r375,fg73r288],[5,46372370432,19000235024,75336643584,28816606208,7323519514,27673781285,42688439808,50203968000,16397935360,92892407808,14577885000,32988086512,11630009344,2429647500,683648390,3622841440,46520037376,784996090]⟩,⟨[fg73r263,fg73r283,fg73r377,fg73r175,fg73r349,fg73r194,fg73r122,fg73r372,fg73r222,fg73r216,fg73r205,fg73r224,fg73r378,fg73r285,fg73r374,fg73r200,fg73r340,fg73r214,fg73r288],[1,-14041648432,34917071360,10040793600,12711553490,5534756257,74831144448,724568288,1387183360,4666770432,2915577000,42281008176,861297966,485929500,136729678,17812162048,12711553490,59288407552,156999218]⟩,⟨[fg73r263,fg73r379,fg73r283,fg73r175,fg73r344,fg73r380,fg73r194,fg73r201,fg73r381,fg73r222,fg73r216,fg73r205,fg73r224,fg73r340,fg73r285,fg73r347,fg73r214,fg73r378,fg73r288],[1,18519414784,3770513616,59894783488,724568288,28732467410,5534756257,17812162048,49853989888,1387183360,4666770432,2915577000,106364663856,861297966,485929500,136729678,55705911296,28732467410,156999218]⟩,⟨[fg73r263,fg73r283,fg73r175,fg73r344,fg73r380,fg73r194,fg73r122,fg73r200,fg73r214,fg73r377,fg73r205,fg73r224,fg73r340,fg73r285,fg73r347,fg73r244,fg73r378,fg73r216,fg73r288],[1,-14041648432,10040793600,724568288,12711553490,5534756257,74831144448,17812162048,59288407552,34917071360,2915577000,42281008176,861297966,485929500,136729678,2774366720,12711553490,3279587072,156999218]⟩,⟨[fg73r263,fg73r283,fg73r175,fg73r381,fg73r214,fg73r349,fg73r194,fg73r201,fg73r379,fg73r372,fg73r210,fg73r205,fg73r224,fg73r378,fg73r285,fg73r374,fg73r340,fg73r244,fg73r288],[1,3770513616,59894783488,49853989888,55705911296,28732467410,5534756257,17812162048,18519414784,724568288,3279587072,2915577000,106364663856,861297966,485929500,136729678,28732467410,9333540864,156999218]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r211,fg73r271,fg73r374,fg73r288,fg73r372,fg73r291],[3,-317490208,33484354928,21964606648,17719688388,2583893898,1244227011,31471879496,18547991132,10335575592,9838761216,3006104184,8746731000,11574389668,15360041760,410189034,470997654,2173704864,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r288,fg73r380,fg73r330,fg73r291],[5,46372370432,19000235024,75336643584,28816606208,11630009344,27673781285,42688439808,50203968000,16397935360,92892407808,14577885000,683648390,32988086512,3622841440,784996090,11630009344,46520037376,2429647500]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r371,fg73r288],[5,19000235024,75336643584,46372370432,28816606208,11630009344,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,683648390,32988086512,3622841440,2429647500,11630009344,784996090]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r373,fg73r288],[5,19000235024,75336643584,46372370432,28816606208,11630009344,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,683648390,32988086512,3622841440,2429647500,11630009344,784996090]⟩,⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r194,fg73r201,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r380,fg73r288],[5,19000235024,75336643584,46372370432,28816606208,11630009344,27673781285,42688439808,50203968000,46520037376,16397935360,92892407808,14577885000,683648390,2429647500,3622841440,32988086512,11630009344,784996090]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r312,fg73r370,fg73r194,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r211,fg73r271,fg73r374,fg73r288,fg73r372,fg73r330,fg73r291],[3,21964606648,-317490208,33484354928,17719688388,2583893898,1244227011,31471879496,18547991132,9838761216,3006104184,8746731000,11574389668,15360041760,410189034,470997654,2173704864,10335575592,1457788500]⟩,⟨[fg73r263,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r175,fg73r201,fg73r271,fg73r245,fg73r216,fg73r205,fg73r382,fg73r383,fg73r347,fg73r350,fg73r344,fg73r378,fg73r339],[3,18519414784,-7207873936,84716974592,11602966016,21847025726,30122380800,34917071360,16604268771,8323100160,9838761216,8746731000,470997654,1457788500,410189034,16347554828,2173704864,1412992962,8222931267]⟩,⟨[fg73r263,fg73r200,fg73r384,fg73r214,fg73r383,fg73r283,fg73r201,fg73r175,fg73r211,fg73r216,fg73r205,fg73r385,fg73r332,fg73r312,fg73r347,fg73r382,fg73r378,fg73r245,fg73r339],[3,18519414784,2173704864,29419957124,1457788500,-7207873936,34917071360,14076838082,16045542718,9838761216,8746731000,3325766034,-16604268771,27648508734,410189034,470997654,1412992962,8323100160,8222931267]⟩,⟨[fg73r263,fg73r200,fg73r384,fg73r175,fg73r218,fg73r334,fg73r383,fg73r201,fg73r214,fg73r235,fg73r216,fg73r205,fg73r385,fg73r283,fg73r386,fg73r347,fg73r382,fg73r378,fg73r335],[3,18519414784,2173704864,30122380800,19926066176,5534756257,1457788500,34917071360,73114008576,8323100160,9838761216,8746731000,3325766034,-7207873936,21847025726,410189034,470997654,23260018688,-2688175010]⟩,⟨[fg73r263,fg73r384,fg73r211,fg73r235,fg73r218,fg73r385,fg73r387,fg73r201,fg73r200,fg73r219,fg73r215,fg73r216,fg73r205,fg73r388,fg73r334,fg73r374,fg73r389,fg73r283,fg73r335],[3,2173704864,30122380800,2121758208,158630701056,1412992962,1457788500,51314727936,2121758208,42991627776,6201341952,9838761216,8746731000,3325766034,5534756257,410189034,470997654,9189782640,-2688175010]⟩,⟨[fg73r263,fg73r200,fg73r384,fg73r175,fg73r210,fg73r334,fg73r383,fg73r201,fg73r245,fg73r214,fg73r205,fg73r385,fg73r283,fg73r386,fg73r347,fg73r382,fg73r378,fg73r122,fg73r335],[3,18519414784,2173704864,30122380800,9838761216,5534756257,1457788500,34917071360,28000622592,73114008576,8746731000,3325766034,-7207873936,21847025726,410189034,470997654,23260018688,8074556416,-2688175010]⟩,⟨[fg73r263,fg73r293,fg73r384,fg73r175,fg73r215,fg73r210,fg73r385,fg73r387,fg73r201,fg73r245,fg73r276,fg73r390,fg73r205,fg73r388,fg73r334,fg73r374,fg73r389,fg73r283,fg73r335],[3,121561347072,2173704864,103236389376,55558244352,9838761216,1412992962,1457788500,53436486144,94003725312,73114008576,28000622592,8746731000,3325766034,5534756257,410189034,470997654,11311540848,-2688175010]⟩]
private theorem fg73k23:WidePrice73.allOkay73 18 fg73c23=true:=by decide +kernel
@[reducible] private noncomputable def fg73c24:List FQ.C:=[⟨[fg73r263,fg73r200,fg73r384,fg73r214,fg73r334,fg73r383,fg73r201,fg73r68,fg73r175,fg73r245,fg73r216,fg73r205,fg73r385,fg73r283,fg73r386,fg73r347,fg73r382,fg73r378,fg73r335],[3,18519414784,2173704864,84716974592,5534756257,1457788500,34917071360,11602966016,30122380800,8323100160,9838761216,8746731000,3325766034,-7207873936,21847025726,410189034,470997654,23260018688,-2688175010]⟩,⟨[fg73r263,fg73r384,fg73r294,fg73r276,fg73r68,fg73r385,fg73r387,fg73r201,fg73r200,fg73r245,fg73r216,fg73r205,fg73r388,fg73r283,fg73r334,fg73r374,fg73r389,fg73r175,fg73r335],[3,2173704864,46520037376,84716974592,58123003392,1412992962,1457788500,34917071360,18519414784,8323100160,9838761216,8746731000,3325766034,-7207873936,5534756257,410189034,470997654,68319318016,-2688175010]⟩,⟨[fg73r263,fg73r200,fg73r384,fg73r214,fg73r336,fg73r383,fg73r201,fg73r175,fg73r211,fg73r216,fg73r205,fg73r385,fg73r283,fg73r312,fg73r347,fg73r382,fg73r378,fg73r245,fg73r271],[3,18519414784,2173704864,29419957124,8222931267,1457788500,34917071360,14076838082,16045542718,9838761216,8746731000,3325766034,-7207873936,27648508734,410189034,470997654,1412992962,8323100160,8381337504]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r371,fg73r342,fg73r343,fg73r301,fg73r372,fg73r224],[1,127028,283136,294144,305152,76288,187225,294144,610304,305152,158080,97812,51053,2104,5166,16302,25235,212028]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r224,fg73r373,fg73r343,fg73r346,fg73r374,fg73r286],[1,127028,283136,294144,305152,76288,187225,294144,610304,305152,158080,97812,212028,74184,5166,16302,2104,25235]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r380,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r224,fg73r370,fg73r343,fg73r374,fg73r372,fg73r285],[1,127028,283136,294144,305152,48949,187225,294144,610304,305152,158080,97812,212028,76288,5166,2104,25235,16302]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r132,fg73r284,fg73r194,fg73r106,fg73r68,fg73r276,fg73r220,fg73r359,fg73r205,fg73r224,fg73r370,fg73r343,fg73r286,fg73r371,fg73r330,fg73r285],[3,882432,381084,1165568,6312,561675,882432,599296,1514752,474240,599296,293436,636084,228864,15498,75705,228864,316160,48906]⟩,⟨[fg73r298,fg73r254,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r82,fg73r271,fg73r343,fg73r374,fg73r372,fg73r291],[1,10508,8064,225376,109356,27339,7661,225376,885376,776020,158080,97812,322824,179564,5166,2104,25235,16302]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r132,fg73r370,fg73r194,fg73r106,fg73r68,fg73r276,fg73r220,fg73r359,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r371,fg73r330,fg73r291],[3,882432,381084,1165568,228864,561675,882432,599296,1514752,474240,599296,293436,6312,636084,15498,75705,228864,316160,48906]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r371,fg73r286],[1,127028,283136,294144,305152,76288,187225,294144,610304,305152,158080,97812,5166,2104,212028,16302,76288,25235]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r348,fg73r373,fg73r224,fg73r346,fg73r374,fg73r286],[1,127028,283136,294144,305152,76288,187225,294144,610304,305152,158080,97812,5166,74184,212028,16302,2104,25235]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r380,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r348,fg73r370,fg73r224,fg73r374,fg73r372,fg73r285],[1,127028,283136,294144,305152,48949,187225,294144,610304,305152,158080,97812,5166,76288,212028,2104,25235,16302]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r132,fg73r284,fg73r194,fg73r106,fg73r68,fg73r276,fg73r220,fg73r359,fg73r205,fg73r348,fg73r370,fg73r224,fg73r286,fg73r373,fg73r330,fg73r285],[3,882432,381084,1165568,6312,561675,882432,599296,1514752,474240,599296,293436,15498,228864,636084,75705,228864,316160,48906]⟩,⟨[fg73r298,fg73r254,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r82,fg73r348,fg73r271,fg73r374,fg73r372,fg73r291],[1,10508,8064,225376,109356,27339,7661,225376,885376,776020,158080,97812,322824,5166,179564,2104,25235,16302]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r132,fg73r370,fg73r194,fg73r106,fg73r68,fg73r276,fg73r220,fg73r359,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r373,fg73r330,fg73r291],[3,882432,381084,1165568,228864,561675,882432,599296,1514752,474240,599296,293436,6312,15498,636084,75705,228864,316160,48906]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r284,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r224,fg73r370,fg73r286,fg73r301,fg73r371,fg73r288],[1,127028,283136,294144,305152,2104,187225,294144,610304,305152,158080,97812,212028,76288,25235,16302,76288,5166]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r284,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r224,fg73r370,fg73r286,fg73r346,fg73r373,fg73r288],[1,127028,283136,294144,305152,2104,187225,294144,610304,305152,158080,97812,212028,76288,25235,16302,76288,5166]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r380,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r224,fg73r370,fg73r285,fg73r374,fg73r372,fg73r288],[1,127028,283136,294144,305152,48949,187225,294144,610304,305152,158080,97812,212028,76288,16302,2104,25235,5166]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r371,fg73r288],[1,127028,283136,294144,305152,76288,187225,294144,610304,305152,158080,97812,2104,212028,25235,16302,76288,5166]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r373,fg73r288],[1,127028,283136,294144,305152,76288,187225,294144,610304,305152,158080,97812,2104,212028,25235,16302,76288,5166]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r194,fg73r106,fg73r276,fg73r68,fg73r216,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r380,fg73r288],[1,127028,283136,294144,305152,76288,187225,294144,610304,305152,158080,97812,2104,16302,25235,212028,76288,5166]⟩,⟨[fg73r298,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r276,fg73r106,fg73r271,fg73r216,fg73r205,fg73r382,fg73r383,fg73r347,fg73r350,fg73r344,fg73r378,fg73r339],[3,577280,-229220,371200,1525760,716386,2680320,577280,561675,474240,293436,15498,48906,6312,536557,75705,46494,272139]⟩,⟨[fg73r298,fg73r200,fg73r384,fg73r68,fg73r383,fg73r283,fg73r106,fg73r391,fg73r276,fg73r216,fg73r205,fg73r385,fg73r332,fg73r312,fg73r347,fg73r382,fg73r378,fg73r339],[15,392056,378525,12936660,244530,-1146100,392056,1247172,13401600,2371200,1467180,520620,-2808375,5916688,31560,77490,232470,1360695]⟩,⟨[fg73r298,fg73r200,fg73r384,fg73r68,fg73r334,fg73r383,fg73r106,fg73r391,fg73r276,fg73r216,fg73r205,fg73r385,fg73r283,fg73r312,fg73r347,fg73r382,fg73r378,fg73r335],[15,392056,378525,12936660,936125,244530,392056,1247172,13401600,2371200,1467180,520620,-1146100,5916688,31560,77490,232470,-424570]⟩,⟨[fg73r298,fg73r200,fg73r384,fg73r68,fg73r336,fg73r383,fg73r106,fg73r391,fg73r276,fg73r216,fg73r205,fg73r385,fg73r283,fg73r312,fg73r347,fg73r382,fg73r378,fg73r271],[15,392056,378525,12936660,1360695,244530,392056,1247172,13401600,2371200,1467180,520620,-1146100,5916688,31560,77490,232470,1447680]⟩,⟨[fg73r298,fg73r175,fg73r271,fg73r392,fg73r356,fg73r393,fg73r273,fg73r394,fg73r351,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,316160,561675,474240,2364160,4886400,4412993,474240,6618240,474240,293436,75705,6312,15498,48906,5360640,-1567545]⟩,⟨[fg73r298,fg73r175,fg73r393,fg73r356,fg73r351,fg73r273,fg73r271,fg73r392,fg73r394,fg73r216,fg73r205,fg73r206,fg73r265,fg73r228,fg73r269,fg73r276,fg73r357],[3,316160,4886400,2364160,6618240,4412993,561675,474240,474240,474240,293436,75705,6312,15498,48906,5360640,-1567545]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r371,fg73r342,fg73r343,fg73r301,fg73r372,fg73r224],[1,1657692748,4031469632,3933961664,1007867408,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,700526653,56743061,73523989,209408703,307340755,2860500615]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r373,fg73r343,fg73r346,fg73r374,fg73r286],[1,1657692748,4031469632,3933961664,1007867408,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,2860500615,951124347,73523989,209408703,56743061,307340755]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r349,fg73r194,fg73r106,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r343,fg73r347,fg73r344,fg73r285],[1,1657692748,4031469632,3933961664,643783592,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,2860500615,1007867408,73523989,56743061,307340755,209408703]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r284,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r343,fg73r286,fg73r371,fg73r330,fg73r285],[1,3933961664,1657692748,4031469632,56743061,2368665290,3933961664,3933524800,2064488800,7965431296,1256452218,2860500615,1007867408,73523989,307340755,1007867408,4031469632,209408703]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r271,fg73r343,fg73r374,fg73r372,fg73r291],[3,-177190492,4369005792,9226750624,12875671840,1092251448,236691507,9226750624,11800574400,4369005792,6193466400,720084576,3769356654,6869304363,220571967,170229183,922022265,628226109]⟩]
private theorem fg73k24:WidePrice73.allOkay73 18 fg73c24=true:=by decide +kernel
@[reducible] private noncomputable def fg73c25:List FQ.C:=[⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r371,fg73r330,fg73r291],[1,3933961664,1657692748,4031469632,1007867408,2368665290,3933961664,3933524800,2064488800,7965431296,1256452218,56743061,2860500615,73523989,307340755,1007867408,4031469632,209408703]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r371,fg73r286],[1,1657692748,4031469632,3933961664,1007867408,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,73523989,56743061,2860500615,209408703,1007867408,307340755]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r373,fg73r224,fg73r346,fg73r374,fg73r286],[1,1657692748,4031469632,3933961664,1007867408,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,73523989,951124347,2860500615,209408703,56743061,307340755]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r349,fg73r194,fg73r106,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r348,fg73r376,fg73r224,fg73r347,fg73r344,fg73r285],[1,1657692748,4031469632,3933961664,643783592,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,73523989,1007867408,2860500615,56743061,307340755,209408703]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r284,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r348,fg73r370,fg73r224,fg73r286,fg73r373,fg73r330,fg73r285],[1,3933961664,1657692748,4031469632,56743061,2368665290,3933961664,3933524800,2064488800,7965431296,1256452218,73523989,1007867408,2860500615,307340755,1007867408,4031469632,209408703]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r271,fg73r374,fg73r372,fg73r291],[3,-177190492,4369005792,9226750624,12875671840,1092251448,236691507,9226750624,11800574400,4369005792,6193466400,720084576,3769356654,220571967,6869304363,170229183,922022265,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r373,fg73r330,fg73r291],[1,3933961664,1657692748,4031469632,1007867408,2368665290,3933961664,3933524800,2064488800,7965431296,1256452218,56743061,73523989,2860500615,307340755,1007867408,4031469632,209408703]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r284,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r286,fg73r301,fg73r371,fg73r288],[1,1657692748,4031469632,3933961664,56743061,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,2860500615,1007867408,307340755,209408703,1007867408,73523989]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r284,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r286,fg73r346,fg73r373,fg73r288],[1,1657692748,4031469632,3933961664,56743061,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,2860500615,1007867408,307340755,209408703,1007867408,73523989]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r349,fg73r194,fg73r106,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r285,fg73r347,fg73r344,fg73r288],[1,1657692748,4031469632,3933961664,643783592,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,2860500615,1007867408,209408703,56743061,307340755,73523989]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r349,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r285,fg73r347,fg73r344,fg73r375,fg73r288],[1,3933961664,1657692748,4031469632,643783592,2368665290,3933961664,3933524800,2064488800,7965431296,1256452218,2860500615,1007867408,209408703,56743061,307340755,4031469632,73523989]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r175,fg73r344,fg73r380,fg73r194,fg73r106,fg73r381,fg73r216,fg73r205,fg73r224,fg73r340,fg73r285,fg73r347,fg73r214,fg73r378,fg73r288],[3,7770415360,-3089861020,31957922560,922022265,19065096712,7105995870,7770415360,20157348160,6193466400,3769356654,65022076693,1092251448,628226109,170229183,40314696320,19065096712,220571967]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r271,fg73r374,fg73r288,fg73r372,fg73r291],[3,-177190492,4369005792,9226750624,12875671840,1092251448,236691507,9226750624,11800574400,4369005792,6193466400,720084576,3769356654,6869304363,170229183,220571967,922022265,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r288,fg73r380,fg73r330,fg73r291],[1,3933961664,1657692748,4031469632,1007867408,2368665290,3933961664,3933524800,2064488800,7965431296,1256452218,56743061,2860500615,307340755,73523989,1007867408,4031469632,209408703]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r371,fg73r288],[1,1657692748,4031469632,3933961664,1007867408,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,56743061,2860500615,307340755,209408703,1007867408,73523989]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r373,fg73r288],[1,1657692748,4031469632,3933961664,1007867408,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,56743061,2860500615,307340755,209408703,1007867408,73523989]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r380,fg73r288],[1,1657692748,4031469632,3933961664,1007867408,2368665290,3933961664,3933524800,4031469632,2064488800,7965431296,1256452218,56743061,209408703,307340755,2860500615,1007867408,73523989]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r312,fg73r271,fg73r374,fg73r288,fg73r372,fg73r330,fg73r291],[3,9226750624,-177190492,4369005792,1092251448,236691507,9226750624,11800574400,6193466400,720084576,3769356654,12875671840,6869304363,170229183,220571967,922022265,4369005792,628226109]⟩,⟨[fg73r304,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r175,fg73r106,fg73r271,fg73r216,fg73r205,fg73r382,fg73r383,fg73r347,fg73r350,fg73r344,fg73r378,fg73r339],[3,7770415360,-3089861020,40314696320,20157348160,9416958179,11800574400,7770415360,7105995870,6193466400,3769356654,220571967,628226109,170229183,7068254513,922022265,661715901,3540358191]⟩,⟨[fg73r304,fg73r200,fg73r384,fg73r214,fg73r68,fg73r383,fg73r283,fg73r106,fg73r175,fg73r216,fg73r205,fg73r385,fg73r332,fg73r312,fg73r347,fg73r382,fg73r378,fg73r339],[3,7770415360,922022265,2646863604,1323431802,628226109,-3089861020,7770415360,11800574400,6193466400,3769356654,1426681401,-7105995870,18833916358,170229183,220571967,661715901,3540358191]⟩,⟨[fg73r304,fg73r200,fg73r384,fg73r214,fg73r68,fg73r334,fg73r383,fg73r106,fg73r175,fg73r216,fg73r205,fg73r385,fg73r283,fg73r386,fg73r347,fg73r382,fg73r378,fg73r335],[3,7770415360,922022265,40314696320,20157348160,2368665290,628226109,7770415360,11800574400,6193466400,3769356654,1426681401,-3089861020,9416958179,170229183,220571967,10078674080,-1171692901]⟩,⟨[fg73r304,fg73r384,fg73r211,fg73r218,fg73r385,fg73r387,fg73r106,fg73r200,fg73r312,fg73r216,fg73r205,fg73r388,fg73r334,fg73r374,fg73r389,fg73r254,fg73r335],[3,922022265,11800574400,42140314920,661715901,628226109,4680554340,4680554340,5266912740,6193466400,3769356654,1426681401,2368665290,170229183,220571967,9269583060,-1171692901]⟩,⟨[fg73r304,fg73r384,fg73r294,fg73r276,fg73r68,fg73r385,fg73r387,fg73r106,fg73r200,fg73r216,fg73r205,fg73r388,fg73r283,fg73r334,fg73r374,fg73r389,fg73r175,fg73r335],[3,922022265,20157348160,40314696320,40314696320,661715901,628226109,7770415360,7770415360,6193466400,3769356654,1426681401,-3089861020,2368665290,170229183,220571967,31957922560,-1171692901]⟩,⟨[fg73r304,fg73r200,fg73r384,fg73r214,fg73r68,fg73r336,fg73r383,fg73r106,fg73r175,fg73r216,fg73r205,fg73r385,fg73r283,fg73r312,fg73r347,fg73r382,fg73r378,fg73r271],[3,7770415360,922022265,2646863604,1323431802,3540358191,628226109,7770415360,11800574400,6193466400,3769356654,1426681401,-3089861020,18833916358,170229183,220571967,661715901,3565637679]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r371,fg73r342,fg73r343,fg73r301,fg73r372,fg73r224],[1,127020,308160,308800,77040,160995,308800,925760,308160,153760,616960,87924,52915,7748,6102,14654,24125,221848]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r373,fg73r343,fg73r346,fg73r374,fg73r286],[1,127020,308160,308800,77040,160995,308800,925760,308160,153760,616960,87924,221848,69292,6102,14654,7748,24125]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r349,fg73r194,fg73r106,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r343,fg73r347,fg73r344,fg73r285],[1,127020,308160,308800,45167,160995,308800,925760,308160,153760,616960,87924,221848,77040,6102,7748,24125,14654]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r284,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r343,fg73r286,fg73r371,fg73r330,fg73r285],[1,308800,127020,308160,7748,160995,308800,925760,153760,616960,87924,221848,77040,6102,24125,77040,308160,14654]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r271,fg73r343,fg73r374,fg73r372,fg73r291],[3,19724,382476,745732,903340,95619,64521,745732,2777280,382476,461280,224868,263772,418464,18306,23244,72375,43962]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r343,fg73r290,fg73r371,fg73r330,fg73r291],[1,308800,127020,308160,77040,160995,308800,925760,153760,616960,87924,7748,221848,6102,24125,77040,308160,14654]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r207,fg73r224,fg73r301,fg73r371,fg73r286],[1,127020,308160,308800,77040,160995,308800,925760,308160,153760,616960,87924,6102,7748,221848,14654,77040,24125]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r373,fg73r224,fg73r346,fg73r374,fg73r286],[1,127020,308160,308800,77040,160995,308800,925760,308160,153760,616960,87924,6102,69292,221848,14654,7748,24125]⟩]
private theorem fg73k25:WidePrice73.allOkay73 18 fg73c25=true:=by decide +kernel
@[reducible] private noncomputable def fg73c26:List FQ.C:=[⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r349,fg73r194,fg73r106,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r348,fg73r376,fg73r224,fg73r347,fg73r344,fg73r285],[1,127020,308160,308800,45167,160995,308800,925760,308160,153760,616960,87924,6102,77040,221848,7748,24125,14654]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r284,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r348,fg73r370,fg73r224,fg73r286,fg73r373,fg73r330,fg73r285],[1,308800,127020,308160,7748,160995,308800,925760,153760,616960,87924,6102,77040,221848,24125,77040,308160,14654]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r348,fg73r271,fg73r374,fg73r372,fg73r291],[3,19724,382476,745732,903340,95619,64521,745732,2777280,382476,461280,224868,263772,18306,418464,23244,72375,43962]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r348,fg73r224,fg73r290,fg73r373,fg73r330,fg73r291],[1,308800,127020,308160,77040,160995,308800,925760,153760,616960,87924,7748,6102,221848,24125,77040,308160,14654]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r284,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r286,fg73r301,fg73r371,fg73r288],[1,127020,308160,308800,7748,160995,308800,925760,308160,153760,616960,87924,221848,77040,24125,14654,77040,6102]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r284,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r224,fg73r370,fg73r286,fg73r346,fg73r373,fg73r288],[1,127020,308160,308800,7748,160995,308800,925760,308160,153760,616960,87924,221848,77040,24125,14654,77040,6102]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r349,fg73r194,fg73r106,fg73r175,fg73r375,fg73r220,fg73r59,fg73r205,fg73r224,fg73r376,fg73r285,fg73r347,fg73r344,fg73r288],[1,127020,308160,308800,45167,160995,308800,925760,308160,153760,616960,87924,221848,77040,14654,7748,24125,6102]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r271,fg73r374,fg73r288,fg73r372,fg73r291],[3,19724,382476,745732,903340,95619,64521,745732,2777280,382476,461280,224868,263772,418464,23244,18306,72375,43962]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r288,fg73r380,fg73r330,fg73r291],[1,308800,127020,308160,77040,160995,308800,925760,153760,616960,87924,7748,221848,24125,6102,77040,308160,14654]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r301,fg73r371,fg73r288],[1,127020,308160,308800,77040,160995,308800,925760,308160,153760,616960,87924,7748,221848,24125,14654,77040,6102]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r224,fg73r290,fg73r346,fg73r373,fg73r288],[1,127020,308160,308800,77040,160995,308800,925760,308160,153760,616960,87924,7748,221848,24125,14654,77040,6102]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r194,fg73r106,fg73r175,fg73r330,fg73r220,fg73r59,fg73r205,fg73r289,fg73r285,fg73r290,fg73r224,fg73r380,fg73r288],[1,127020,308160,308800,77040,160995,308800,925760,308160,153760,616960,87924,7748,14654,24125,221848,77040,6102]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r370,fg73r194,fg73r106,fg73r175,fg73r220,fg73r59,fg73r205,fg73r312,fg73r271,fg73r374,fg73r288,fg73r372,fg73r330,fg73r291],[3,745732,19724,382476,95619,64521,745732,2777280,461280,224868,263772,903340,418464,23244,18306,72375,382476,43962]⟩,⟨[fg73r317,fg73r200,fg73r283,fg73r214,fg73r68,fg73r340,fg73r175,fg73r106,fg73r271,fg73r216,fg73r205,fg73r382,fg73r383,fg73r347,fg73r350,fg73r344,fg73r378,fg73r339],[1,206080,-78420,1027200,513600,238494,925760,206080,160995,153760,87924,6102,14654,7748,177313,24125,18306,84471]⟩,⟨[fg73r317,fg73r200,fg73r384,fg73r214,fg73r68,fg73r383,fg73r283,fg73r106,fg73r175,fg73r216,fg73r205,fg73r385,fg73r332,fg73r312,fg73r347,fg73r382,fg73r378,fg73r339],[1,206080,24125,73224,36612,14654,-78420,206080,925760,153760,87924,37056,-160995,476988,7748,6102,18306,84471]⟩,⟨[fg73r317,fg73r200,fg73r384,fg73r214,fg73r68,fg73r334,fg73r383,fg73r106,fg73r175,fg73r216,fg73r205,fg73r385,fg73r283,fg73r386,fg73r347,fg73r382,fg73r378,fg73r335],[1,206080,24125,1027200,513600,53665,14654,206080,925760,153760,87924,37056,-78420,238494,7748,6102,256800,-30806]⟩,⟨[fg73r317,fg73r384,fg73r211,fg73r122,fg73r3,fg73r385,fg73r387,fg73r106,fg73r200,fg73r321,fg73r216,fg73r205,fg73r388,fg73r334,fg73r374,fg73r389,fg73r283,fg73r335],[1,24125,925760,621440,1236480,18306,14654,618240,618240,1236480,153760,87924,37056,53665,7748,6102,-490580,-30806]⟩,⟨[fg73r317,fg73r283,fg73r384,fg73r211,fg73r218,fg73r385,fg73r387,fg73r68,fg73r216,fg73r205,fg73r388,fg73r242,fg73r334,fg73r374,fg73r389,fg73r175,fg73r335],[1,127660,24125,307520,1851520,18306,14654,618240,153760,87924,37056,618240,53665,7748,6102,618240,-30806]⟩,⟨[fg73r317,fg73r384,fg73r211,fg73r219,fg73r385,fg73r387,fg73r175,fg73r283,fg73r216,fg73r205,fg73r388,fg73r305,fg73r334,fg73r374,fg73r389,fg73r276,fg73r335],[1,24125,307520,618240,18306,14654,2469760,127660,153760,87924,37056,2469760,53665,7748,6102,1851520,-30806]⟩,⟨[fg73r317,fg73r384,fg73r294,fg73r175,fg73r385,fg73r387,fg73r283,fg73r52,fg73r68,fg73r205,fg73r388,fg73r322,fg73r334,fg73r374,fg73r389,fg73r216,fg73r335],[1,24125,307520,618240,18306,14654,127660,1851520,618240,87924,37056,618240,53665,7748,6102,153760,-30806]⟩,⟨[fg73r317,fg73r200,fg73r384,fg73r214,fg73r68,fg73r336,fg73r383,fg73r106,fg73r175,fg73r216,fg73r205,fg73r385,fg73r283,fg73r312,fg73r347,fg73r382,fg73r378,fg73r271],[1,206080,24125,73224,36612,84471,14654,206080,925760,153760,87924,37056,-78420,476988,7748,6102,18306,76524]⟩]
private theorem fg73k26:WidePrice73.allOkay73 18 fg73c26=true:=by decide +kernel
@[reducible] private noncomputable def fg73c27:List FQ.C:=[⟨[fg73r263,fg73r283,fg73r214,fg73r200,fg73r122,fg73r370,fg73r330,fg73r201,fg73r175,fg73r271,fg73r220,fg73r59,fg73r205,fg73r395,fg73r211,fg73r374,fg73r387,fg73r372,fg73r396,fg73r339],[3,11225363024,45027208160,27736033264,16503462768,5499470898,27649855440,25700452880,29685435824,16604268771,9838761216,54948943728,8746731000,470997654,436944976,410189034,1457788500,2173704864,1412992962,35872786707]⟩,⟨[fg73r263,fg73r271,fg73r283,fg73r214,fg73r340,fg73r122,fg73r397,fg73r200,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r389,fg73r211,fg73r398,fg73r399,fg73r400,fg73r375,fg73r339],[3,16604268771,7457381792,44085212852,1412992962,2373533148,5499470898,25852042648,27584443496,23091468668,9838761216,37993028184,8746731000,470997654,7030912132,2173704864,410189034,1457788500,21997883592,30220814859]⟩,⟨[fg73r263,fg73r271,fg73r283,fg73r214,fg73r340,fg73r312,fg73r397,fg73r200,fg73r201,fg73r175,fg73r220,fg73r59,fg73r205,fg73r211,fg73r383,fg73r398,fg73r395,fg73r399,fg73r375,fg73r339],[3,16604268771,3450491024,43083490160,2915577000,6326153616,3996886860,23848597264,29587888880,22405563440,9838761216,19962019728,8746731000,7716817360,1457788500,2173704864,470997654,410189034,15987547440,24210478707]⟩,⟨[fg73r298,fg73r283,fg73r132,fg73r200,fg73r359,fg73r370,fg73r68,fg73r106,fg73r276,fg73r271,fg73r216,fg73r205,fg73r395,fg73r82,fg73r374,fg73r387,fg73r372,fg73r396,fg73r339],[3,374308,835856,879044,905292,179829,939172,879044,1844464,561675,474240,293436,15498,16940,6312,48906,75705,46494,1177431]⟩,⟨[fg73r298,fg73r271,fg73r283,fg73r340,fg73r132,fg73r397,fg73r200,fg73r106,fg73r68,fg73r276,fg73r220,fg73r401,fg73r205,fg73r389,fg73r82,fg73r398,fg73r399,fg73r400,fg73r375,fg73r339],[3,561675,250324,46494,904048,179829,817052,817052,963968,1776272,474240,403156,293436,15498,233912,75705,6312,48906,316160,991455]⟩,⟨[fg73r298,fg73r271,fg73r283,fg73r340,fg73r132,fg73r397,fg73r200,fg73r106,fg73r68,fg73r276,fg73r220,fg73r401,fg73r205,fg73r82,fg73r383,fg73r398,fg73r395,fg73r399,fg73r375,fg73r339],[3,561675,113476,97812,630352,128511,748628,748628,1340300,2049968,474240,197884,293436,473396,48906,75705,15498,6312,316160,786183]⟩,⟨[fg73r304,fg73r283,fg73r214,fg73r200,fg73r312,fg73r370,fg73r330,fg73r106,fg73r175,fg73r271,fg73r220,fg73r59,fg73r205,fg73r395,fg73r374,fg73r387,fg73r372,fg73r396,fg73r339],[3,4937924492,12041678268,11784308116,87884380,2348703666,12041678268,11784308116,11800574400,7105995870,6193466400,23738102004,3769356654,220571967,170229183,628226109,922022265,661715901,15582036459]⟩,⟨[fg73r304,fg73r271,fg73r283,fg73r214,fg73r340,fg73r397,fg73r200,fg73r106,fg73r68,fg73r175,fg73r220,fg73r59,fg73r205,fg73r389,fg73r312,fg73r398,fg73r399,fg73r400,fg73r375,fg73r339],[3,7105995870,3173348756,12041678268,661715901,2348703666,10902020248,10902020248,1323431802,11800574400,6193466400,15797511192,3769356654,220571967,3175891918,922022265,170229183,628226109,9394814664,12935172855]⟩,⟨[fg73r304,fg73r271,fg73r283,fg73r214,fg73r340,fg73r397,fg73r200,fg73r106,fg73r68,fg73r175,fg73r220,fg73r59,fg73r205,fg73r312,fg73r383,fg73r398,fg73r395,fg73r399,fg73r375,fg73r339],[3,7105995870,1587385244,12041678268,1256452218,1753967349,10109038492,10109038492,2512904436,11800574400,6193466400,8660675388,3769356654,5951328064,628226109,922022265,220571967,170229183,7015869396,10556227587]⟩,⟨[fg73r317,fg73r283,fg73r214,fg73r200,fg73r370,fg73r330,fg73r106,fg73r175,fg73r271,fg73r220,fg73r59,fg73r205,fg73r395,fg73r342,fg73r374,fg73r387,fg73r372,fg73r396,fg73r339],[1,127020,308160,308800,58734,308160,308800,925760,160995,153760,616960,87924,6102,2447,5301,14654,24125,18306,382843]⟩,⟨[fg73r317,fg73r271,fg73r283,fg73r214,fg73r340,fg73r397,fg73r200,fg73r106,fg73r68,fg73r175,fg73r220,fg73r59,fg73r205,fg73r389,fg73r312,fg73r398,fg73r399,fg73r400,fg73r375,fg73r339],[3,482985,254188,953844,54918,183543,862964,862964,109836,2777280,461280,1279956,263772,18306,207344,72375,23244,43962,734172,987585]⟩,⟨[fg73r317,fg73r271,fg73r283,fg73r214,fg73r340,fg73r397,fg73r200,fg73r106,fg73r68,fg73r175,fg73r220,fg73r59,fg73r205,fg73r312,fg73r383,fg73r398,fg73r395,fg73r399,fg73r375,fg73r339],[3,482985,166172,953844,87924,150537,818956,818956,175848,2777280,461280,883884,263772,361372,43962,72375,18306,23244,602148,855561]⟩]
private theorem fg73k27:WidePrice73.allOkay73 19 fg73c27=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x338aux:MixRules62 .aux 128 ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ 485929500:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 0 ζ z0x0 h.so h.q.hc h.bi h.q.hv.1 ezr d2x0 h.q.he.2 h.cz z0x1 z0x2 z0x3 d0x3 ez d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 1 ζ ez z0x0 re erz ezr h.q.hc h.bi h.so un h.cz z0x1 z0x2 z0x3 d0x3 d2x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 2 ζ h.q.hv.2 h.q.hr re h.q.hc h.so h.q.hv.1 z0x0 uk ut h.cz z0x1 z0x2 z0x3 d0x3 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 3 ζ z0x0 d3x0 erz ezr h.q.hc h.bi d4x0 d2x0 h.pay.pole.1 re h.cz z0x1 z0x2 z0x3 d0x3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 0 ζ d1x1 z0x0 d5x0 d3x0 h.q.hc h.bi ay ez d1x0 ut h.cz z0x1 z0x2 z0x3 d0x3 erz d4x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 4 ζ d2x0 d6x0 h.so z0x0 h.q.hc h.bi d3x0 d4x0 d1x0 ut h.cz z0x1 z0x2 z0x3 d0x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 1 ζ z0x0 erz d6x0 h.q.hc h.bi ez h.q.hv.1 ue ut h.cz z0x1 z0x2 z0x3 d0x3 h.oddLimit d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 0 ζ z0x0 d1x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi uv ut h.cz z0x1 z0x2 z0x3 d0x3 d3x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 1 ζ h.so d1x1 ez z0x0 h.q.hc h.bi erz d1x2 h.pay.pole.1 un h.cz z0x1 z0x2 z0x3 d0x3 ezr
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 2 ζ d1x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so h.cz z0x1 z0x2 z0x3 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 2 ζ d1x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so h.cz z0x1 z0x2 z0x3 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 3 ζ d1x2 ez z0x0 h.q.hc h.bi h.q.hv.2 h.q.hi d1x0 ut h.cz z0x1 z0x2 z0x3 d0x3 h.so d1x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 4 ζ d1x2 ez z0x0 h.q.hc h.bi h.q.hi h.q.he.1 erz d1x0 ut h.cz z0x1 z0x2 z0x3 d0x3 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 5 ζ z0x0 h.so h.q.hc h.bi h.q.hv.1 ezr d2x0 h.q.he.2 d1x0 z0x1 z0x2 z0x3 d0x4 ez d0x3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 6 ζ ez z0x0 re erz ezr h.q.hc h.bi h.so un d2x0 z0x1 z0x2 z0x3 d0x4 d0x3
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 7 ζ h.q.hv.2 h.q.hr re h.q.hc h.so h.q.hv.1 z0x0 uk ut d2x0 z0x1 z0x2 z0x3 d0x4 d0x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 8 ζ z0x0 d3x0 erz ezr h.q.hc h.bi d4x0 d2x0 h.pay.pole.1 re z0x1 z0x2 z0x3 d0x4 d0x3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 2 ζ d1x1 z0x0 d5x0 d3x0 h.q.hc h.bi ay ez d1x0 ut d4x0 z0x1 z0x2 z0x3 d0x4 erz d0x3
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 9 ζ d2x0 d6x0 h.so z0x0 h.q.hc h.bi d3x0 d4x0 d1x0 ut z0x1 z0x2 z0x3 d0x4 d0x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 3 ζ z0x0 erz d6x0 h.q.hc h.bi ez h.q.hv.1 ue ut d5x0 z0x1 z0x2 z0x3 d0x4 h.oddLimit d0x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 5 ζ z0x0 d1x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi uv ut z0x1 z0x2 z0x3 d0x4 d3x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 6 ζ h.so d1x1 ez z0x0 h.q.hc h.bi erz d1x2 h.pay.pole.1 un ezr z0x1 z0x2 z0x3 d0x4 d0x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 7 ζ d1x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so d1x1 z0x1 z0x2 z0x3 d0x4 d0x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 7 ζ d1x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so d1x1 z0x1 z0x2 z0x3 d0x4 d0x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 8 ζ d1x2 ez z0x0 h.q.hc h.bi h.q.hv.2 h.q.hi d1x0 ut d1x1 z0x1 z0x2 z0x3 d0x4 h.so d0x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 9 ζ d1x2 ez z0x0 h.q.hc h.bi h.q.hi h.q.he.1 erz d1x0 ut d1x1 z0x1 z0x2 z0x3 d0x4 d0x3
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 10 ζ ez h.pay.pole.1 ut h.q.hc h.bi erz h.q.hv.2 h.q.hr ezr h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 11 ζ d0x1 ez h.pay.pole.1 ut h.q.hc h.bi erz h.q.hv.2 h.q.hr ezr h.q.hL h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 12 ζ ez h.pay.pole.1 ut h.q.hc h.bi erz h.q.hv.2 h.q.hr ezr h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 13 ζ ez h.q.hr h.pay.pole.1 ut h.q.hc h.bi erz h.q.hv.2 ezr h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f6 fg73k7 0 kwz d1x0 h.q.hv.1 ez z0x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 14 ζ d6x0 h.so d1x0 d3x0 h.q.hc h.bi d4x0 ez h.cz h.q.hL d0x1 z0x1 d0x2 h.q.he.2 d0x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 k (-1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 15 ζ d7x0 h.so h.q.he.1 d1x0 h.q.hc h.q.hv.1 h.q.hv.2 uk ut h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
          ·rcases step53 r (32) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 16 ζ d4x0 d8x0 d1x0 d3x0 h.q.hc h.bi h.so d7x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 4 ζ d3x0 h.q.he.2 d8x0 ay h.q.hc h.bi d5x1 h.q.hi d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 d6x0 d0x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 r (32) with d8x0|d8x0
           ·rcases step53 k (-1) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 17 ζ h.so d1x0 d9x0 h.q.hc h.q.hv.1 h.q.hv.2 h.q.he.1 uk ut h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 18 ζ h.so d1x0 d8x0 h.q.hc h.bi d9x0 d3x0 uk ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 19 ζ d8x0 h.so d9x0 d3x0 h.q.hc h.bi d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 h.q.hv.2 d0x0
            ·exact False.elim (WidePrice73.f7 fg73k8 0 d7x0 h.so h.q.hv.1 d8x0 d9x0 h.b0 ez d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 20 ζ d3x0 ez d1x0 h.q.hi h.q.hc h.bi d7x0 d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 10 ζ ez h.q.hi h.so d5x1 h.q.hc h.bi d5x2 d3x0 d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 11 ζ ez h.so d5x1 h.q.hc h.bi d5x2 h.q.he.2 d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 d3x0 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 10 ζ ez h.q.hi h.so d5x1 h.q.hc h.bi d5x2 d3x0 d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 12 ζ ez d3x0 h.so d5x1 h.q.hc h.bi d5x2 d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 h.q.he.2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 13 ζ h.q.he.2 d3x0 h.so d5x1 h.q.hc h.bi d5x2 d4x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 ez z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 21 ζ h.q.he.2 d1x0 d4x1 h.q.hc h.bi d4x4 d3x0 ez h.cz h.q.hL d0x1 z0x1 d0x2 um z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 22 ζ d2x0 ut h.q.hi h.q.hc h.bi h.so d3x0 ez h.cz h.q.hL d0x1 z0x1 d0x2 uv z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 23 ζ d2x0 d2x1 d1x0 h.q.hc h.bi h.q.hi ut d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 um d0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k6 0 d3x0 ve d2x1 d4x0 z0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 24 ζ h.q.he.1 ut d4x0 h.q.hi h.q.hc h.bi d2x0 d3x0 uv h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 25 ζ d0x1 ez kwz h.q.hc h.bi h.q.hv.1 kz uk ut h.q.he.2 h.q.hL h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 26 ζ h.q.he.2 ez kwz h.q.hc h.bi h.q.hv.1 kz uk ut h.cz h.q.hL h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 14 ζ h.q.hK d1x0 h.q.he.2 h.q.hi h.so h.q.hc h.bi h.q.hv.2 uv ut h.cz h.q.hL h.q.hX z0x1 d0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 5 ζ z0x0 d1x0 h.q.he.2 h.so h.q.hv.1 h.q.hc h.bi h.q.hv.2 av h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x1 hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 15 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.bi d1x0 uv ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 6 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hv.1 h.q.hc h.bi av d1x0 h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x2 hg
   ·exact False.elim (WidePrice73.f3 fg73k2 18 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 19 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 20 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 16 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 d1x0 uv ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases step53 r (140) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k9 0 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d1x0 d3x0 hg)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 17 ζ cm z0x0 d4x0 h.q.hv.2 h.q.he.2 d3x0 d5x0 h.bi h.so d6x0 ut h.cz h.q.hL d2x0 z0x1 d0x2
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 7 ζ hg z0x0 h.q.he.2 d6x2 d6x1 h.so h.q.hc h.bi d4x0 d1x0 h.q.hv.2 h.cz h.q.hL d2x0 z0x1 d0x2 um
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 8 ζ av z0x0 d5x1 h.q.hv.1 d1x0 h.q.he.2 h.bi h.so h.q.hv.2 h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 9 ζ d5x1 h.q.hv.2 h.so h.q.hv.1 d1x0 z0x0 h.bi h.q.he.2 av h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 10 ζ z0x0 h.q.hv.2 h.so h.q.hv.1 d5x1 d1x0 h.bi h.q.he.2 av h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (70) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k7 1 hg z0x0 h.q.he.2 d5x0 d4x3 d4x1 d1x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 11 ζ h.q.hi z0x0 h.q.hv.2 d4x1 cm h.so h.bi ie d1x0 uv ut h.cz h.q.hL d2x0 z0x1 d0x2 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 12 ζ av z0x0 cm h.q.he.2 h.q.hv.1 d1x0 h.bi h.so h.q.hv.2 h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x2 d2x0
   ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 12 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 21 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 22 d0x1 z0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 18 ζ h.so d1x0 h.q.he.2 h.q.hi h.q.hc h.bi hg h.q.hv.2 uv ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 13 ζ her d1x0 d2x0 h.q.he.2 gr ef h.bi hw cm av ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
     ·rcases step53 r (129) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f5 fg73k6 1 d1x0 d2x3 d2x1 hg d3x0 d0x0)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 19 ζ h.q.he.2 cm h.so ie d3x0 d4x0 h.bi h.q.hi uv ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 14 ζ d4x0 h.so d2x0 h.q.hv.2 d4x1 h.q.he.2 d2x1 h.bi d1x0 uv ut h.cz d0x1 h.q.hX z0x2 d0x2 d0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 15 ζ d1x0 d4x1 h.q.hv.2 d2x1 d0x0 h.so h.bi h.q.hi h.q.he.2 uv ut h.cz d0x1 h.q.hX z0x2 d0x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 16 ζ d0x0 h.so h.q.he.2 h.q.hv.2 d4x1 d1x0 h.bi av d2x1 h.pay.pole.1 d2x0 h.cz d0x1 h.q.hX z0x2 d0x2 d4x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 20 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi uv ut h.cz h.q.hL h.q.hX z0x2 d0x1 d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 23 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 24 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 25 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 21 ζ hw ie h.q.he.2 her gr h.bi ut cm uv h.q.hi h.cz h.q.hL h.q.hX z0x2 d0x1 z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 26 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 27 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 22 ζ hw ie h.q.he.2 her gr h.bi uv cm h.q.hi ut h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 0 ζ hk h.q.hv.2 h.so h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz d0x0 hX wax1 d0x1 lmu2 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 17 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.bi h.q.he.2 uv ut h.cz d0x0 hX wax1 d0x1 lmu2 hg
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 1 ζ hk h.q.hv.2 h.so h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 18 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.bi h.q.he.2 uv ut h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 2 ζ hk h.q.hv.2 h.so h.q.hv.1 d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 3 ζ h.so hk h.q.hv.2 h.q.hv.1 d0x2 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un h.cz hg d2x0 wax1 d0x1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 19 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.bi h.q.he.2 uv ut h.cz hg wax1 d0x1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 4 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz re cm wax1 xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 5 ζ h.so hk h.q.hv.2 h.q.hv.1 d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un h.cz d0x1 hg wax1 d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 20 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 uv ut h.cz d0x1 hg wax1 d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 6 ζ hk h.q.hv.2 h.so h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz wax3 wax2 hg d0x1 d0x0 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 21 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.bi h.q.he.2 uv ut h.cz wax3 wax2 hg d0x1 d0x0 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 7 ζ hk h.q.hv.2 h.so h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz wax3 d0x0 hg d0x3 xmu2 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 22 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.bi h.q.he.2 uv ut h.cz wax3 d0x0 hg d0x3 xmu2 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 8 ζ hk h.q.hv.2 h.so h.q.hv.1 d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz wax3 d1x0 hg xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 9 ζ h.so hk h.q.hv.2 h.q.hv.1 d0x2 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un h.cz wax3 d2x0 hg wax1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 23 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.bi h.q.he.2 uv ut h.cz wax3 hg wax1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 10 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz re wax3 cm xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 11 ζ h.so hk h.q.hv.2 h.q.hv.1 d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un h.cz d0x1 wax3 hg d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 24 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 uv ut h.cz d0x1 wax3 hg d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 12 ζ hk h.q.hv.2 h.so h.q.hv.1 wax2 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 d0x1 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 25 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.bi h.q.he.2 uv ut h.cz hg d1x0 wax1 d0x1 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 13 ζ hk h.q.hv.2 h.so h.q.hv.1 wax2 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 d0x3 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 26 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.bi h.q.he.2 uv ut h.cz hg d1x0 wax1 d0x3 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 14 ζ hk h.q.hv.2 h.so h.q.hv.1 d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 15 ζ h.so hk h.q.hv.2 h.q.hv.1 wax0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un h.cz hg d2x0 d0x3 xmu lmu av wax3
      ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·rcases step53 k (20) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 16 ζ hk d5x0 h.q.he.2 wax0 h.q.hc h.q.hv.1 lmu2 d4x0 ut h.cz hg d1x0 d0x3 xmu2 h.so d2x0 h.q.hv.2 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 17 ζ d5x0 hk h.q.he.2 lmu2 wax0 h.q.hc h.bi d3x0 d4x0 ut h.cz hg d1x0 d0x3 xmu2 h.q.hv.2 d2x0 wax3
        ·rcases step53 k (20) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 18 ζ hk h.q.he.2 lmu2 wax0 h.q.hc h.q.hv.1 h.so h.q.hv.2 d5x0 h.cz hg d1x0 d0x3 xmu2 um d2x0 ut wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 19 ζ hk h.q.he.2 d3x0 h.q.hv.2 wax0 h.q.hc h.bi d5x0 lmu2 d4x0 h.cz hg d1x0 d0x3 xmu2 d2x0 um wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 23 ζ h.so hk h.q.hv.2 h.q.hi wax2 g0x0 h.bi ie uv ut h.cz cm d0x3 wax1 d3x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 20 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz re cm xmu2 wax3 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 21 ζ h.so hk h.q.hv.2 h.q.hv.1 d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un h.cz d0x1 hg d0x0 wax3 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 27 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 uv ut h.cz d0x1 hg d0x0 wax3 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 22 ζ hk h.q.hv.2 h.so h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz wax1 hg wax0 d0x1 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 28 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.bi h.q.he.2 uv ut h.cz wax1 hg wax0 d0x1 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 23 ζ hk h.q.hv.2 h.so h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz wax1 hg wax0 d0x3 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 29 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.bi h.q.he.2 uv ut h.cz wax1 hg wax0 d0x3 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 24 ζ hk h.q.hv.2 h.so h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz wax1 d0x3 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 30 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.bi h.q.he.2 uv ut h.cz wax1 d0x3 wax0 hg d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 20 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un h.cz re cm xmu2 wax2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 25 ζ h.so hk h.q.hv.2 rv d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un h.cz re cm xmu wax2 lmu av d0x2
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases nearDiv53 nuq2 with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 31 ζ h.so hk h.q.he.2 d3x0 d1x0 g0x0 h.bi h.q.hv.2 d4x0 ut h.cz wax1 cm wax0 wax2 d5x0 d0x2
         ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 0 ζ h.so h.q.he.2 d3x0 hk g0x0 h.bi h.q.hv.2 d4x0 ut h.cz wax1 cm wax0 wax2 d6x0 d2x0 d0x2
          ·rcases step53 k (-1) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f7 fg73k8 1 h.q.hv.2 re h.q.hv.1 ie h.b0 h.so d7x0 hk)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 24 ζ re d4x0 d3x0 d7x0 g0x0 h.bi h.so uk ut h.cz wax1 cm wax0 wax2 hk d0x2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 25 ζ uk hk h.q.he.2 d4x1 g0x0 h.bi uv h.q.hv.2 h.cz wax1 cm wax0 wax2 ur d4x0 d0x2
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 1 ζ h.so hk h.q.hv.2 d1x0 g0x0 h.bi h.q.hi h.q.he.2 uv ut h.cz wax1 cm wax0 wax2 d4x0 d0x2
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 2 ζ h.so h.q.hv.2 hk g0x0 h.bi h.q.hi h.q.he.2 uv ut h.cz wax1 cm wax0 wax2 d5x0 d2x0 d0x2
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 1 vr h.q.he.2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 26 ζ d6x0 ie h.q.hi g0x0 h.bi h.so uv ut h.cz wax1 cm wax0 wax2 hk h.q.he.2 d0x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 0 ζ hk h.q.hv.2 h.so h.q.hv.1 d0x0 av h.bi h.q.he.2 cm h.pay.pole.1 un h.cz y re xmu2 y2 lmu2 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 1 ζ cm hk h.q.hv.2 d1x0 h.q.hv.1 d0x0 h.so h.bi h.q.he.2 h.pay.pole.1 un h.cz y re lmu2 xmu2 y2 av g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 2 ζ cm hk h.q.hv.2 d0x0 rv d1x0 h.so h.bi h.q.he.2 h.pay.pole.1 un h.cz re y2 lmu y xmu av g0x0
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 26 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.bi cm uv ut h.cz y y2 xmu2 d2x0 lmu2 d1x0 g0x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 27 ζ h.so d2x0 h.q.hv.2 y2 hk h.bi h.q.he.2 re ut h.cz d2x1 d3x1 rv xmu2 y d1x0 uv g0x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 28 ζ h.so d2x0 h.q.he.2 d4x0 d3x1 y2 h.bi h.q.hv.2 d5x0 ut h.cz d2x1 hk d6x0 xmu2 y d1x0 d3x0
         ·rcases step53 k (-1) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f7 fg73k8 2 h.q.hv.2 re h.q.hv.1 h.b0 h.so hk d7x0 ie)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 29 ζ d2x0 re d5x0 d4x0 d6x1 y2 h.bi h.so d7x0 uk ut h.cz d2x1 d3x1 xmu2 y hk d3x0
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 30 ζ h.so d2x0 h.q.he.2 d5x1 d3x1 y2 h.bi uv h.q.hv.2 h.cz d2x1 hk d6x0 xmu2 y d1x0 h.q.hv.1 d3x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k23 31 ζ d5x0 d2x0 h.q.he.2 uk d5x1 d6x1 y2 h.bi uv ie d5x3 h.cz d2x1 d3x1 xmu2 y hk d3x0
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 0 ζ h.so d2x0 h.q.hv.2 d3x1 y2 h.bi h.q.hi h.q.he.2 uv ut h.cz d2x1 hk d5x0 xmu2 y d1x0 d3x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 1 vr h.q.he.2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 1 ζ d2x0 d6x0 ie h.q.hi d5x1 y2 h.bi h.so uv ut h.cz d2x1 hk d3x1 xmu2 y h.q.he.2 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 2 ζ h.so d2x0 h.q.hv.2 d3x1 y2 h.bi h.q.he.2 re ut h.cz d2x1 hk rv xmu2 y d1x0 uv cm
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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k9 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k9 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 r (127) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k9 3 h.so h.q.hv.1 h.q.hv.2 h.b0 h.q.ha hg d3x0 high.eq wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 27 ζ h.q.hv.1 h.so ut cm d3x0 g0x0 h.q.he.2 h.q.hv.2 d2x0 hw h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact False.elim (WidePrice73.f8 fg73k9 4 h.b0 h.q.hv.1 h.so d2x2 hg h.q.hv.2 high.eq hw wax0)
     ·exact False.elim (WidePrice73.f5 fg73k6 2 d1x3 d1x1 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 3 ζ h.q.he.2 high.eq h.so h.q.hv.2 la h.q.hc h.bi av hg h.pay.pole.1 un h.cz h.q.hL h.q.hX wax1 d0x1 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 4 ζ h.bi high.eq h.so h.q.hv.2 la h.q.hc h.q.he.2 d0x3 av h.pay.pole.1 un h.cz wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 5 ζ h.so la av h.q.hv.2 high.eq h.q.hc h.bi hg h.q.he.2 h.pay.pole.1 un h.cz h.q.hL wax1 wax2 d0x2 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 6 ζ av h.q.hv.2 high.w2 lm g0x0 h.bi h.q.he.2 cm high.eq d1x0 d2x0 h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x4)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 7 ζ d1x2 h.q.he.2 h.q.hv.1 high.eq g0x0 h.bi cm ie av ut h.cz wax1 h.q.hX wax2 d0x2 high.w2 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 8 ζ cm h.q.ha lm g0x0 h.bi h.q.he.2 d1x1 d2x0 d1x0 ut h.cz wax1 h.q.hX wax2 d0x2 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k7 2 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 9 ζ h.q.he.2 cm high.eq lm d1x1 g0x0 h.bi d1x2 d1x0 ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 10 ζ d1x2 h.q.he.2 d1x1 high.eq g0x0 h.bi cm lm d1x0 ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k3 21 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 22 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 8 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 13 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 17 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 20 d0x0 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 11 ζ lm h.q.hv.2 high.eq g0x0 h.bi h.q.he.2 cm high.w2 high.w5 ut h.cz h.q.hL h.q.hX y7 d0x1 uv wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 12 ζ ge8 h.q.he.2 lm high.eq g0x0 h.bi high.w5 cm high.w2 h.q.hv.2 ut h.cz h.q.hL h.q.hX wax1 d0x1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 13 ζ av high.eq h.q.hv.2 g0x1 high.w2 lm la h.q.he.2 h.so h.bi ut h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 14 ζ av g0x1 h.q.hv.2 high.w2 lm high.eq la h.q.he.2 h.so h.bi ut h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 15 ζ av high.eq h.q.hv.2 high.w2 g0x1 lm la h.q.he.2 h.so h.bi ut h.cz h.q.hL h.q.hX y y2 g0x0
theorem JoinG73p128x351aux:MixRules62 .aux 128 ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ 16302:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 27 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un h.cz z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 28 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x2 z0x3 d0x4 d0x3
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 29 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 30 ζ d0x1 h.pay.pole.1 ezr h.q.hc erz un h.q.hL h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 31 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 0 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f6 fg73k7 0 kwz d1x0 h.q.hv.1 ez z0x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 1 ζ d6x0 h.so d1x0 d3x0 h.q.hc h.b0 h.cz h.q.hL d0x1 z0x1 d0x2 h.q.he.2 d0x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 2 ζ d7x0 d1x0 d3x0 h.q.hc h.q.hK ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 16 ζ d3x0 h.q.he.2 d7x0 ay h.q.hc d5x1 h.q.hi ut h.cz h.q.hL d0x1 z0x1 d0x2 d6x0 d0x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 r (32) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 3 ζ d1x0 d8x0 h.q.hc kz d3x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 4 ζ h.so d9x0 d8x0 d3x0 h.q.hc h.b0 ut h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
            ·exact False.elim (WidePrice73.f7 fg73k8 0 d7x0 h.so h.q.hv.1 d8x0 d9x0 h.b0 ez d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 5 ζ d3x0 ez d1x0 h.q.hi h.q.hc d7x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 28 ζ ez h.q.hi h.so d5x1 h.q.hc h.b0 d5x2 d3x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 29 ζ h.so d5x1 h.q.hc h.b0 d5x2 h.q.he.2 ut h.cz h.q.hL d0x1 z0x1 d0x2 d3x0 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 28 ζ ez h.q.hi h.so d5x1 h.q.hc h.b0 d5x2 d3x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 30 ζ h.q.he.2 d3x0 h.so d5x1 h.q.hc h.b0 d5x2 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 30 ζ h.q.he.2 d3x0 h.so d5x1 h.q.hc h.b0 d5x2 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 6 ζ h.q.he.2 d1x0 d4x1 h.q.hc d4x4 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 um z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 7 ζ d2x0 ut h.q.hi h.q.hc h.b0 h.so d3x0 ez h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 8 ζ d2x0 d1x0 h.q.hc h.q.hi ut d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k6 0 d3x0 ve d2x1 d4x0 z0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 9 ζ ut d4x0 h.q.hi h.q.hc d2x0 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 10 ζ d0x1 ez kwz h.q.hc h.q.hi kz ut h.q.he.2 h.q.hL h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 11 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz ut h.cz h.q.hL h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 31 ζ h.q.hK d1x0 ie h.q.hi h.so h.q.hc h.b0 h.q.he.2 ut h.cz h.q.hL h.q.hX z0x1 d0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 17 ζ z0x0 d1x0 ie h.so h.q.ha h.q.hc h.b0 h.q.he.1 h.q.hi ut h.cz h.q.hL h.q.hX z0x1 d0x1 hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 0 ζ h.so d0x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 18 ζ h.so z0x0 ie h.q.he.1 h.q.hc h.b0 av d1x0 h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x2 hg
   ·exact False.elim (WidePrice73.f3 fg73k2 18 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 19 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 20 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 1 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d1x0 ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·rcases step53 r (140) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f8 fg73k9 0 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d1x0 d4x0 hg)
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 19 ζ cm z0x0 d4x0 h.q.hv.2 d5x0 h.so h.b0 d1x0 h.q.ha ut h.cz h.q.hL d2x0 z0x1 d0x2 d3x0
        ·exact False.elim (WidePrice73.f6 fg73k7 1 hg z0x0 h.q.he.2 d3x0 d5x3 d5x1 d1x0)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 2 ζ cm z0x0 ie d3x0 d4x0 h.b0 h.q.hi h.q.he.1 ut h.cz h.q.hL d2x0 z0x1 d0x2 h.so
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 20 ζ h.q.hi z0x0 d4x1 h.q.ha d1x0 ie h.b0 h.so h.q.he.1 ut h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 21 ζ d4x1 h.q.he.1 h.so h.q.ha d1x0 z0x0 h.b0 ie h.q.hi ut h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 22 ζ z0x0 h.q.he.1 h.so h.q.ha d4x1 d1x0 h.b0 ie h.q.hi ut h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 23 ζ h.q.hi z0x0 cm ie h.q.ha d1x0 h.b0 h.so h.q.he.1 ut h.cz h.q.hL h.q.hX z0x1 d0x2 d2x0
   ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 12 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 21 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 22 d0x1 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 3 ζ h.so ie her gr h.b0 cm h.q.hi h.q.hc ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 4 ζ hw ie h.q.he.2 her gr cm h.q.hi ut h.cz h.q.hL h.q.hX z0x2 d0x1 d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 23 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 24 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 25 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 5 ζ hw ie h.q.he.2 her gr ut cm h.q.hi h.cz h.q.hL h.q.hX z0x2 d0x1 z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 26 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 27 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 6 ζ hw ie h.q.he.2 her gr cm h.q.hi ut h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 3 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz d0x0 hX wax1 d0x1 lmu2 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 24 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie ut h.cz d0x0 hX wax1 d0x1 lmu2 hg
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 4 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 25 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie ut h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 5 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi ut h.cz hg d1x0 wax1 xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 6 ζ h.so hk h.q.he.1 d0x2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.cz hg d2x0 wax1 d0x1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 26 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 ie ut h.cz hg wax1 d0x1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 7 ζ h.q.hK h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz h.q.hr cm wax1 xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 8 ζ h.so hk h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.cz d0x1 hg wax1 d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 27 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie ut h.cz d0x1 hg wax1 d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 9 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz wax3 wax2 hg d0x1 d0x0 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 28 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie ut h.cz wax3 wax2 hg d0x1 d0x0 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 10 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz wax3 d0x0 hg d0x3 xmu2 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 29 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie ut h.cz wax3 d0x0 hg d0x3 xmu2 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 11 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi ut h.cz wax3 d1x0 hg xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 12 ζ h.so hk h.q.he.1 d0x2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.cz wax3 d2x0 hg wax1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 30 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 ie ut h.cz wax3 hg wax1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 13 ζ h.q.hK h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz h.q.hr wax3 cm xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 14 ζ h.so hk h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.cz d0x1 wax3 hg d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k18 31 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie ut h.cz d0x1 wax3 hg d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 15 ζ hk h.q.he.1 h.so h.q.ha wax2 h.q.hc h.b0 ie h.q.hi ut h.cz hg d1x0 wax1 d0x1 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 0 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 ie ut h.cz hg d1x0 wax1 d0x1 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 16 ζ hk h.q.he.1 h.so h.q.ha wax2 h.q.hc h.b0 ie h.q.hi ut h.cz hg d1x0 wax1 d0x3 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 1 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 ie ut h.cz hg d1x0 wax1 d0x3 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 17 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi ut h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 2 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie ut h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 7 ζ h.q.hK h.q.hr h.b0 re ie g0x0 h.q.hi h.so ut h.cz d0x1 cm d0x0 wax3 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 18 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz wax1 hg wax0 d0x1 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 3 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie ut h.cz wax1 hg wax0 d0x1 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 19 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz wax1 hg wax0 d0x3 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 4 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie ut h.cz wax1 hg wax0 d0x3 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 20 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi ut h.cz wax1 d0x3 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 5 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie ut h.cz wax1 d0x3 wax0 hg d0x0 wax2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 7 ζ h.q.hK h.q.hr h.b0 re ie g0x0 h.q.hi h.so ut h.cz wax1 cm wax0 wax2 d0x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 3 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm ut h.cz y h.q.hr xmu2 y2 lmu2 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 4 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.cz y h.q.hr lmu2 xmu2 y2 av g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 5 ζ cm hk d0x0 h.q.he.1 d1x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.cz h.q.hr y2 lmu y xmu av g0x0
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 21 ζ h.so hk h.q.hv.2 h.q.hi d0x0 ie h.b0 cm ut h.cz y y2 xmu2 d2x0 lmu2 d1x0 g0x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 22 ζ h.so d2x0 h.q.hi y2 hk h.b0 h.q.hs ie ut h.cz d2x1 d3x1 rv xmu2 y d1x0 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 23 ζ h.so d2x0 h.q.hi d3x1 y2 h.b0 h.q.hs ie ut h.cz d2x1 hk rv xmu2 y d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 24 ζ h.so d2x0 h.q.hi d3x1 y2 h.b0 h.q.hs ie ut h.cz d2x1 hk rv xmu2 y d1x0 cm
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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k9 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k9 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 6 ζ hw av un h.pay.pole.1 ie h.so h.q.hc h.b0 h.q.hv.1 hg high.eq h.cz wax1 h.q.hX wax2 d0x2 wax0
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 7 ζ ie high.eq h.so h.q.he.1 h.q.hc h.b0 av hg h.pay.pole.1 un h.cz h.q.hL h.q.hX wax1 d0x1 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 8 ζ h.b0 high.eq h.so h.q.he.1 h.q.hc ie d0x3 av h.pay.pole.1 un h.cz wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 9 ζ h.q.hv.1 h.so d1x0 h.q.ha high.eq h.q.hc h.b0 hg ie ut h.cz h.q.hL wax1 wax2 d0x2 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k8 3 d4x0 h.b0 ie d1x0 h.q.hv.1 d3x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 8 ζ d4x0 d2x0 g0x0 h.b0 cm d1x0 h.so ut h.cz h.q.hL wax1 wax2 d0x2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 9 ζ h.q.he.1 h.q.hi d1x0 d3x0 g0x0 d2x0 cm ut h.cz h.q.hL wax1 wax2 d0x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 10 ζ ie high.eq h.q.hi h.so d2x1 h.q.hc d2x0 h.b0 hg ut h.cz h.q.hL wax1 wax2 d0x2 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 11 ζ uv h.q.he.1 high.eq g0x0 ie cm lm d3x0 av h.cz wax1 h.q.hX wax2 d0x2 d1x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 12 ζ h.q.he.1 high.w2 lm g0x0 ie cm high.eq d3x0 h.q.hi h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x4)
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 13 ζ av h.q.hv.2 d1x1 lm h.q.hc hg h.q.he.2 h.pay.pole.1 un h.cz wax1 h.q.hX wax2 d0x2 d2x0 wax0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 14 ζ high.eq d3x0 h.q.he.1 h.q.hi g0x0 d1x1 cm ut h.cz wax1 h.q.hX wax2 d0x2 d2x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 15 ζ high.eq high.w2 d3x0 h.q.hi g0x0 ie cm ut h.cz wax1 h.q.hX wax2 d0x2 d3x1 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 16 ζ cm h.q.ha lm g0x0 h.q.hi d1x1 d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k7 2 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k9 5 h.q.hv.1 high.eq lm d1x1 d3x0 ay ie)
       ·rcases step53 k (106) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 25 ζ h.q.he.2 cm ya lm d4x0 g0x0 d3x0 high.eq ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 17 ζ h.q.he.1 hg d1x1 d2x0 h.q.hi h.q.hc high.eq d4x0 ut h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact False.elim (WidePrice73.f6 fg73k7 3 d2x0 high.w2 d1x1 ie d2x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k9 6 h.q.hv.1 d1x1 ay high.eq lm ie d3x0)
       ·rcases step53 k (106) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 26 ζ h.q.he.2 d4x0 lm high.eq g0x0 cm ya d3x0 ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 18 ζ d4x0 high.eq ie d1x1 wax0 h.q.hc d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 h.q.hi hg
      ·exact False.elim (WidePrice73.f6 fg73k7 4 d1x1 d2x0 high.w2 ie d2x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k3 21 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 22 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 8 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 13 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 17 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 20 d0x0 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 19 ζ h.q.hi lm high.eq ie g0x0 h.q.he.1 cm high.w2 ut h.cz h.q.hL h.q.hX y7 d0x1 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 20 ζ ge8 high.eq lm h.q.hi ie g0x0 h.q.he.1 cm high.w2 ut h.cz h.q.hL h.q.hX wax1 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 21 ζ h.q.hi high.eq h.q.he.1 g0x1 h.q.ha lm h.b0 ie h.so ut h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 22 ζ h.q.hi g0x1 h.q.he.1 h.q.ha lm high.eq h.b0 ie h.so ut h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 23 ζ h.q.hi high.eq h.q.he.1 h.q.ha g0x1 lm h.b0 ie h.so ut h.cz h.q.hL h.q.hX y y2 g0x0
theorem JoinG73p128x352aux:MixRules62 .aux 128 ⟨7770415360,7770415360,-23798785920,6210230580,5689162380,-11899392960,-1560184780,0,2368665290,7965868160,0,2064488800,-5202438649,1256452218,307340755,56743061,73523989⟩ 209408703:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 12 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un h.cz z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 13 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x2 z0x3 d0x4 d0x3
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 14 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 15 ζ d0x1 h.pay.pole.1 ezr h.q.hc erz un h.q.hL h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 16 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 17 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f6 fg73k7 0 kwz d1x0 h.q.hv.1 ez z0x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 18 ζ d6x0 h.so d1x0 d3x0 h.q.hc h.b0 h.cz h.q.hL d0x1 z0x1 d0x2 h.q.he.2 d0x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 19 ζ d7x0 d1x0 d3x0 h.q.hc h.q.hK ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 24 ζ d3x0 h.q.he.2 d7x0 ay h.q.hc d5x1 h.q.hi ut h.cz h.q.hL d0x1 z0x1 d0x2 d6x0 d0x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 r (32) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 20 ζ d1x0 d8x0 h.q.hc kz d3x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 21 ζ h.so d9x0 d8x0 d3x0 h.q.hc h.b0 ut h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
            ·exact False.elim (WidePrice73.f7 fg73k8 0 d7x0 h.so h.q.hv.1 d8x0 d9x0 h.b0 ez d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 22 ζ d3x0 ez d1x0 h.q.hi h.q.hc d7x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 10 ζ ez h.q.hi h.so d5x1 h.q.hc h.b0 d5x2 d3x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 11 ζ h.so d5x1 h.q.hc h.b0 d5x2 h.q.he.2 ut h.cz h.q.hL d0x1 z0x1 d0x2 d3x0 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 10 ζ ez h.q.hi h.so d5x1 h.q.hc h.b0 d5x2 d3x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 12 ζ h.q.he.2 d3x0 h.so d5x1 h.q.hc h.b0 d5x2 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 12 ζ h.q.he.2 d3x0 h.so d5x1 h.q.hc h.b0 d5x2 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 23 ζ h.q.he.2 d1x0 d4x1 h.q.hc d4x4 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 um z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 24 ζ d2x0 ut h.q.hi h.q.hc h.b0 h.so d3x0 ez h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 25 ζ d2x0 d1x0 h.q.hc h.q.hi ut d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k6 0 d3x0 ve d2x1 d4x0 z0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 26 ζ ut d4x0 h.q.hi h.q.hc d2x0 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 27 ζ d0x1 ez kwz h.q.hc h.q.hi kz ut h.q.he.2 h.q.hL h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 28 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz ut h.cz h.q.hL h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 13 ζ h.q.hK d1x0 h.q.he.2 h.q.hi h.so h.q.hc h.b0 h.q.hv.2 ut h.cz h.q.hL h.q.hX z0x1 d0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 25 ζ z0x0 d1x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x1 hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 14 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 26 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d1x0 h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x2 hg
   ·exact False.elim (WidePrice73.f3 fg73k2 18 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 19 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 20 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 15 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d1x0 ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (69) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f9 fg73k10 0 h.so z0x0 h.q.he.2 h.q.ha h.q.hv.2 h.b0 d5x0 d1x0 h.q.hv.1 hg)
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases step53 r (140) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f9 fg73k10 1 hg z0x0 d7x0 h.q.ha h.so h.b0 ie d1x0 h.q.hv.1 d5x0)
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 k (57) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exact False.elim (WidePrice73.f6 fg73k7 5 d10x0 z0x0 h.so d9x0 h.q.hv.1 h.b0 d7x0)
             ·rcases step53 k (56) with d11x0|d11x0
              ·exact False.elim (WidePrice73.f6 fg73k7 6 z0x0 d11x0 h.q.hv.1 h.so h.b0 h.q.hv.2 d7x0)
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 16 ζ d10x0 z0x0 d5x0 cm d6x0 h.q.hv.2 ut h.cz h.q.hL d2x0 z0x1 d0x2 d11x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 17 ζ cm z0x0 d7x0 h.q.hi d4x0 d6x0 d9x0 ut h.cz h.q.hL d2x0 z0x1 d0x2 d5x0
           ·exact False.elim (WidePrice73.f9 fg73k10 2 hg z0x0 h.q.hv.2 d8x2 h.so h.b0 h.q.hv.1 d1x0 h.q.he.2 d3x0)
         ·exact False.elim (WidePrice73.f3 fg73k3 30 gr d3x0 h.q.he.2 d6x0)
         ·exact False.elim (WidePrice73.f3 fg73k3 31 gr h.q.he.2 d3x0 d6x0)
         ·exact False.elim (WidePrice73.f3 fg73k4 0 gr h.q.he.2 d3x0 d6x0)
       ·exact False.elim (WidePrice73.f6 fg73k7 7 d4x3 z0x0 h.q.he.2 d4x1 d1x0 d3x0 hg)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 18 ζ cm z0x0 ut h.q.he.1 d4x0 h.b0 d5x0 h.cz h.q.hL d2x0 z0x1 d0x2 h.so d3x0
        ·rcases step53 k (59) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f6 fg73k7 8 d5x3 z0x0 d6x0 d5x0 h.q.hi ie d3x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 19 ζ h.q.hi z0x0 h.q.hv.2 cm d4x0 ie d6x0 ut h.cz h.q.hL d2x0 z0x1 d0x2 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 27 ζ av z0x0 d4x1 d1x0 h.q.he.2 h.b0 h.so h.q.hv.2 h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 28 ζ d4x1 h.q.hv.2 h.so d1x0 z0x0 h.b0 h.q.he.2 av h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 29 ζ z0x0 h.q.hv.2 h.so d4x1 d1x0 h.b0 h.q.he.2 av h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 30 ζ av z0x0 cm h.q.he.2 d1x0 h.b0 h.so h.q.hv.2 h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x2 d2x0
   ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 12 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 21 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 22 d0x1 z0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 20 ζ h.so d1x0 h.q.he.2 h.q.hi h.q.hc h.b0 hg h.q.hv.2 ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 31 ζ d1x0 d3x0 her ie ef h.so h.b0 cm z0x0 ut h.cz d0x1 h.q.hX z0x2 d0x2 h.q.ha
      ·exact False.elim (WidePrice73.f5 fg73k6 1 d1x0 d3x3 d3x1 hg d2x0 d0x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 21 ζ cm h.q.he.2 d4x0 d3x0 h.b0 ef d2x0 ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d5x0 h.q.he.2 d2x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 22 ζ h.q.he.2 cm ie h.so d3x0 h.b0 d5x0 h.q.hi ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 0 ζ d3x0 h.so av d3x1 h.q.hv.2 h.b0 h.q.he.2 d1x0 h.pay.pole.1 un h.cz d0x1 h.q.hX z0x2 d0x2 d0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 1 ζ d1x0 d3x1 h.q.hv.2 d0x0 h.so h.b0 av h.q.he.2 h.pay.pole.1 un h.cz d0x1 h.q.hX z0x2 d0x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 2 ζ av d0x0 h.q.he.2 d3x1 d1x0 h.b0 h.so h.q.hv.2 h.pay.pole.1 un h.cz d0x1 h.q.hX z0x2 d0x2 d3x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 23 ζ hw ie h.q.he.2 her gr cm h.q.hi ut h.cz h.q.hL h.q.hX z0x2 d0x1 d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 23 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 24 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 25 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 24 ζ hw ie h.q.he.2 her gr ut cm h.q.hi h.cz h.q.hL h.q.hX z0x2 d0x1 z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 26 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 27 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 25 ζ hw ie h.q.he.2 her gr cm h.q.hi ut h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 27 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz d0x0 hX wax1 d0x1 lmu2 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 3 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz d0x0 hX wax1 d0x1 lmu2 hg
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 28 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 4 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 29 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 30 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz hg d2x0 wax1 d0x1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 5 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 ut h.cz hg wax1 d0x1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k24 31 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz cm wax1 xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 0 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz d0x1 hg wax1 d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 6 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut h.cz d0x1 hg wax1 d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 1 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 wax2 hg d0x1 d0x0 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 7 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax3 wax2 hg d0x1 d0x0 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 2 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 d0x0 hg d0x3 xmu2 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax3 d0x0 hg d0x3 xmu2 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 3 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 d1x0 hg xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 4 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz wax3 d2x0 hg wax1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 9 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 ut h.cz wax3 hg wax1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 5 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 cm xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 6 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz d0x1 wax3 hg d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 10 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut h.cz d0x1 wax3 hg d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 7 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 d0x1 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 11 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 ut h.cz hg d1x0 wax1 d0x1 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 8 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 d0x3 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 12 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 ut h.cz hg d1x0 wax1 d0x3 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 9 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 10 ζ h.so hk h.q.hv.2 wax0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz hg d2x0 d0x3 xmu lmu av wax3
      ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 11 ζ h.so hk h.q.he.2 lmu2 wax0 h.q.hc h.b0 d3x0 ut h.cz hg d1x0 d0x3 xmu2 h.q.hv.2 d2x0 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 26 ζ h.so hk h.q.hv.2 h.q.hi wax2 g0x0 h.b0 ie ut h.cz cm d0x3 wax1 d3x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 12 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz cm xmu2 wax3 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 13 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz d0x1 hg d0x0 wax3 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 13 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut h.cz d0x1 hg d0x0 wax3 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 14 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax1 hg wax0 d0x1 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 14 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax1 hg wax0 d0x1 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 15 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax1 hg wax0 d0x3 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 15 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax1 hg wax0 d0x3 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 16 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax1 d0x3 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 16 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax1 d0x3 wax0 hg d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 12 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz cm xmu2 wax2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 17 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz rv cm xmu wax2 lmu av d0x2
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 17 ζ h.so hk h.q.hv.2 h.q.hi d1x0 g0x0 h.b0 h.q.he.2 ut h.cz wax1 cm wax0 wax2 d3x0 d0x2
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 27 ζ re d4x0 h.q.hK g0x0 h.b0 h.so rv ut h.cz wax1 cm wax0 wax2 d0x2
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 18 ζ h.so h.q.hv.2 hk g0x0 h.b0 h.q.hi h.q.he.2 ut h.cz wax1 cm wax0 wax2 d5x0 d2x0 d0x2
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 1 vr h.q.he.2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 28 ζ d6x0 ie h.q.hi g0x0 h.b0 h.so ut h.cz wax1 cm wax0 wax2 hk h.q.he.2 d0x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 6 ζ hk h.q.hv.2 h.so rv d0x0 av h.b0 h.q.he.2 cm h.pay.pole.1 un h.cz y xmu2 y2 lmu2 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 7 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un h.cz y rv lmu2 xmu2 y2 av g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 8 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un h.cz rv y2 lmu y xmu av g0x0
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 18 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.b0 cm ut h.cz y y2 xmu2 d2x0 lmu2 d1x0 g0x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 19 ζ h.so d2x0 h.q.hv.2 h.q.hi y2 hk h.b0 h.q.he.2 ut h.cz d2x1 d3x1 rv xmu2 y d1x0 g0x0
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 20 ζ h.so d2x0 h.q.hv.2 h.q.hi d3x1 y2 h.b0 h.q.he.2 ut h.cz d2x1 hk d4x0 xmu2 y d1x0 d3x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 21 ζ d2x0 re d5x0 d4x1 y2 h.b0 h.so rv ut h.cz d2x1 d3x1 xmu2 y h.q.hK d3x0
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 1 vr h.q.he.2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 22 ζ d2x0 d6x0 ie h.q.hi d4x1 y2 h.b0 h.so ut h.cz d2x1 hk d3x1 xmu2 y h.q.he.2 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 23 ζ h.so d2x0 h.q.hv.2 h.q.hi d3x1 y2 h.b0 h.q.he.2 ut h.cz d2x1 hk rv xmu2 y d1x0 cm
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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k9 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k9 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k9 3 h.so h.q.hv.1 h.q.hv.2 h.b0 h.q.ha hg d2x0 high.eq wax0)
      ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x0 h.q.he.2 d2x0)
       ·exact False.elim (WidePrice73.f7 fg73k8 4 h.q.hv.1 h.so ie h.b0 d3x0 hw h.q.hv.2 wax0)
     ·exact False.elim (WidePrice73.f5 fg73k6 2 d1x3 d1x1 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 19 ζ h.q.he.2 high.eq h.so h.q.hv.2 h.q.hc h.b0 av hg h.pay.pole.1 un h.cz h.q.hL h.q.hX wax1 d0x1 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 20 ζ h.b0 high.eq h.so h.q.hv.2 h.q.hc h.q.he.2 d0x3 av h.pay.pole.1 un h.cz wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 21 ζ h.so av h.q.hv.2 high.eq h.q.hc h.b0 hg h.q.he.2 h.pay.pole.1 un h.cz h.q.hL wax1 wax2 d0x2 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 22 ζ av h.q.hv.2 high.w2 lm g0x0 h.q.he.2 cm high.eq d1x0 d2x0 h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x4)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 23 ζ h.q.hv.2 d2x0 h.q.he.2 lm high.eq g0x0 cm h.q.ha ut h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 24 ζ d2x0 high.w2 h.q.hi high.eq g0x0 cm h.q.he.2 ut h.cz wax1 h.q.hX wax2 d0x2 d2x1 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 25 ζ cm h.q.ha lm g0x0 h.q.he.2 d1x1 d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k7 2 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 26 ζ h.q.hi cm high.eq lm d1x1 g0x0 d1x2 ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 27 ζ d1x2 h.q.hi d1x1 high.eq g0x0 cm lm ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k3 21 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 22 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 8 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 13 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 17 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 20 d0x0 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 29 ζ h.q.hi h.q.hv.2 h.q.he.2 g0x0 high.w5 cm high.w2 ut h.cz h.q.hL h.q.hX y7 d0x1 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 30 ζ ge8 h.q.he.2 h.q.hv.2 h.q.hi g0x0 high.w5 cm high.w2 ut h.cz h.q.hL h.q.hX wax1 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 28 ζ av high.eq h.q.hv.2 g0x1 high.w2 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 29 ζ av g0x1 h.q.hv.2 high.w2 high.eq h.b0 h.q.he.2 h.so h.pay.pole.1 un h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 30 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.cz h.q.hL h.q.hX y y2 g0x0
theorem JoinG73p128x353aux:MixRules62 .aux 128 ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ 14654:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 29 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un h.cz z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 30 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x2 z0x3 d0x4 d0x3
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 31 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 0 ζ d0x1 h.pay.pole.1 ezr h.q.hc erz un h.q.hL h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 1 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ h.pay.pole.1 ezr h.q.hc erz un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f6 fg73k7 0 kwz d1x0 h.q.hv.1 ez z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 0 d4x0 d3x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 3 ζ d5x0 h.so d1x0 d2x0 h.q.hc h.b0 h.cz h.q.hL d0x1 z0x1 d0x2 h.q.he.2 d0x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (32) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 4 ζ d6x0 d1x0 d2x0 h.q.hc h.q.hK ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k20 31 ζ d2x0 h.q.he.2 d6x0 ay h.q.hc d4x1 h.q.hi ut h.cz h.q.hL d0x1 z0x1 d0x2 d5x0 d0x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ d1x0 d7x0 h.q.hc kz d2x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 6 ζ h.so d8x0 d7x0 d2x0 h.q.hc h.b0 ut h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
           ·exact False.elim (WidePrice73.f7 fg73k8 0 d6x0 h.so h.q.hv.1 d7x0 d8x0 h.b0 ez d0x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 7 ζ d2x0 ez d1x0 h.q.hi h.q.hc d6x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 31 ζ ez h.q.hi h.so d4x1 h.q.hc h.b0 d4x2 d2x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 0 ζ h.so d4x1 h.q.hc h.b0 d4x2 h.q.he.2 ut h.cz h.q.hL d0x1 z0x1 d0x2 d2x0 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 31 ζ ez h.q.hi h.so d4x1 h.q.hc h.b0 d4x2 d2x0 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 1 ζ h.q.he.2 d2x0 h.so d4x1 h.q.hc h.b0 d4x2 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 1 ζ h.q.he.2 d2x0 h.so d4x1 h.q.hc h.b0 d4x2 ut h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 8 ζ h.q.he.2 d1x0 d3x1 h.q.hc d3x4 d2x0 h.cz h.q.hL d0x1 z0x1 d0x2 um z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 9 ζ d3x0 ut h.q.hi h.q.hc h.b0 h.so d2x0 ez h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
      ·rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k6 0 d2x0 ve d3x1 d4x0 z0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 10 ζ ut d4x0 h.q.hi h.q.hc d3x0 d2x0 h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 11 ζ d0x1 ez kwz h.q.hc h.q.hi kz ut h.q.he.2 h.q.hL h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 12 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz ut h.cz h.q.hL h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 2 ζ h.q.hK d1x0 h.q.he.2 h.q.hi h.so h.q.hc h.b0 h.q.hv.2 ut h.cz h.q.hL h.q.hX z0x1 d0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 0 ζ z0x0 d1x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x1 hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 3 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 1 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d1x0 h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x2 hg
   ·exact False.elim (WidePrice73.f3 fg73k2 18 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 19 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 20 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 4 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d1x0 ut h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·rcases h.far1 hg more z0x0 with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (69) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f9 fg73k10 0 h.so z0x0 h.q.he.2 h.q.ha h.q.hv.2 h.b0 d5x0 d1x0 h.q.hv.1 hg)
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 k (57) with d8x0|d8x0
           ·rcases step53 k (56) with d9x0|d9x0
            ·exact False.elim (WidePrice73.f7 fg73k8 5 z0x0 d9x0 h.so h.q.hv.1 h.b0 ie h.q.hv.2 d5x0)
            ·rcases step53 i (0) with d10x0|d10x0
             ·exact False.elim (WidePrice73.f8 fg73k9 7 hg z0x0 d8x0 d10x0 h.q.ha h.so h.b0 h.q.hv.1 d1x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 5 ζ cm z0x0 d10x0 ie d6x0 h.q.he.2 ut h.cz h.q.hL d2x0 z0x1 d0x2 d9x0 d5x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 6 ζ cm z0x0 h.q.hi h.q.he.2 ut d6x0 d8x0 d4x0 h.cz h.q.hL d2x0 z0x1 d0x2 d5x0
          ·exact False.elim (WidePrice73.f9 fg73k10 3 hg z0x0 d7x2 h.q.hv.1 h.so h.b0 h.q.he.2 d1x0 d3x0 h.q.hv.2)
         ·exact False.elim (WidePrice73.f3 fg73k3 30 gr d3x0 h.q.he.2 d6x0)
         ·exact False.elim (WidePrice73.f3 fg73k3 31 gr h.q.he.2 d3x0 d6x0)
         ·exact False.elim (WidePrice73.f3 fg73k4 0 gr h.q.he.2 d3x0 d6x0)
       ·exact False.elim (WidePrice73.f6 fg73k7 7 d4x3 z0x0 h.q.he.2 d4x1 d1x0 d3x0 hg)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 7 ζ cm z0x0 h.q.he.2 ut d4x0 h.b0 h.so d5x0 h.cz h.q.hL d2x0 z0x1 d0x2 d3x0
        ·rcases step53 k (59) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f6 fg73k7 8 d5x3 z0x0 d6x0 d5x0 h.q.hi ie d3x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 8 ζ h.q.hi z0x0 h.q.hv.2 cm d4x0 h.q.he.2 d6x0 ut h.cz h.q.hL d2x0 z0x1 d0x2 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 2 ζ av z0x0 d4x1 d1x0 h.q.he.2 h.b0 h.so h.q.hv.2 h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 3 ζ d4x1 h.q.hv.2 h.so d1x0 z0x0 h.b0 h.q.he.2 av h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 4 ζ z0x0 h.q.hv.2 h.so d4x1 d1x0 h.b0 h.q.he.2 av h.pay.pole.1 un h.cz h.q.hL d2x0 z0x1 d0x2 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 5 ζ av z0x0 cm h.q.he.2 d1x0 h.b0 h.so h.q.hv.2 h.pay.pole.1 un h.cz h.q.hL h.q.hX z0x1 d0x2 d2x0
   ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 12 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 21 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 22 d0x1 z0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 9 ζ h.so d1x0 h.q.he.2 h.q.hi h.q.hc h.b0 hg h.q.hv.2 ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 k (64) with d5x0|d5x0
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 10 ζ her h.b0 ef d8x0 d4x0 cm d3x0 d5x0 ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 11 ζ h.q.he.2 d3x0 hw her d8x0 d4x0 cm ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f9 fg73k10 4 d7x0 h.q.hv.1 d1x0 d8x0 d5x0 h.b0 hg h.so ya z0x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 12 ζ cm d3x0 her d8x0 d4x0 hw ut h.cz d0x1 h.q.hX z0x2 d0x2 h.q.he.2 z0x0
         ·exact False.elim (WidePrice73.f4 fg73k5 0 d1x0 d6x2 hw hg d2x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 13 ζ d3x0 her h.q.hi d4x0 h.q.he.2 cm d5x0 ut h.cz d0x1 h.q.hX z0x2 d0x2 d0x0
       ·exact False.elim (WidePrice73.f2 fg73k1 4 d4x0 gr d2x0)
       ·exact False.elim (WidePrice73.f2 fg73k1 5 gr d2x0 d4x0)
       ·exact False.elim (WidePrice73.f2 fg73k1 6 gr d2x0 d4x0)
      ·exact False.elim (WidePrice73.f5 fg73k6 1 d1x0 d3x3 d3x1 hg d2x0 d0x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 14 ζ cm h.q.he.2 d4x0 d3x0 h.b0 ef d2x0 ut h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d5x0 h.q.he.2 d2x0)
        ·rcases step53 k (66) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f6 fg73k7 9 ie h.q.hi d6x0 d4x3 d5x0 d4x0 z0x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 15 ζ h.q.he.2 cm ie d6x0 d3x0 d5x0 h.q.hi ut h.cz d0x1 h.q.hX z0x2 d0x2 d0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 6 ζ d3x0 h.so av d3x1 h.q.hv.2 h.b0 h.q.he.2 d1x0 h.pay.pole.1 un h.cz d0x1 h.q.hX z0x2 d0x2 d0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 7 ζ d1x0 d3x1 h.q.hv.2 d0x0 h.so h.b0 av h.q.he.2 h.pay.pole.1 un h.cz d0x1 h.q.hX z0x2 d0x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 8 ζ av d0x0 h.q.he.2 d3x1 d1x0 h.b0 h.so h.q.hv.2 h.pay.pole.1 un h.cz d0x1 h.q.hX z0x2 d0x2 d3x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 16 ζ hw ie h.q.he.2 her gr cm h.q.hi ut h.cz h.q.hL h.q.hX z0x2 d0x1 d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 23 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 24 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 25 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 17 ζ hw ie h.q.he.2 her gr ut cm h.q.hi h.cz h.q.hL h.q.hX z0x2 d0x1 z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 26 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 27 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 18 ζ hw ie h.q.he.2 her gr cm h.q.hi ut h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 24 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz d0x0 hX wax1 d0x1 lmu2 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 9 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz d0x0 hX wax1 d0x1 lmu2 hg
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 25 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 10 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 26 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 27 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz hg d2x0 wax1 d0x1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 11 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 ut h.cz hg wax1 d0x1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 28 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz cm wax1 xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 29 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz d0x1 hg wax1 d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 12 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut h.cz d0x1 hg wax1 d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 30 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 wax2 hg d0x1 d0x0 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 13 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax3 wax2 hg d0x1 d0x0 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k25 31 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 d0x0 hg d0x3 xmu2 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 14 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax3 d0x0 hg d0x3 xmu2 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 0 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 d1x0 hg xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 1 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz wax3 d2x0 hg wax1 wax0 av d0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 15 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 ut h.cz wax3 hg wax1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 2 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax3 cm xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 3 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz d0x1 wax3 hg d0x0 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 16 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut h.cz d0x1 wax3 hg d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 4 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 d0x1 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 17 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 ut h.cz hg d1x0 wax1 d0x1 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 5 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 wax1 d0x3 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 18 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 ut h.cz hg d1x0 wax1 d0x3 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 6 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 19 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 ut h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 7 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz cm xmu2 wax3 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 8 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz d0x1 hg d0x0 wax3 wax0 av d0x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 20 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut h.cz d0x1 hg d0x0 wax3 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 9 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax1 hg wax0 d0x1 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 21 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax1 hg wax0 d0x1 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 10 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax1 hg wax0 d0x3 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 22 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax1 hg wax0 d0x3 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 11 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz wax1 d0x3 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 23 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut h.cz wax1 d0x3 wax0 hg d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 7 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un h.cz cm xmu2 wax2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 12 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un h.cz rv cm xmu wax2 lmu av d0x2
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 24 ζ h.so hk h.q.hv.2 h.q.hi d1x0 g0x0 h.b0 h.q.he.2 ut h.cz wax1 cm wax0 wax2 d3x0 d0x2
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 25 ζ h.so h.q.hv.2 d4x0 hk g0x0 h.b0 h.q.he.2 ut h.cz wax1 cm wax0 wax2 d5x0 d2x0 d0x2
         ·rcases step53 k (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 19 ζ re h.q.hv.1 d7x0 hk g0x0 h.b0 h.so ut h.cz wax1 cm wax0 wax2 d6x0 d0x2
           ·rcases step53 k (-1) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f7 fg73k8 6 hk re h.q.hv.2 ie h.b0 d8x0 h.so h.q.hv.1)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 20 ζ d8x0 re ie g0x0 hk ut h.cz wax1 cm wax0 wax2 d7x0 h.q.he.2 d0x2
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 21 ζ hk re d4x0 g0x0 h.q.hi ut h.cz wax1 cm wax0 wax2 d6x0 h.q.he.2 d0x2
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 26 ζ h.so h.q.hv.2 hk g0x0 h.b0 h.q.hi h.q.he.2 ut h.cz wax1 cm wax0 wax2 d5x0 d2x0 d0x2
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 1 vr h.q.he.2 d6x0)
          ·rcases step53 k (2) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f6 fg73k7 10 d4x3 d6x0 d7x0 h.q.hi ie hk d4x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 22 ζ d6x0 h.q.he.2 g0x0 hk d4x0 h.q.hi h.cz wax1 cm wax0 wax2 d7x0 ut d0x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 9 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm h.pay.pole.1 un h.cz y hX xmu2 y2 lmu2 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 10 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un h.cz y rv lmu2 xmu2 y2 av g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k27 11 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un h.cz rv y2 lmu y xmu av g0x0
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 13 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.b0 cm ut h.cz y y2 xmu2 d2x0 lmu2 d1x0 g0x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 14 ζ h.so d2x0 h.q.hv.2 h.q.hi y2 hk h.b0 h.q.he.2 ut h.cz d2x1 d3x1 rv xmu2 y d1x0 g0x0
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 15 ζ h.so d2x0 h.q.hv.2 h.q.hi d3x1 y2 h.b0 h.q.he.2 ut h.cz d2x1 hk d4x0 xmu2 y d1x0 d3x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (-1) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f7 fg73k8 2 h.q.hv.2 re h.q.hv.1 h.b0 h.so hk d6x0 ie)
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 16 ζ d2x0 re h.q.hv.1 d7x0 d4x1 y2 h.b0 h.so d8x0 ut h.cz d2x1 d3x1 xmu2 y hk d3x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 17 ζ hk d2x0 re d5x0 d4x1 y2 h.q.hi ut h.cz d2x1 d8x0 d3x1 xmu2 y h.q.he.2 d3x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 18 ζ d2x0 re d6x0 d4x1 y2 h.q.he.2 hk ut h.cz d2x1 d7x0 d3x1 xmu2 y ie d3x0
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 1 vr h.q.he.2 d6x0)
         ·rcases step53 k (2) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f6 fg73k7 10 d5x3 d6x0 d7x0 h.q.hi ie hk d5x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 19 ζ d2x0 d6x0 h.q.he.2 d4x1 y2 hk d5x0 h.q.hi h.cz d2x1 d7x0 d3x1 xmu2 y ut d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k26 20 ζ h.so d2x0 h.q.hv.2 h.q.hi d3x1 y2 h.b0 h.q.he.2 ut h.cz d2x1 hk rv xmu2 y d1x0 cm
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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k9 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k9 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k9 3 h.so h.q.hv.1 h.q.hv.2 h.b0 h.q.ha hg d2x0 high.eq wax0)
      ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x0 h.q.he.2 d2x0)
       ·exact False.elim (WidePrice73.f7 fg73k8 4 h.q.hv.1 h.so ie h.b0 d3x0 hw h.q.hv.2 wax0)
     ·exact False.elim (WidePrice73.f5 fg73k6 2 d1x3 d1x1 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 27 ζ h.q.he.2 high.eq h.so h.q.hv.2 h.q.hc h.b0 av hg h.pay.pole.1 un h.cz h.q.hL h.q.hX wax1 d0x1 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 28 ζ h.b0 high.eq h.so h.q.hv.2 h.q.hc h.q.he.2 d0x3 av h.pay.pole.1 un h.cz wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 29 ζ h.so av h.q.hv.2 high.eq h.q.hc h.b0 hg h.q.he.2 h.pay.pole.1 un h.cz h.q.hL wax1 wax2 d0x2 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 30 ζ av h.q.hv.2 high.w2 lm g0x0 h.q.he.2 cm high.eq d1x0 d2x0 h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x4)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k21 31 ζ h.q.hv.2 d2x0 h.q.ha lm high.eq g0x0 cm h.q.he.2 ut h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k22 0 ζ d2x0 high.w2 h.q.hi high.eq g0x0 cm h.q.he.2 ut h.cz wax1 h.q.hX wax2 d0x2 d2x1 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k22 1 ζ cm h.q.ha lm g0x0 h.q.he.2 d1x1 d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k7 2 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k22 2 ζ h.q.he.2 cm high.eq lm d1x1 g0x0 d1x2 ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k22 3 ζ d1x2 h.q.he.2 d1x1 high.eq g0x0 cm lm ut h.cz wax1 h.q.hX wax2 d0x2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k3 21 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 22 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k2 28 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 8 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 13 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 17 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 20 d0x0 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 23 ζ h.q.hi h.q.hv.2 h.q.he.2 g0x0 high.w5 cm high.w2 ut h.cz h.q.hL h.q.hX y7 d0x1 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 24 ζ ge8 h.q.he.2 h.q.hv.2 h.q.hi g0x0 high.w5 cm high.w2 ut h.cz h.q.hL h.q.hX wax1 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k22 4 ζ av high.eq h.q.hv.2 g0x1 high.w2 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k22 5 ζ av g0x1 h.q.hv.2 high.w2 high.eq h.b0 h.q.he.2 h.so h.pay.pole.1 un h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k22 6 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.cz h.q.hL h.q.hX y y2 g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
