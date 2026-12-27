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
private noncomputable def fg73r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r2:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.mul (4) (.k 128)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.lt (.v 0) (.mul (4) (.k 128))
private noncomputable def fg73r5:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fg73r6:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def fg73r7:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def fg73r8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r9:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r10:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r11:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r12:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 64))
private noncomputable def fg73r14:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def fg73r15:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 63))
private noncomputable def fg73r16:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 0)
private noncomputable def fg73r17:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 57))
private noncomputable def fg73r18:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 0)
private noncomputable def fg73r19:FQ.R:=.eq (.v 0) (.mul (2) (.k 128))
private noncomputable def fg73r20:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def fg73r21:FQ.R:=.le (.v 1) (.k 129)
private noncomputable def fg73r22:FQ.R:=.eq (.v 0) (.mul (3) (.k 128))
private noncomputable def fg73r23:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 1)
private noncomputable def fg73r24:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 64))
private noncomputable def fg73r25:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 57))
private noncomputable def fg73r26:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 1)
private noncomputable def fg73r27:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 1)
private noncomputable def fg73r28:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 128))
private noncomputable def fg73r29:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r30:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def fg73r31:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r32:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r33:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r34:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r35:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r36:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r37:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 2)) (.k 0)
private noncomputable def fg73r38:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r39:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r40:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r42:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r43:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (0) (.k 128))
private noncomputable def fg73r45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (1) (.k 128))
private noncomputable def fg73r46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (4) (.k 128))
private noncomputable def fg73r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (5) (.k 128))
private noncomputable def fg73r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.k 128))
private noncomputable def fg73r50:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r51:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r52:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r53:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def fg73r54:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def fg73r55:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def fg73r56:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fg73r57:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 1)) (.add (.v 2) (.v 3))
private noncomputable def fg73r58:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def fg73r59:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r60:FQ.R:=.le (.v 3) (.k 129)
private noncomputable def fg73r61:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r62:FQ.R:=.le (.v 1) (.k 682)
private noncomputable def fg73r63:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 1))
private noncomputable def fg73r64:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def fg73r65:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def fg73r66:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 1) (.v 4))
private noncomputable def fg73r67:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 0)
private noncomputable def fg73r68:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 0))
private noncomputable def fg73r69:FQ.R:=.eq (.v 3) (.k 1024)
private noncomputable def fg73r70:FQ.R:=.le (.v 4) (.k 853)
private noncomputable def fg73r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 0)) (.v 2))) (.mul (6) (.k 1024))
private noncomputable def fg73r72:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r73:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r74:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def fg73r75:FQ.R:=.le (.v 0) (.k 682)
private noncomputable def fg73r76:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 4)) (.v 3)) (.v 0))
private noncomputable def fg73r77:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 0) (.v 2))
private noncomputable def fg73r78:FQ.R:=.le (.v 0) (.k 1109)
private noncomputable def fg73r79:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 1)
private noncomputable def fg73r80:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 1))
private noncomputable def fg73r81:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 4)))
private noncomputable def fg73r82:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r83:FQ.R:=.le (.v 2) (.k 116)
private noncomputable def fg73r84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 2)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r85:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r86:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fg73r87:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 4)) (.v 3)) (.v 2))
private noncomputable def fg73r88:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r89:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r90:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 0))
private noncomputable def fg73r91:FQ.R:=.le (.v 3) (.k 116)
private noncomputable def fg73r92:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def fg73r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (3) (.k 128))
private noncomputable def fg73r94:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 2))
private noncomputable def fg73r95:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r96:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r97:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r98:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fg73r99:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 1)
private noncomputable def fg73r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (2) (.k 128))
private noncomputable def fg73r101:FQ.R:=.le (.v 0) (.k 115)
private noncomputable def fg73r102:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 0)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r103:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r104:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 4)) (.v 3)) (.v 0))
private noncomputable def fg73r105:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 1)
private noncomputable def fg73r106:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 2))
private noncomputable def fg73r107:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r108:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 0)
private noncomputable def fg73r109:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 4))
private noncomputable def fg73r110:FQ.R:=.le (.v 4) (.k 257)
private noncomputable def fg73r111:FQ.R:=.eq (.v 3) (.mul (3) (.k 128))
private noncomputable def fg73r112:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 2))) (.mul (16) (.k 128))
private noncomputable def fg73r113:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def fg73r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 1024)
private noncomputable def fg73r115:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul (2) (.k 563))
private noncomputable def fg73r116:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r117:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r118:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 5)) (.add (.v 3) (.v 2))
private noncomputable def fg73r119:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r120:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r121:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r122:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r123:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r124:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 340))
private noncomputable def fg73r125:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r126:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r127:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r128:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.sub (.add (.mul (3) (.v 2)) (.v 4)) (.mul (2) (.v 5)))
private noncomputable def fg73r129:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r130:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r131:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fg73r132:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r133:FQ.R:=.le (.v 0) (.k 2)
private noncomputable def fg73r134:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r135:FQ.R:=.le (.add (.v 4) (.v 5)) (.v 3)
private noncomputable def fg73r136:FQ.R:=.eq (.v 0) (.sub (.v 2) (.v 1))
private noncomputable def fg73r137:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 358))
private noncomputable def fg73r138:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (5) (.k 1024))
private noncomputable def fg73r139:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r140:FQ.R:=.le (.add (.v 2) (.v 3)) (.k 1)
private noncomputable def fg73r141:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 340))
private noncomputable def fg73r142:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 5))
private noncomputable def fg73r143:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 341))
private noncomputable def fg73r144:FQ.R:=.le (.add (.v 4) (.v 5)) (.k 1)
private noncomputable def fg73r145:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 3))
private noncomputable def fg73r146:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r147:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.k 0)
private noncomputable def fg73r148:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 0)))
private noncomputable def fg73r149:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 3)
private noncomputable def fg73r150:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r151:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 2)
private noncomputable def fg73r152:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r153:FQ.R:=.le (.add (.v 3) (.v 5)) (.k 1)
private noncomputable def fg73r154:FQ.R:=.le (.k 1024) (.v 1)
private noncomputable def fg73r155:FQ.R:=.le (.sub (.v 0) (.v 4)) (.mul (2) (.k 340))
private noncomputable def fg73r156:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def fg73r157:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 1023))
private noncomputable def fg73r158:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 4) (.v 1))) (.v 0))
private noncomputable def fg73r159:FQ.R:=.eq (.v 5) (.mul (3) (.k 1024))
private noncomputable def fg73r160:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 51))
private noncomputable def fg73r161:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r162:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fg73r163:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 2))
private noncomputable def fg73r164:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 2)) (.v 4))) (.mul (4) (.k 128))
private noncomputable def fg73r165:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def fg73r166:FQ.R:=.le (.sub (.v 2) (.v 5)) (.mul (2) (.k 127))
private noncomputable def fg73r167:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def fg73r168:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r169:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 127))
private noncomputable def fg73r170:FQ.R:=.eq (.v 5) (.mul (3) (.k 128))
private noncomputable def fg73r171:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fg73r172:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.mul (4) (.v 0)))
private noncomputable def fg73r173:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 1)) (.v 5)) (.sub (.add (.mul (3) (.v 1)) (.v 0)) (.mul (2) (.v 2)))
private noncomputable def fg73r174:FQ.R:=.le (.v 0) (.k 257)
private noncomputable def fg73r175:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fg73r176:FQ.R:=.eq (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r177:FQ.R:=.le (.add (.v 3) (.v 5)) (.v 4)
private noncomputable def fg73r178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 128)
private noncomputable def fg73r179:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul (2) (.k 70))
private noncomputable def fg73r180:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 0)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r181:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fg73r182:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 5)
private noncomputable def fg73r183:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r185:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r186:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 51))
private noncomputable def fg73r187:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (4) (.k 128))
private noncomputable def fg73r189:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r190:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 3)
private noncomputable def fg73r191:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 3))
private noncomputable def fg73r192:FQ.R:=.le (.v 2) (.k 86)
private noncomputable def fg73r193:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r194:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r195:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r196:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 42))
private noncomputable def fg73r197:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 127))
private noncomputable def fg73r198:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r199:FQ.R:=.le (.v 3) (.k 66)
private noncomputable def fg73r200:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def fg73r201:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r202:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r203:FQ.R:=.eq (.v 5) (.sub (.v 3) (.v 6))
private noncomputable def fg73r204:FQ.R:=.le (.v 5) (.neg (.k 1))
private noncomputable def fg73r205:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r206:FQ.R:=.le (.mul (2) (.add (.k 357) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fg73r207:FQ.R:=.le (.v 3) (.k 664)
private noncomputable def fg73r208:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 6)
private noncomputable def fg73r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (5) (.k 1024))
private noncomputable def fg73r210:FQ.R:=.le (.v 0) (.k 853)
private noncomputable def fg73r211:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r212:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r213:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 1))) (.v 6))
private noncomputable def fg73r214:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 2))) (.mul (6) (.k 1024))
private noncomputable def fg73r215:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 5))
private noncomputable def fg73r216:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.mul (4) (.v 0)))
private noncomputable def fg73r217:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul (2) (.k 341))
private noncomputable def fg73r218:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r219:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 2)))
private noncomputable def fg73r220:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.mul (4) (.v 5)))
private noncomputable def fg73r221:FQ.R:=.le (.sub (.v 3) (.v 6)) (.mul (2) (.k 341))
private noncomputable def fg73r222:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1024))
private noncomputable def fg73r223:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 0))
private noncomputable def fg73r224:FQ.R:=.eq (.v 6) (.mul (3) (.k 1024))
private noncomputable def fg73r225:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def fg73r226:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 128))
private noncomputable def fg73r227:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 3))
private noncomputable def fg73r228:FQ.R:=.eq (.v 6) (.mul (3) (.k 128))
private noncomputable def fg73r229:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 0)))
private noncomputable def fg73r230:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def fg73r231:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 3))
private noncomputable def fg73r232:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 0))
private noncomputable def fg73r233:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.mul (4) (.v 1)))
private noncomputable def fg73r234:FQ.R:=.le (.v 0) (.k 116)
private noncomputable def fg73r235:FQ.R:=.le (.add (.v 1) (.v 2)) (.v 3)
private noncomputable def fg73r236:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 0) (.v 3))
private noncomputable def fg73r237:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 1))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r238:FQ.R:=.le (.v 5) (.k 70)
private noncomputable def fg73r239:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 6))) (.mul (3) (.k 128))
private noncomputable def fg73r240:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def fg73r241:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r242:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def fg73r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r244:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 128))
private noncomputable def fg73r245:FQ.R:=.eq (.v 0) (.sub (.v 1) (.v 2))
private noncomputable def fg73r246:FQ.R:=.le (.v 3) (.v 1)
private noncomputable def fg73r247:FQ.R:=.le (.v 0) (.neg (.k 1))
private noncomputable def fg73r248:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 4))) (.v 6)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r249:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 5))
private noncomputable def fg73r250:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def fg73r251:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def fg73r252:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 6)) (.k 1)) (.v 5)) (.v 3)) (.k 0)
private noncomputable def fg73r253:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 6)
private noncomputable def fg73r254:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.k 0)
private noncomputable def fg73r255:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 6))
private noncomputable def fg73r256:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r257:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r258:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r259:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r260:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 1024))
private noncomputable def fg73r261:FQ.R:=.le (.k 1024) (.v 2)
private noncomputable def fg73r262:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r263:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def fg73r264:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r265:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r266:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r267:FQ.R:=.le (.k 1024) (.v 7)
private noncomputable def fg73r268:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 7)))
private noncomputable def fg73r269:FQ.R:=.le (.sub (.v 3) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r270:FQ.R:=.le (.v 5) (.k 852)
private noncomputable def fg73r271:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 6))) (.v 7))
private noncomputable def fg73r272:FQ.R:=.eq (.v 2) (.k 1024)
private noncomputable def fg73r273:FQ.R:=.le (.add (.v 6) (.v 0)) (.k 1)
private noncomputable def fg73r274:FQ.R:=.le (.add (.v 6) (.v 0)) (.v 7)
private noncomputable def fg73r275:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def fg73r276:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fg73r277:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 0))
private noncomputable def fg73r278:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 7))) (.v 2))
private noncomputable def fg73r279:FQ.R:=.le (.add (.v 7) (.v 6)) (.v 2)
private noncomputable def fg73r280:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 0))
private noncomputable def fg73r281:FQ.R:=.le (.v 6) (.k 852)
private noncomputable def fg73r282:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r283:FQ.R:=.eq (.v 1) (.k 1024)
private noncomputable def fg73r284:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def fg73r285:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fg73r286:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 341))
private noncomputable def fg73r287:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 6) (.v 1))) (.v 5))
private noncomputable def fg73r288:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 7))) (.v 6)
private noncomputable def fg73r289:FQ.R:=.le (.sub (.v 3) (.mul (2) (.v 7))) (.mul (4) (.k 0))
private noncomputable def fg73r290:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r291:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r292:FQ.R:=.le (.add (.v 3) (.v 7)) (.v 4)
private noncomputable def fg73r293:FQ.R:=.le (.add (.v 3) (.v 7)) (.k 1)
private noncomputable def fg73r294:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 6))) (.mul (6) (.k 1024))
private noncomputable def fg73r295:FQ.R:=.le (.v 1) (.k 853)
private noncomputable def fg73r296:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r297:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r298:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 6)) (.v 7))
private noncomputable def fg73r299:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 7)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fg73r300:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 7)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def fg73r301:FQ.R:=.le (.v 5) (.k 1108)
private noncomputable def fg73r302:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 6)))
private noncomputable def fg73r303:FQ.R:=.le (.v 1) (.k 1109)
private noncomputable def fg73r304:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 1) (.v 7)) (.v 5)))
private noncomputable def fg73r305:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 5)))
private noncomputable def fg73r306:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 7)) (.v 3)) (.k 0)
private noncomputable def fg73r307:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 0))
private noncomputable def fg73r308:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1)))
private noncomputable def fg73r309:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fg73r310:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 1))
private noncomputable def fg73r311:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 7))) (.v 3))
private noncomputable def fg73r312:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 3)
private noncomputable def fg73r313:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 0))
private noncomputable def fg73r314:FQ.R:=.le (.v 2) (.k 1108)
private noncomputable def fg73r315:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 6))
private noncomputable def fg73r316:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def fg73r317:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r318:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 7)))
private noncomputable def fg73r319:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r320:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r321:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r322:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r323:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r324:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r325:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def fg73r326:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 7))
private noncomputable def fg73r327:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 7)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 2))) (.v 0))
private noncomputable def fg73r328:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 0))) (.v 2))
private noncomputable def fg73r329:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r330:FQ.R:=.le (.sub (.v 5) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r331:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r332:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 7)))
private noncomputable def fg73r333:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r334:FQ.R:=.le (.add (.v 3) (.v 6)) (.v 4)
private noncomputable def fg73r335:FQ.R:=.le (.add (.v 3) (.v 6)) (.k 1)
private noncomputable def fg73r336:FQ.R:=.le (.v 7) (.k 255)
private noncomputable def fg73r337:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 5))) (.mul (16) (.k 128))
private noncomputable def fg73r338:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 4)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r339:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 3))
private noncomputable def fg73r340:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 5) (.v 0))) (.v 2))
private noncomputable def fg73r341:FQ.R:=.le (.add (.v 4) (.v 5)) (.v 6)
private noncomputable def fg73r342:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 4))) (.v 6))
private noncomputable def fg73r343:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (16) (.k 128))
private noncomputable def fg73r344:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r345:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r346:FQ.R:=.le (.v 2) (.k 140)
private noncomputable def fg73r347:FQ.R:=.le (.v 0) (.k 114)
private noncomputable def fg73r348:FQ.R:=.le (.add (.v 6) (.v 5)) (.k 1)
private noncomputable def fg73r349:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r350:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r351:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fg73r352:FQ.R:=.le (.v 7) (.k 127)
private noncomputable def fg73r353:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fg73r354:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r355:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r356:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 6)
private noncomputable def fg73r357:FQ.R:=.le (.v 7) (.k 86)
private noncomputable def fg73r358:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 7)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 6) (.v 1))) (.v 3))
private noncomputable def fg73r359:FQ.R:=.le (.sub (.v 4) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r360:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r361:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 4)
private noncomputable def fg73r362:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r363:FQ.R:=.le (.v 5) (.k 116)
private noncomputable def fg73r364:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fg73r365:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 5))
private noncomputable def fg73r366:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 0)) (.v 3))) (.mul (3) (.k 128))
private noncomputable def fg73r367:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 0))
private noncomputable def fg73r368:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 1))) (.v 4)) (.sub (.mul (2) (.v 2)) (.v 3))
private noncomputable def fg73r369:FQ.R:=.le (.add (.v 5) (.v 0)) (.k 1)
private noncomputable def fg73r370:FQ.R:=.le (.v 6) (.k 255)
private noncomputable def fg73r371:FQ.R:=.eq (.v 2) (.mul (3) (.k 128))
private noncomputable def fg73r372:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 7))
private noncomputable def fg73r373:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 7)
private noncomputable def fg73r374:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 1))) (.mul (16) (.k 128))
private noncomputable def fg73r375:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fg73r376:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (16) (.k 128))
private noncomputable def fg73r377:FQ.R:=.eq (.v 7) (.mul (3) (.k 128))
private noncomputable def fg73r378:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 5)) (.v 6))
private noncomputable def fg73r379:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fg73r380:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r381:FQ.R:=.le (.add (.mul (2) (.v 8)) (.v 7)) (.add (.v 3) (.v 2))
private noncomputable def fg73r382:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul (2) (.k 562))
private noncomputable def fg73r383:FQ.R:=.le (.k 1024) (.v 8)
private noncomputable def fg73r384:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r385:FQ.R:=.le (.sub (.v 8) (.v 5)) (.mul (2) (.k 357))
private noncomputable def fg73r386:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 1024))
private noncomputable def fg73r387:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 358))
private noncomputable def fg73r388:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 3))
private noncomputable def fg73r389:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def fg73r390:FQ.R:=.le (.add (.v 4) (.v 2)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.mul (3) (.v 1))) (.mul (4) (.v 0))) (.v 2)) (.v 7)) (.v 1))
private noncomputable def fg73r391:FQ.R:=.le (.v 8) (.k 665)
private noncomputable def fg73r392:FQ.R:=.le (.v 6) (.k 665)
private noncomputable def fg73r393:FQ.R:=.le (.sub (.v 3) (.v 8)) (.mul (2) (.k 358))
private noncomputable def fg73r394:FQ.R:=.le (.add (.v 8) (.v 7)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 6)) (.v 0)) (.mul (3) (.v 5))) (.mul (4) (.v 4))) (.v 7)) (.v 2)) (.v 5))
private noncomputable def fg73r395:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fg73r396:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def fg73r397:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul (2) (.k 358))
private noncomputable def fg73r398:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r399:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fg73r400:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (5) (.k 1024))
private noncomputable def fg73r401:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 1))
private noncomputable def fg73r402:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 358))
private noncomputable def fg73r403:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 0)) (.v 3)) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6)))
private noncomputable def fg73r404:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 1))) (.mul (5) (.k 1024))
private noncomputable def fg73r405:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 0))
private noncomputable def fg73r406:FQ.R:=.le (.add (.v 5) (.v 4)) (.k 1)
private noncomputable def fg73r407:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (5) (.k 1024))
private noncomputable def fg73r408:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 0)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r409:FQ.R:=.le (.sub (.v 4) (.v 8)) (.mul (2) (.k 50))
private noncomputable def fg73r410:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (4) (.k 128))
private noncomputable def fg73r411:FQ.R:=.le (.v 0) (.k 102)
private noncomputable def fg73r412:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r413:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 0))
private noncomputable def fg73r414:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 7))) (.v 5)) (.sub (.mul (2) (.v 8)) (.v 2))
private noncomputable def fg73r415:FQ.R:=.le (.add (.v 7) (.v 6)) (.v 1)
private noncomputable def fg73r416:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (4) (.k 128))
private noncomputable def fg73r417:FQ.R:=.le (.add (.v 1) (.v 2)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 4)) (.mul (3) (.v 5))) (.mul (4) (.v 6))) (.v 2)) (.v 7)) (.v 5))
private noncomputable def fg73r418:FQ.R:=.le (.sub (.v 8) (.v 1)) (.mul (2) (.k 57))
private noncomputable def fg73r419:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r420:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 0)) (.v 7)) (.v 8))
private noncomputable def fg73r421:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 3))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r422:FQ.R:=.le (.add (.v 3) (.v 2)) (.k 1)
private noncomputable def fg73r423:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fg73r424:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fg73r425:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 8)) (.v 7)) (.v 0))
private noncomputable def fg73r426:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fg73r427:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r428:FQ.R:=.le (.add (.v 4) (.v 3)) (.v 6)
private noncomputable def fg73r429:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 7)) (.v 8)) (.v 1))
private noncomputable def fg73r430:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 1) (.v 6))
private noncomputable def fg73r431:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fg73r432:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r433:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r434:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def fg73r435:FQ.R:=.le (.v 8) (.k 116)
private noncomputable def fg73r436:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 128))
private noncomputable def fg73r437:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r438:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (3) (.k 128))
private noncomputable def fg73r439:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fg73r440:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 8)) (.v 6))
private noncomputable def fg73r441:FQ.R:=.le (.v 6) (.k 116)
private noncomputable def fg73r442:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def fg73r443:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r444:FQ.R:=.le (.add (.mul (2) (.v 3)) (.v 0)) (.add (.v 4) (.v 5))
private noncomputable def fg73r445:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r446:FQ.R:=.le (.v 7) (.k 64)
private noncomputable def fg73r447:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r448:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 6))) (.v 8)) (.sub (.mul (2) (.v 7)) (.v 4))
private noncomputable def fg73r449:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fg73r450:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 4)))
private noncomputable def fg73r451:FQ.R:=.le (.add (.v 3) (.v 4)) (.v 5)
private noncomputable def fg73r452:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 3))) (.v 6)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r453:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 1) (.v 5))
private noncomputable def fg73r454:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 7)) (.v 4)) (.k 1)) (.v 8)) (.v 6)) (.sub (.add (.mul (3) (.v 8)) (.v 0)) (.mul (2) (.v 1)))
private noncomputable def fg73r455:FQ.R:=.le (.v 7) (.k 116)
private noncomputable def fg73r456:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r457:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def fg73r458:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 0))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r459:FQ.R:=.le (.v 5) (.k 256)
private noncomputable def fg73r460:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 8))
private noncomputable def fg73r461:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r462:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (16) (.k 128))
private noncomputable def fg73r463:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def fg73r464:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 0))) (.v 2))
private noncomputable def fg73r465:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 8))
private noncomputable def fg73r466:FQ.R:=.eq (.v 8) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 4))
private noncomputable def fg73r467:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8))) (.mul (16) (.k 128))
private noncomputable def fg73r468:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fg73r469:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 8)) (.v 0)) (.mul (2) (.v 1)))
private noncomputable def fg73r470:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 7)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 1))) (.v 8))
private noncomputable def fg73r471:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (16) (.k 128))
private noncomputable def fg73r472:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2094931868703832064) (.sub (.v 0) (.v 1))) (.mul (2094931868703832064) (.v 1))) (.mul (-5898343508365637632) (.v 2))) (.mul (1294326688974542644) (.v 3))) (.mul (1654845065208276172) (.sub (.v 4) (.v 5)))) (.mul (-2949171754182818816) (.v 6))) (.mul (-800605179729289420) (.sub (.v 7) (.v 5)))) (.mul (54420533233798232) (.v 8))) (.mul (83740001551829165) (.v 9))) (.mul (59960417672951624) (.v 10))) (.k 0)
private noncomputable def fg73r473:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r474:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r475:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r476:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r477:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r478:FQ.R:=.le (.neg (.k 1024)) (.v 9)
private noncomputable def fg73r479:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 10)
private noncomputable def fg73r480:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def fg73r481:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 10)
private noncomputable def fg73r482:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def fg73r483:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 10)
private noncomputable def fg73r484:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r485:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r486:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r487:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r488:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r489:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 10)
private noncomputable def fg73r490:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r491:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def fg73r492:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1871996560201537536) (.sub (.v 0) (.v 1))) (.mul (-5251474460037371904) (.v 2))) (.mul (1157787829683142320) (.v 3))) (.mul (1467949400335543632) (.sub (.v 4) (.v 5)))) (.mul (-2625737230018685952) (.v 6))) (.mul (-714208730518395216) (.sub (.v 7) (.v 5)))) (.mul (47620012528588093) (.v 8))) (.mul (376870334908574208) (.v 9))) (.mul (73755347806292022) (.v 10))) (.mul (53465871993417936) (.v 11))) (.k 0)
private noncomputable def fg73r493:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r494:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r495:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r496:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r497:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r498:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r499:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def fg73r500:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r501:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r502:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r503:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r504:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r505:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r506:FQ.R:=.le (.neg (.k 1024)) (.v 10)
private noncomputable def fg73r507:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 11)
private noncomputable def fg73r508:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 11)
private noncomputable def fg73r509:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 11)
private noncomputable def fg73r510:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def fg73r511:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2094931868703832064) (.sub (.v 0) (.v 1))) (.mul (2094931868703832064) (.v 1))) (.mul (-5898343508365637632) (.v 2))) (.mul (1294326688974542644) (.v 3))) (.mul (1654845065208276172) (.sub (.v 4) (.v 5)))) (.mul (-2949171754182818816) (.v 6))) (.mul (-800605179729289420) (.sub (.v 7) (.v 5)))) (.mul (54420533233798232) (.v 8))) (.mul (1353196581775112192) (.v 6))) (.mul (-874603765263881276) (.v 9))) (.mul (83740001551829165) (.v 10))) (.mul (59960417672951624) (.v 11))) (.k 0)
private noncomputable def fg73r512:FQ.R:=.le (.sub (.mul (2) (.v 9)) (.v 0)) (.v 4)
private noncomputable def fg73r513:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r514:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 11)
private noncomputable def fg73r515:FQ.R:=.le (.k 1024) (.v 9)
private noncomputable def fg73r516:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r517:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def fg73r518:FQ.R:=.le (.v 9) (.v 4)
private noncomputable def fg73r519:FQ.R:=.le (.sub (.v 9) (.k 1024)) (.v 8)
private noncomputable def fg73r520:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 11)
private noncomputable def fg73r521:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r522:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r523:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r524:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r525:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r526:FQ.R:=.eq (.v 9) (.k 1024)
private noncomputable def fg73r527:FQ.R:=.le (.mul (4) (.k 1024)) (.v 10)
private noncomputable def fg73r528:FQ.R:=.le (.mul (9) (.k 1024)) (.v 11)
private noncomputable def fg73r529:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r530:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r531:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r532:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r533:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fg73r534:FQ.R:=.le (.mul (2) (.add (.k 357) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r535:FQ.R:=.le (.add (.k 664) (.k 1)) (.v 3)
private noncomputable def fg73r536:FQ.R:=.le (.mul (0) (.k 1024)) (.v 11)
private noncomputable def fg73r537:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def fg73r538:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r539:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def fg73r540:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r541:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def fg73r542:FQ.R:=.le (.add (.k 1108) (.k 1)) (.v 3)
private noncomputable def fg73r543:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 1024))
private noncomputable def fg73r544:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r545:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r546:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 9)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r547:FQ.R:=.le (.mul (17) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r548:FQ.R:=.eq (.v 9) (.mul (3) (.k 1024))
private noncomputable def fg73r549:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 11)
private noncomputable def fg73r550:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (118392192) (.sub (.v 0) (.v 1))) (.mul (18188928) (.v 1))) (.mul (-291022848) (.v 2))) (.mul (65975904) (.v 3))) (.mul (79535520) (.sub (.v 4) (.v 5)))) (.mul (-145511424) (.v 6))) (.mul (-52416288) (.sub (.v 7) (.v 5)))) (.mul (8885753) (.v 8))) (.mul (13559616) (.v 9))) (.mul (3732075) (.v 10))) (.mul (2061747) (.v 11))) (.k 0)
private noncomputable def fg73r551:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r552:FQ.R:=.le (.mul (-2) (.k 128)) (.v 10)
private noncomputable def fg73r553:FQ.R:=.le (.mul (-4) (.k 128)) (.v 11)
private noncomputable def fg73r554:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r555:FQ.R:=.le (.mul (-8) (.k 128)) (.v 11)
private noncomputable def fg73r556:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r557:FQ.R:=.le (.mul (-12) (.k 128)) (.v 11)
private noncomputable def fg73r558:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r559:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r560:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (264894705536) (.sub (.v 0) (.v 1))) (.mul (34793383680) (.v 1))) (.mul (-916998956544) (.v 2))) (.mul (224381111684) (.v 3))) (.mul (234118366588) (.sub (.v 4) (.v 5)))) (.mul (-458499478272) (.v 6))) (.mul (-5720210172) (.sub (.v 7) (.v 5)))) (.mul (98658987057) (.v 8))) (.mul (96802386368) (.v 9))) (.mul (37222950146) (.v 10))) (.mul (4336621127) (.v 11))) (.k 0)
private noncomputable def fg73r561:FQ.R:=.le (.neg (.k 128)) (.v 10)
private noncomputable def fg73r562:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (230101321856) (.sub (.v 0) (.v 1))) (.mul (34793383680) (.v 1))) (.mul (-916998956544) (.v 2))) (.mul (224381111684) (.v 3))) (.mul (234118366588) (.sub (.v 4) (.v 5)))) (.mul (-458499478272) (.v 6))) (.mul (-5720210172) (.sub (.v 7) (.v 5)))) (.mul (98658987057) (.v 8))) (.mul (114199078208) (.v 9))) (.mul (37222950146) (.v 10))) (.mul (4336621127) (.v 11))) (.k 0)
private noncomputable def fg73r563:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30080) (.sub (.v 0) (.v 1))) (.mul (30080) (.v 1))) (.mul (-73216) (.v 2))) (.mul (17248) (.v 3))) (.mul (19360) (.sub (.v 4) (.v 5)))) (.mul (-36608) (.v 6))) (.mul (-12832) (.sub (.v 7) (.v 5)))) (.mul (2537) (.v 8))) (.mul (958) (.v 9))) (.mul (557) (.v 10))) (.mul (84) (.v 11))) (.k 0)
private noncomputable def fg73r564:FQ.R:=.le (.mul (0) (.k 128)) (.v 11)
private noncomputable def fg73r565:FQ.R:=.le (.mul (-2) (.k 128)) (.v 9)
private noncomputable def fg73r566:FQ.R:=.le (.mul (-4) (.k 128)) (.v 10)
private noncomputable def fg73r567:FQ.R:=.le (.mul (-2) (.k 128)) (.v 11)
private noncomputable def fg73r568:FQ.R:=.le (.mul (-8) (.k 128)) (.v 10)
private noncomputable def fg73r569:FQ.R:=.le (.mul (-12) (.k 128)) (.v 10)
private noncomputable def fg73r570:FQ.R:=.le (.neg (.k 128)) (.v 9)
private noncomputable def fg73r571:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 11)
private noncomputable def fg73r572:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r573:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (177263177) (.sub (.v 0) (.v 1))) (.mul (177263177) (.v 1))) (.mul (-432076910) (.v 2))) (.mul (102297408) (.v 3))) (.mul (113741047) (.sub (.v 4) (.v 5)))) (.mul (-216038455) (.v 6))) (.mul (-74965769) (.sub (.v 7) (.v 5)))) (.mul (13854308) (.v 8))) (.mul (5566088) (.v 9))) (.mul (3320919) (.v 10))) (.mul (579250) (.v 11))) (.k 0)
private noncomputable def fg73r574:FQ.R:=.le (.v 3) (.sub (.v 12) (.mul (2) (.v 7)))
private noncomputable def fg73r575:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def fg73r576:FQ.R:=.le (.add (.sub (.v 12) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r577:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 12))
private noncomputable def fg73r578:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1871996560201537536) (.sub (.v 0) (.v 1))) (.mul (-5251474460037371904) (.v 2))) (.mul (1157787829683142320) (.v 3))) (.mul (1467949400335543632) (.sub (.v 4) (.v 5)))) (.mul (-2625737230018685952) (.v 6))) (.mul (-714208730518395216) (.sub (.v 7) (.v 5)))) (.mul (47620012528588093) (.v 8))) (.mul (1223886272522319872) (.v 6))) (.mul (376870334908574208) (.v 9))) (.mul (-775581318963117776) (.v 10))) (.mul (73755347806292022) (.v 11))) (.mul (53465871993417936) (.v 12))) (.k 0)
private noncomputable def fg73r579:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r580:FQ.R:=.le (.neg (.k 1024)) (.v 11)
private noncomputable def fg73r581:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r582:FQ.R:=.le (.k 1024) (.v 10)
private noncomputable def fg73r583:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 12)
private noncomputable def fg73r584:FQ.R:=.le (.sub (.v 10) (.k 1024)) (.v 8)
private noncomputable def fg73r585:FQ.R:=.le (.mul (2) (.add (.k 562) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r586:FQ.R:=.eq (.v 10) (.k 1024)
private noncomputable def fg73r587:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r588:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 12)
private noncomputable def fg73r589:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 12)
private noncomputable def fg73r590:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def fg73r591:FQ.R:=.le (.mul (9) (.k 1024)) (.v 12)
private noncomputable def fg73r592:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r593:FQ.R:=.le (.add (.mul (2) (.v 9)) (.v 12)) (.add (.v 7) (.v 4))
private noncomputable def fg73r594:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 12)
private noncomputable def fg73r595:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 12)
private noncomputable def fg73r596:FQ.R:=.le (.v 12) (.k 1024)
private noncomputable def fg73r597:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 11)
private noncomputable def fg73r598:FQ.R:=.le (.sub (.v 12) (.k 1024)) (.v 10)
private noncomputable def fg73r599:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def fg73r600:FQ.R:=.le (.v 12) (.mul (2) (.k 1024))
private noncomputable def fg73r601:FQ.R:=.le (.mul (2) (.k 1024)) (.v 10)
private noncomputable def fg73r602:FQ.R:=.le (.v 12) (.mul (3) (.k 1024))
private noncomputable def fg73r603:FQ.R:=.le (.v 12) (.sub (.mul (4) (.v 9)) (.k 1024))
private noncomputable def fg73r604:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 12))) (.v 11)
private noncomputable def fg73r605:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r606:FQ.R:=.le (.mul (2) (.k 1024)) (.v 9)
private noncomputable def fg73r607:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def fg73r608:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 12)) (.v 4))
private noncomputable def fg73r609:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 11)
private noncomputable def fg73r610:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 11)
private noncomputable def fg73r611:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def fg73r612:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def fg73r613:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def fg73r614:FQ.R:=.le (.add (.k 665) (.k 1)) (.v 3)
private noncomputable def fg73r615:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def fg73r616:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r617:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r618:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def fg73r619:FQ.R:=.le (.v 12) (.k 0)
private noncomputable def fg73r620:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 3)
private noncomputable def fg73r621:FQ.R:=.eq (.v 8) (.v 9)
private noncomputable def fg73r622:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 1024))
private noncomputable def fg73r623:FQ.R:=.eq (.v 9) (.mul (2) (.k 1024))
private noncomputable def fg73r624:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 1024))
private noncomputable def fg73r625:FQ.R:=.le (.mul (11) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r626:FQ.R:=.le (.mul (2) (.v 9)) (.mul (3) (.v 8))
private noncomputable def fg73r627:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 1024))
private noncomputable def fg73r628:FQ.R:=.le (.mul (2) (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r629:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 1024))
private noncomputable def fg73r630:FQ.R:=.le (.mul (2) (.add (.k 1024) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r631:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def fg73r632:FQ.R:=.le (.mul (4) (.k 1024)) (.v 9)
private noncomputable def fg73r633:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (118392192) (.sub (.v 0) (.v 1))) (.mul (18188928) (.v 1))) (.mul (-291022848) (.v 2))) (.mul (65975904) (.v 3))) (.mul (79535520) (.sub (.v 4) (.v 5)))) (.mul (-145511424) (.v 6))) (.mul (-52416288) (.sub (.v 7) (.v 5)))) (.mul (8885753) (.v 8))) (.mul (97389952) (.v 6))) (.mul (13559616) (.v 9))) (.mul (-29729969) (.v 10))) (.mul (3732075) (.v 11))) (.mul (2061747) (.v 12))) (.k 0)
private noncomputable def fg73r634:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r635:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def fg73r636:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r637:FQ.R:=.le (.mul (-12) (.k 128)) (.v 12)
private noncomputable def fg73r638:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 8)
private noncomputable def fg73r639:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 12)
private noncomputable def fg73r640:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r641:FQ.R:=.le (.mul (-4) (.k 128)) (.v 12)
private noncomputable def fg73r642:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r643:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r644:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def fg73r645:FQ.R:=.le (.mul (3) (.k 128)) (.v 11)
private noncomputable def fg73r646:FQ.R:=.le (.mul (9) (.k 128)) (.v 12)
private noncomputable def fg73r647:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r648:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 4)
private noncomputable def fg73r649:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r650:FQ.R:=.le (.mul (-6) (.k 128)) (.v 12)
private noncomputable def fg73r651:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fg73r652:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fg73r653:FQ.R:=.le (.mul (-3) (.k 128)) (.v 12)
private noncomputable def fg73r654:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r655:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r656:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r657:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r658:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r659:FQ.R:=.eq (.v 10) (.mul (2) (.k 128))
private noncomputable def fg73r660:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r661:FQ.R:=.eq (.v 10) (.mul (3) (.k 128))
private noncomputable def fg73r662:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 128))
private noncomputable def fg73r663:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def fg73r664:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r665:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fg73r666:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (264894705536) (.sub (.v 0) (.v 1))) (.mul (34793383680) (.v 1))) (.mul (-916998956544) (.v 2))) (.mul (224381111684) (.v 3))) (.mul (234118366588) (.sub (.v 4) (.v 5)))) (.mul (-458499478272) (.v 6))) (.mul (-5720210172) (.sub (.v 7) (.v 5)))) (.mul (98658987057) (.v 8))) (.mul (295438339840) (.v 6))) (.mul (96802386368) (.v 9))) (.mul (-262367291019) (.v 10))) (.mul (37222950146) (.v 11))) (.mul (4336621127) (.v 12))) (.k 0)
private noncomputable def fg73r667:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r668:FQ.R:=.le (.sub (.add (.mul (2) (.v 10)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r669:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 4)
private noncomputable def fg73r670:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r671:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r672:FQ.R:=.le (.mul (6) (.k 128)) (.v 11)
private noncomputable def fg73r673:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fg73r674:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (230101321856) (.sub (.v 0) (.v 1))) (.mul (34793383680) (.v 1))) (.mul (-916998956544) (.v 2))) (.mul (224381111684) (.v 3))) (.mul (234118366588) (.sub (.v 4) (.v 5)))) (.mul (-458499478272) (.v 6))) (.mul (-5720210172) (.sub (.v 7) (.v 5)))) (.mul (98658987057) (.v 8))) (.mul (295438339840) (.v 6))) (.mul (114199078208) (.v 9))) (.mul (-262367291019) (.v 10))) (.mul (37222950146) (.v 11))) (.mul (4336621127) (.v 12))) (.k 0)
private noncomputable def fg73r675:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30080) (.sub (.v 0) (.v 1))) (.mul (30080) (.v 1))) (.mul (-73216) (.v 2))) (.mul (17248) (.v 3))) (.mul (19360) (.sub (.v 4) (.v 5)))) (.mul (-36608) (.v 6))) (.mul (-12832) (.sub (.v 7) (.v 5)))) (.mul (2537) (.v 8))) (.mul (43136) (.v 6))) (.mul (-8055) (.v 9))) (.mul (958) (.v 10))) (.mul (557) (.v 11))) (.mul (84) (.v 12))) (.k 0)
private noncomputable def fg73r676:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 11)
private noncomputable def fg73r677:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def fg73r678:FQ.R:=.le (.k 128) (.v 9)
private noncomputable def fg73r679:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 11)
private noncomputable def fg73r680:FQ.R:=.le (.sub (.v 9) (.k 128)) (.v 8)
private noncomputable def fg73r681:FQ.R:=.eq (.v 9) (.k 128)
private noncomputable def fg73r682:FQ.R:=.le (.mul (3) (.k 128)) (.v 10)
private noncomputable def fg73r683:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r684:FQ.R:=.le (.mul (9) (.k 128)) (.v 11)
private noncomputable def fg73r685:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r686:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def fg73r687:FQ.R:=.le (.mul (-6) (.k 128)) (.v 11)
private noncomputable def fg73r688:FQ.R:=.le (.mul (4) (.k 128)) (.v 12)
private noncomputable def fg73r689:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r690:FQ.R:=.le (.mul (-3) (.k 128)) (.v 11)
private noncomputable def fg73r691:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def fg73r692:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def fg73r693:FQ.R:=.le (.add (.k 138) (.k 1)) (.v 3)
private noncomputable def fg73r694:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 128))
private noncomputable def fg73r695:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r696:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r697:FQ.R:=.eq (.v 9) (.mul (2) (.k 128))
private noncomputable def fg73r698:FQ.R:=.eq (.v 9) (.mul (3) (.k 128))
private noncomputable def fg73r699:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (177263177) (.sub (.v 0) (.v 1))) (.mul (177263177) (.v 1))) (.mul (-432076910) (.v 2))) (.mul (102297408) (.v 3))) (.mul (113741047) (.sub (.v 4) (.v 5)))) (.mul (-216038455) (.v 6))) (.mul (-74965769) (.sub (.v 7) (.v 5)))) (.mul (13854308) (.v 8))) (.mul (158082542) (.v 6))) (.mul (-47745035) (.v 9))) (.mul (5566088) (.v 10))) (.mul (3320919) (.v 11))) (.mul (579250) (.v 12))) (.k 0)
private noncomputable def fg73r700:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r701:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def fg73r702:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r703:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (463296) (.sub (.v 0) (.v 1))) (.mul (463296) (.v 1))) (.mul (-1131904) (.v 2))) (.mul (270176) (.v 3))) (.mul (295776) (.sub (.v 4) (.v 5)))) (.mul (-565952) (.v 6))) (.mul (-193120) (.sub (.v 7) (.v 5)))) (.mul (31497) (.v 8))) (.mul (51328) (.v 9))) (.mul (14206) (.v 10))) (.mul (8845) (.v 11))) (.mul (1876) (.v 12))) (.k 0)
private noncomputable def fg73r704:FQ.R:=.le (.mul (0) (.k 128)) (.v 12)
private noncomputable def fg73r705:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r706:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 0))
private noncomputable def fg73r707:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def fg73r708:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r709:FQ.R:=.le (.sub (.v 12) (.v 13)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r710:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def fg73r711:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fg73r712:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r713:FQ.R:=.eq (.v 10) (.mul (2) (.k 1024))
private noncomputable def fg73r714:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r715:FQ.R:=.eq (.v 10) (.mul (3) (.k 1024))
private noncomputable def fg73r716:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r717:FQ.R:=.le (.mul (2) (.add (.k 563) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r718:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 13)
private noncomputable def fg73r719:FQ.R:=.le (.v 13) (.k 1024)
private noncomputable def fg73r720:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 12)
private noncomputable def fg73r721:FQ.R:=.le (.sub (.v 13) (.k 1024)) (.v 11)
private noncomputable def fg73r722:FQ.R:=.le (.mul (2) (.k 1024)) (.v 12)
private noncomputable def fg73r723:FQ.R:=.le (.v 13) (.mul (2) (.k 1024))
private noncomputable def fg73r724:FQ.R:=.le (.v 13) (.mul (3) (.k 1024))
private noncomputable def fg73r725:FQ.R:=.le (.v 13) (.sub (.mul (4) (.v 10)) (.k 1024))
private noncomputable def fg73r726:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 13))) (.v 12)
private noncomputable def fg73r727:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r728:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fg73r729:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 13)) (.v 4))
private noncomputable def fg73r730:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 12)
private noncomputable def fg73r731:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 460))
private noncomputable def fg73r732:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 12)
private noncomputable def fg73r733:FQ.R:=.le (.mul (2) (.add (.k 460) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r734:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fg73r735:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 12)
private noncomputable def fg73r736:FQ.R:=.le (.mul (0) (.k 1024)) (.v 12)
private noncomputable def fg73r737:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 13)
private noncomputable def fg73r738:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fg73r739:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fg73r740:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r741:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r742:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fg73r743:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 12)
private noncomputable def fg73r744:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fg73r745:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 12) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 13)
private noncomputable def fg73r746:FQ.R:=.le (.sub (.v 13) (.k 1024)) (.v 10)
private noncomputable def fg73r747:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 12)
private noncomputable def fg73r748:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 13))) (.v 11)
private noncomputable def fg73r749:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def fg73r750:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 13)) (.v 4))
private noncomputable def fg73r751:FQ.R:=.le (.sub (.v 12) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r752:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fg73r753:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 12)
private noncomputable def fg73r754:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def fg73r755:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def fg73r756:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def fg73r757:FQ.R:=.le (.mul (2) (.v 5)) (.v 13)
private noncomputable def fg73r758:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.k 0)
private noncomputable def fg73r759:FQ.R:=.le (.v 13) (.k 128)
private noncomputable def fg73r760:FQ.R:=.le (.mul (-5) (.k 128)) (.v 12)
private noncomputable def fg73r761:FQ.R:=.le (.v 13) (.mul (2) (.k 128))
private noncomputable def fg73r762:FQ.R:=.le (.sub (.v 13) (.mul (2) (.k 128))) (.v 11)
private noncomputable def fg73r763:FQ.R:=.le (.v 13) (.mul (3) (.k 128))
private noncomputable def fg73r764:FQ.R:=.le (.v 13) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def fg73r765:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 13))) (.v 12)
private noncomputable def fg73r766:FQ.R:=.le (.mul (2) (.k 128)) (.v 10)
private noncomputable def fg73r767:FQ.R:=.le (.mul (-9) (.k 128)) (.v 12)
private noncomputable def fg73r768:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r769:FQ.R:=.le (.v 4) (.k 115)
private noncomputable def fg73r770:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def fg73r771:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r772:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r773:FQ.R:=.le (.mul (-8) (.k 128)) (.v 12)
private noncomputable def fg73r774:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r775:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r776:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r777:FQ.R:=.le (.v 4) (.k 256)
private noncomputable def fg73r778:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fg73r779:FQ.R:=.le (.mul (2) (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r780:FQ.R:=.le (.v 7) (.k 512)
private noncomputable def fg73r781:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r782:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 3)
private noncomputable def fg73r783:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r784:FQ.R:=.le (.add (.v 13) (.mul (2) (.v 10))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r785:FQ.R:=.le (.mul (4) (.k 128)) (.v 10)
private noncomputable def fg73r786:FQ.R:=.le (.mul (2) (.add (.k 70) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r787:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 11)
private noncomputable def fg73r788:FQ.R:=.le (.mul (4) (.v 10)) (.v 11)
private noncomputable def fg73r789:FQ.R:=.le (.v 3) (.k 20)
private noncomputable def fg73r790:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def fg73r791:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 3)
private noncomputable def fg73r792:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r793:FQ.R:=.le (.mul (4) (.v 10)) (.v 13)
private noncomputable def fg73r794:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 4)
private noncomputable def fg73r795:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r796:FQ.R:=.le (.add (.mul (2) (.v 9)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fg73r797:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 13)
private noncomputable def fg73r798:FQ.R:=.le (.mul (-5) (.k 128)) (.v 11)
private noncomputable def fg73r799:FQ.R:=.le (.sub (.v 13) (.mul (2) (.k 128))) (.v 10)
private noncomputable def fg73r800:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 4)
private noncomputable def fg73r801:FQ.R:=.le (.mul (-9) (.k 128)) (.v 11)
private noncomputable def fg73r802:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def fg73r803:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r804:FQ.R:=.le (.v 3) (.k 76)
private noncomputable def fg73r805:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 51))
private noncomputable def fg73r806:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 3)
private noncomputable def fg73r807:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def fg73r808:FQ.R:=.le (.sub (.v 13) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r809:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r810:FQ.R:=.le (.v 3) (.k 138)
private noncomputable def fg73r811:FQ.R:=.le (.mul (4) (.k 128)) (.v 9)
private noncomputable def fg73r812:FQ.R:=.le (.v 13) (.sub (.mul (4) (.v 9)) (.k 128))
private noncomputable def fg73r813:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (463296) (.sub (.v 0) (.v 1))) (.mul (463296) (.v 1))) (.mul (-1131904) (.v 2))) (.mul (270176) (.v 3))) (.mul (295776) (.sub (.v 4) (.v 5)))) (.mul (-565952) (.v 6))) (.mul (-193120) (.sub (.v 7) (.v 5)))) (.mul (31497) (.v 8))) (.mul (51328) (.v 9))) (.mul (-125975) (.v 10))) (.mul (14206) (.v 11))) (.mul (8845) (.v 12))) (.mul (1876) (.v 13))) (.k 0)
private noncomputable def fg73r814:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r815:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def fg73r816:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def fg73r817:FQ.R:=.le (.add (.k 66) (.k 1)) (.v 3)
private noncomputable def fg73r818:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def fg73r819:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def fg73r820:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fg73r821:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r822:FQ.R:=.le (.v 14) (.k 1024)
private noncomputable def fg73r823:FQ.R:=.le (.sub (.v 14) (.k 1024)) (.v 11)
private noncomputable def fg73r824:FQ.R:=.le (.v 14) (.mul (2) (.k 1024))
private noncomputable def fg73r825:FQ.R:=.le (.v 14) (.mul (3) (.k 1024))
private noncomputable def fg73r826:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 14))) (.v 12)
private noncomputable def fg73r827:FQ.R:=.le (.v 14) (.k 128)
private noncomputable def fg73r828:FQ.R:=.le (.v 14) (.mul (2) (.k 128))
private noncomputable def fg73r829:FQ.R:=.le (.sub (.v 14) (.mul (2) (.k 128))) (.v 11)
private noncomputable def fg73r830:FQ.R:=.le (.v 14) (.mul (3) (.k 128))
private noncomputable def fg73r831:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 14))) (.v 12)
private noncomputable def fg73r832:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 13)
private noncomputable def fg73r833:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 14))
private noncomputable def fg73r834:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r835:FQ.R:=.le (.sub (.v 14) (.k 128)) (.v 11)
private noncomputable def fg73r836:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 13)
private noncomputable def fg73r837:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r838:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r839:FQ.R:=.le (.sub (.v 14) (.mul (2) (.k 128))) (.v 10)
private noncomputable def fg73r840:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 13)
private noncomputable def fg73r841:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 14))) (.v 11)
private noncomputable def fg73r842:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 13))) (.v 12)
private noncomputable def fg73r843:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r844:FQ.R:=.le (.mul (2) (.k 128)) (.v 9)
private noncomputable def fg73r845:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fg73r846:FQ.R:=.le (.mul (2) (.v 5)) (.v 14)
private noncomputable def fg73r847:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fg73r848:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fg73r849:FQ.R:=.le (.v 14) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def fg73r850:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def fg73r851:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fg73r852:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fg73r853:FQ.R:=.le (.mul (0) (.k 128)) (.v 13)
private noncomputable def fg73r854:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fg73r855:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r856:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fg73r857:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fg73r858:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fg73r859:FQ.R:=.le (.v 15) (.k 128)
private noncomputable def fg73r860:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r861:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r862:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 15))) (.v 12)
private noncomputable def fg73r863:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 11)
private noncomputable def fg73r864:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r865:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r866:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fg73r867:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 15))) (.v 11)
private noncomputable def fg73r868:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 14))) (.v 12)
private noncomputable def fg73r869:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r870:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r871:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 13))) (.v 11)
private noncomputable def fg73r872:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 128))) (.v 10)
private noncomputable def fg73r873:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 15))) (.v 12)
private noncomputable def fg73r874:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fg73r875:FQ.R:=.le (.mul (2) (.v 5)) (.v 15)
private noncomputable def fg73r876:FQ.R:=.le (.v 15) (.mul (2) (.k 128))
private noncomputable def fg73r877:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 128))) (.v 11)
private noncomputable def fg73r878:FQ.R:=.le (.v 15) (.mul (3) (.k 128))
private noncomputable def fg73r879:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 14))) (.v 13)
private noncomputable def fg73r880:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fg73r881:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul (2) (.k 0))
private noncomputable def fg73r882:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fg73r883:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fg73r884:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 16))) (.v 12)
private noncomputable def fg73r885:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r886:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 15))) (.v 13)
private noncomputable def fg73r887:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r888:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 11)
private noncomputable def fg73r889:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 16))) (.v 13)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩,⟨[fg73r4,fg73r3],[1,1]⟩,⟨[fg73r5,fg73r6],[1,1]⟩,⟨[fg73r7,fg73r8],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r9,fg73r10],[1,1,1]⟩,⟨[fg73r11,fg73r12,fg73r0],[1,2,1]⟩,⟨[fg73r0,fg73r12,fg73r11],[1,2,1]⟩,⟨[fg73r13,fg73r9,fg73r14],[1,1,1]⟩,⟨[fg73r15,fg73r9,fg73r16],[1,1,1]⟩,⟨[fg73r17,fg73r18,fg73r9],[1,1,1]⟩,⟨[fg73r19,fg73r20,fg73r21],[-1,1,1]⟩,⟨[fg73r20,fg73r21,fg73r22],[1,1,-1]⟩,⟨[fg73r20,fg73r21,fg73r3],[1,1,1]⟩,⟨[fg73r8,fg73r23,fg73r24],[1,1,1]⟩,⟨[fg73r8,fg73r25,fg73r26],[1,1,1]⟩,⟨[fg73r0,fg73r11,fg73r12],[1,1,2]⟩,⟨[fg73r8,fg73r27,fg73r28],[1,1,1]⟩,⟨[fg73r10,fg73r0,fg73r29],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r30,fg73r31],[1,1]⟩,⟨[fg73r32,fg73r9,fg73r33,fg73r34],[2,3,1,1]⟩,⟨[fg73r35,fg73r36],[1,1]⟩,⟨[fg73r37,fg73r38],[4,-1]⟩,⟨[fg73r37,fg73r36],[4,1]⟩,⟨[fg73r37,fg73r39],[-4,1]⟩,⟨[fg73r37,fg73r40],[-4,1]⟩,⟨[fg73r38,fg73r36],[1,1]⟩,⟨[fg73r39,fg73r38],[1,-1]⟩,⟨[fg73r38,fg73r40],[-1,1]⟩,⟨[fg73r37,fg73r41],[4,-1]⟩,⟨[fg73r38,fg73r41],[1,-1]⟩,⟨[fg73r39,fg73r41],[1,-1]⟩,⟨[fg73r40,fg73r41],[1,-1]⟩,⟨[fg73r37,fg73r42],[4,1]⟩,⟨[fg73r38,fg73r42],[1,1]⟩,⟨[fg73r39,fg73r42],[1,1]⟩,⟨[fg73r40,fg73r42],[1,1]⟩,⟨[fg73r37,fg73r43],[-4,1]⟩,⟨[fg73r38,fg73r43],[-1,1]⟩,⟨[fg73r43,fg73r36],[1,1]⟩,⟨[fg73r44,fg73r41],[1,-1]⟩,⟨[fg73r45,fg73r41],[1,-1]⟩,⟨[fg73r41,fg73r46],[1,-1]⟩,⟨[fg73r41,fg73r47],[1,-1]⟩,⟨[fg73r41,fg73r48],[1,-1]⟩,⟨[fg73r41,fg73r49],[1,-1]⟩,⟨[fg73r41,fg73r50],[1,1]⟩,⟨[fg73r44,fg73r46],[1,-1]⟩,⟨[fg73r45,fg73r46],[1,-1]⟩,⟨[fg73r46,fg73r47],[1,-1]⟩,⟨[fg73r46,fg73r48],[1,-1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r46,fg73r49],[1,-1]⟩,⟨[fg73r46,fg73r50],[1,1]⟩,⟨[fg73r44,fg73r47],[1,-1]⟩,⟨[fg73r45,fg73r47],[1,-1]⟩,⟨[fg73r47,fg73r48],[1,-1]⟩,⟨[fg73r47,fg73r49],[1,-1]⟩,⟨[fg73r47,fg73r50],[1,1]⟩,⟨[fg73r44,fg73r48],[1,-1]⟩,⟨[fg73r45,fg73r48],[1,-1]⟩,⟨[fg73r48,fg73r49],[1,-1]⟩,⟨[fg73r48,fg73r50],[1,1]⟩,⟨[fg73r44,fg73r50],[1,1]⟩,⟨[fg73r45,fg73r50],[1,1]⟩,⟨[fg73r49,fg73r50],[1,1]⟩,⟨[fg73r44,fg73r51],[1,1]⟩,⟨[fg73r45,fg73r51],[1,1]⟩,⟨[fg73r41,fg73r51],[1,1]⟩,⟨[fg73r46,fg73r51],[1,1]⟩,⟨[fg73r47,fg73r51],[1,1]⟩,⟨[fg73r48,fg73r51],[1,1]⟩,⟨[fg73r49,fg73r51],[1,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 3 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r20,fg73r34,fg73r52,fg73r53,fg73r32],[2,1,3,1,2]⟩,⟨[fg73r8,fg73r12,fg73r54,fg73r55,fg73r56],[3,1,2,1,2]⟩,⟨[fg73r57,fg73r58,fg73r54,fg73r59,fg73r60],[1,1,1,2,2]⟩]
private theorem fg73k4:WidePrice73.allOkay73 4 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r61,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66],[2,4,-1,1,2,1]⟩,⟨[fg73r67,fg73r12,fg73r68,fg73r69,fg73r70,fg73r71],[8,4,4,8,4,-1]⟩,⟨[fg73r72,fg73r73,fg73r74,fg73r75,fg73r76,fg73r77],[1,2,2,4,-1,1]⟩,⟨[fg73r78,fg73r79,fg73r34,fg73r69,fg73r80,fg73r81],[4,8,4,8,4,1]⟩,⟨[fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87],[2,10,1,-6,12,-6]⟩,⟨[fg73r88,fg73r89,fg73r90,fg73r91,fg73r92,fg73r93],[-6,-6,2,10,12,1]⟩,⟨[fg73r57,fg73r94,fg73r95,fg73r59,fg73r60,fg73r96],[6,2,-6,12,10,1]⟩,⟨[fg73r82,fg73r89,fg73r97,fg73r98,fg73r99,fg73r100],[2,-1,2,-1,5,1]⟩,⟨[fg73r101,fg73r102,fg73r103,fg73r86,fg73r104,fg73r105],[8,1,4,8,-4,4]⟩,⟨[fg73r7,fg73r105,fg73r83,fg73r97,fg73r106,fg73r107],[4,4,8,8,-4,1]⟩,⟨[fg73r108,fg73r58,fg73r109,fg73r110,fg73r111,fg73r112],[4,4,-4,8,-8,1]⟩]
private theorem fg73k5:WidePrice73.allOkay73 5 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r113,fg73r114,fg73r115,fg73r116,fg73r117,fg73r118,fg73r119],[12,1,10,2,10,6,-6]⟩,⟨[fg73r61,fg73r120,fg73r121,fg73r122,fg73r74,fg73r123,fg73r124],[3,3,3,1,4,5,6]⟩,⟨[fg73r61,fg73r125,fg73r126,fg73r52,fg73r119,fg73r127],[1,1,1,2,-3,1]⟩,⟨[fg73r128,fg73r129,fg73r130,fg73r131,fg73r127,fg73r85],[1,1,1,2,-3,1]⟩,⟨[fg73r82,fg73r132,fg73r133,fg73r134,fg73r119,fg73r135,fg73r136],[1,1,3,1,-1,1,-1]⟩,⟨[fg73r82,fg73r89,fg73r98,fg73r123,fg73r65,fg73r137,fg73r138],[2,-6,-6,10,12,10,1]⟩,⟨[fg73r113,fg73r139,fg73r140,fg73r73,fg73r141,fg73r142,fg73r123],[4,3,3,3,6,1,5]⟩,⟨[fg73r113,fg73r58,fg73r143,fg73r144,fg73r145,fg73r52,fg73r129],[4,3,6,3,1,5,3]⟩,⟨[fg73r146,fg73r147,fg73r148,fg73r149,fg73r127],[-5,1,1,1,1]⟩,⟨[fg73r150,fg73r127,fg73r130,fg73r151,fg73r85],[1,-5,1,1,1]⟩,⟨[fg73r152,fg73r153,fg73r121,fg73r129,fg73r154,fg73r117,fg73r155],[1,3,3,3,4,5,6]⟩,⟨[fg73r8,fg73r156,fg73r157,fg73r134,fg73r158,fg73r159,fg73r121],[5,3,6,3,1,-4,3]⟩,⟨[fg73r8,fg73r95,fg73r160,fg73r161,fg73r162,fg73r163,fg73r164],[10,-6,10,2,12,-6,1]⟩,⟨[fg73r61,fg73r139,fg73r165,fg73r123,fg73r111,fg73r166,fg73r167],[3,3,1,5,-4,6,3]⟩,⟨[fg73r168,fg73r169,fg73r134,fg73r139,fg73r170,fg73r52,fg73r171],[3,6,3,3,-4,5,1]⟩,⟨[fg73r146,fg73r9,fg73r121,fg73r172,fg73r173,fg73r119],[-3,2,1,1,1,1]⟩,⟨[fg73r152,fg73r174,fg73r153,fg73r175,fg73r129,fg73r176,fg73r177],[1,6,2,3,3,-4,1]⟩,⟨[fg73r59,fg73r178,fg73r117,fg73r179,fg73r116,fg73r119,fg73r118],[12,1,10,10,2,-6,6]⟩,⟨[fg73r61,fg73r180,fg73r181,fg73r182,fg73r139,fg73r183,fg73r184],[4,4,12,4,28,12,-1]⟩,⟨[fg73r82,fg73r185,fg73r85,fg73r123,fg73r186,fg73r187,fg73r188],[2,-6,-6,10,10,12,1]⟩,⟨[fg73r59,fg73r58,fg73r189,fg73r134,fg73r190,fg73r191,fg73r192],[4,3,2,3,3,1,8]⟩,⟨[fg73r59,fg73r193,fg73r194,fg73r117,fg73r195,fg73r121,fg73r196],[8,2,3,19,3,6,12]⟩,⟨[fg73r8,fg73r156,fg73r197,fg73r134,fg73r158,fg73r170,fg73r121],[5,3,6,3,1,-4,3]⟩,⟨[fg73r198,fg73r61,fg73r199,fg73r161,fg73r200,fg73r95,fg73r201],[4,4,12,4,4,-4,1]⟩,⟨[fg73r82,fg73r132,fg73r133,fg73r134,fg73r135,fg73r136,fg73r119],[1,1,3,1,1,-1,-1]⟩]
private theorem fg73k6:WidePrice73.allOkay73 6 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r168,fg73r54,fg73r139,fg73r198,fg73r134,fg73r202,fg73r203,fg73r204],[2,1,7,1,1,1,-1,3]⟩,⟨[fg73r205,fg73r206,fg73r121,fg73r207,fg73r120,fg73r208,fg73r61,fg73r209],[4,4,4,12,8,4,28,-1]⟩,⟨[fg73r210,fg73r12,fg73r211,fg73r69,fg73r212,fg73r213,fg73r214],[12,12,12,8,4,4,-3]⟩,⟨[fg73r146,fg73r120,fg73r89,fg73r215,fg73r74,fg73r216,fg73r217,fg73r218],[-5,1,-1,-1,2,1,3,3]⟩,⟨[fg73r78,fg73r12,fg73r211,fg73r69,fg73r212,fg73r213,fg73r219],[12,12,12,8,4,4,3]⟩,⟨[fg73r88,fg73r144,fg73r89,fg73r119,fg73r154,fg73r220,fg73r221,fg73r218],[-1,1,-1,-5,2,1,3,3]⟩,⟨[fg73r222,fg73r140,fg73r127,fg73r223,fg73r85,fg73r9,fg73r224,fg73r225],[3,1,-1,-1,-5,3,-2,1]⟩,⟨[fg73r146,fg73r120,fg73r89,fg73r226,fg73r227,fg73r228,fg73r117,fg73r229],[-5,1,-1,3,-1,-2,3,1]⟩,⟨[fg73r230,fg73r197,fg73r231,fg73r232,fg73r212,fg73r170,fg73r233,fg73r8],[12,51,-3,7,24,-34,3,80]⟩,⟨[fg73r234,fg73r235,fg73r236,fg73r237,fg73r121,fg73r134,fg73r238,fg73r239],[8,12,12,4,28,4,12,-1]⟩,⟨[fg73r61,fg73r205,fg73r240,fg73r121,fg73r241,fg73r242,fg73r120,fg73r243],[14,2,2,2,2,6,4,1]⟩,⟨[fg73r244,fg73r140,fg73r127,fg73r223,fg73r85,fg73r9,fg73r228,fg73r225],[3,1,-1,-1,-5,3,-2,1]⟩,⟨[fg73r245,fg73r246,fg73r144,fg73r135,fg73r212,fg73r247,fg73r248,fg73r129],[-1,1,2,1,1,3,1,7]⟩,⟨[fg73r61,fg73r249,fg73r250,fg73r251,fg73r252,fg73r52],[3,1,3,2,2,1]⟩,⟨[fg73r61,fg73r185,fg73r253,fg73r254,fg73r255,fg73r52],[3,2,3,2,1,1]⟩]
private theorem fg73k7:WidePrice73.allOkay73 7 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r256,fg73r257,fg73r134,fg73r258,fg73r212,fg73r259,fg73r73,fg73r260,fg73r261],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r61,fg73r139,fg73r262,fg73r263,fg73r212,fg73r264,fg73r265,fg73r266,fg73r267],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r61,fg73r185,fg73r255,fg73r253,fg73r254,fg73r268,fg73r269],[3,2,1,3,2,1,1]⟩,⟨[fg73r61,fg73r185,fg73r270,fg73r271,fg73r272,fg73r273,fg73r274,fg73r275],[12,12,12,4,8,8,4,-3]⟩,⟨[fg73r150,fg73r276,fg73r277,fg73r212,fg73r278,fg73r279,fg73r280],[2,1,2,3,1,3,1]⟩,⟨[fg73r152,fg73r153,fg73r281,fg73r282,fg73r283,fg73r129,fg73r177,fg73r284],[4,8,12,12,8,12,4,-3]⟩,⟨[fg73r113,fg73r156,fg73r285,fg73r286,fg73r121,fg73r287,fg73r288,fg73r289,fg73r123],[8,6,9,12,12,2,6,9,10]⟩,⟨[fg73r152,fg73r270,fg73r290,fg73r283,fg73r291,fg73r292,fg73r293,fg73r294],[4,12,12,8,12,4,8,-3]⟩,⟨[fg73r1,fg73r295,fg73r272,fg73r296,fg73r297,fg73r298,fg73r299,fg73r300],[28,36,24,4,4,36,12,-9]⟩,⟨[fg73r152,fg73r301,fg73r290,fg73r283,fg73r291,fg73r292,fg73r293,fg73r302],[4,12,12,8,12,4,8,3]⟩,⟨[fg73r1,fg73r303,fg73r272,fg73r296,fg73r297,fg73r298,fg73r299,fg73r304],[28,36,24,4,4,36,12,9]⟩,⟨[fg73r61,fg73r185,fg73r305,fg73r271,fg73r306,fg73r274,fg73r307],[3,2,1,1,2,3,1]⟩,⟨[fg73r61,fg73r185,fg73r301,fg73r271,fg73r272,fg73r273,fg73r274,fg73r308],[12,12,12,4,8,8,4,3]⟩,⟨[fg73r61,fg73r147,fg73r309,fg73r310,fg73r311,fg73r312,fg73r313],[3,2,1,2,1,3,1]⟩,⟨[fg73r61,fg73r120,fg73r314,fg73r315,fg73r316,fg73r317,fg73r208,fg73r318],[12,8,12,4,8,12,4,3]⟩,⟨[fg73r256,fg73r257,fg73r134,fg73r258,fg73r212,fg73r259,fg73r73,fg73r319,fg73r187],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r61,fg73r139,fg73r262,fg73r320,fg73r212,fg73r264,fg73r265,fg73r266,fg73r321],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r322,fg73r185,fg73r258,fg73r212,fg73r73,fg73r323,fg73r291,fg73r187,fg73r324],[20,-4,24,56,4,8,8,8,-1]⟩,⟨[fg73r230,fg73r325,fg73r309,fg73r8,fg73r326,fg73r327,fg73r12,fg73r313,fg73r228],[3,12,6,7,12,2,3,6,16]⟩,⟨[fg73r198,fg73r328,fg73r329,fg73r330,fg73r331,fg73r332,fg73r139],[3,1,2,1,2,1,3]⟩,⟨[fg73r152,fg73r333,fg73r212,fg73r334,fg73r335,fg73r176,fg73r336,fg73r337],[4,12,12,4,8,8,12,-3]⟩,⟨[fg73r198,fg73r338,fg73r339,fg73r332,fg73r340,fg73r330,fg73r139],[3,2,2,1,1,1,3]⟩,⟨[fg73r88,fg73r176,fg73r341,fg73r342,fg73r129,fg73r144,fg73r336,fg73r343],[12,8,4,4,12,8,12,-3]⟩,⟨[fg73r61,fg73r178,fg73r344,fg73r212,fg73r167,fg73r129,fg73r345,fg73r346,fg73r321],[14,1,2,6,6,2,6,10,12]⟩,⟨[fg73r347,fg73r257,fg73r134,fg73r129,fg73r73,fg73r348,fg73r349,fg73r187,fg73r350],[10,-6,2,14,6,6,2,12,1]⟩,⟨[fg73r205,fg73r61,fg73r120,fg73r121,fg73r129,fg73r351,fg73r352,fg73r353,fg73r354],[2,14,6,2,6,12,10,-6,1]⟩,⟨[fg73r59,fg73r156,fg73r235,fg73r355,fg73r356,fg73r357,fg73r358,fg73r121,fg73r359],[8,4,2,9,6,12,2,12,9]⟩,⟨[fg73r205,fg73r121,fg73r120,fg73r360,fg73r353,fg73r351,fg73r61,fg73r361,fg73r354],[2,2,6,1,-1,2,14,5,1]⟩,⟨[fg73r168,fg73r362,fg73r363,fg73r139,fg73r184,fg73r121,fg73r364,fg73r321,fg73r365],[6,2,10,14,1,2,6,12,-6]⟩,⟨[fg73r101,fg73r12,fg73r366,fg73r134,fg73r129,fg73r212,fg73r321,fg73r367,fg73r368],[10,6,1,2,8,6,12,-6,2]⟩,⟨[fg73r61,fg73r185,fg73r369,fg73r370,fg73r371,fg73r372,fg73r373,fg73r374],[12,12,8,12,8,4,4,-3]⟩,⟨[fg73r205,fg73r12,fg73r61,fg73r375,fg73r121,fg73r376,fg73r377,fg73r378,fg73r379],[8,24,32,4,8,-1,-8,-4,20]⟩]
private theorem fg73k8:WidePrice73.allOkay73 8 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r152,fg73r333,fg73r334,fg73r335,fg73r337,fg73r212,fg73r176,fg73r336],[4,12,4,8,-3,12,8,12]⟩]
private theorem fg73k9:WidePrice73.allOkay73 8 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r61,fg73r114,fg73r117,fg73r380,fg73r291,fg73r369,fg73r212,fg73r381,fg73r382,fg73r383],[14,1,10,2,6,6,2,6,10,12]⟩,⟨[fg73r168,fg73r139,fg73r362,fg73r123,fg73r212,fg73r384,fg73r121,fg73r267,fg73r385,fg73r386],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[fg73r61,fg73r12,fg73r121,fg73r387,fg73r388,fg73r389,fg73r390,fg73r391],[4,4,2,1,-1,2,1,2]⟩,⟨[fg73r88,fg73r134,fg73r194,fg73r392,fg73r291,fg73r154,fg73r393,fg73r394],[-1,4,4,2,2,2,1,1]⟩,⟨[fg73r205,fg73r395,fg73r120,fg73r121,fg73r396,fg73r397,fg73r398,fg73r399,fg73r61,fg73r400],[2,-6,6,2,12,10,10,6,14,1]⟩,⟨[fg73r8,fg73r185,fg73r401,fg73r402,fg73r291,fg73r403,fg73r261,fg73r129,fg73r404],[7,-3,2,1,2,3,6,5,1]⟩,⟨[fg73r88,fg73r405,fg73r154,fg73r175,fg73r134,fg73r393,fg73r406,fg73r398,fg73r212,fg73r407],[-6,2,12,6,14,10,6,10,2,1]⟩,⟨[fg73r61,fg73r185,fg73r258,fg73r212,fg73r73,fg73r408,fg73r409,fg73r187,fg73r398,fg73r410],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[fg73r411,fg73r412,fg73r413,fg73r129,fg73r134,fg73r212,fg73r414,fg73r97,fg73r415,fg73r416],[16,6,-6,2,6,14,2,12,6,1]⟩,⟨[fg73r59,fg73r417,fg73r418,fg73r212,fg73r419,fg73r121,fg73r291,fg73r9,fg73r420,fg73r194],[12,2,10,8,1,4,4,8,-6,8]⟩,⟨[fg73r17,fg73r121,fg73r421,fg73r422,fg73r239,fg73r134,fg73r423,fg73r424,fg73r425,fg73r9],[10,14,2,6,1,2,6,12,-6,10]⟩,⟨[fg73r46,fg73r426,fg73r427,fg73r428,fg73r129,fg73r429,fg73r321,fg73r430,fg73r73,fg73r431],[1,16,2,6,2,-6,12,6,14,6]⟩,⟨[fg73r8,fg73r139,fg73r432,fg73r433,fg73r73,fg73r434,fg73r351,fg73r435,fg73r436],[6,5,2,-3,2,3,6,1,1]⟩,⟨[fg73r198,fg73r437,fg73r438,fg73r139,fg73r321,fg73r73,fg73r439,fg73r440,fg73r441,fg73r442],[6,2,1,14,12,2,6,-6,16,6]⟩,⟨[fg73r61,fg73r185,fg73r258,fg73r212,fg73r73,fg73r408,fg73r409,fg73r398,fg73r187,fg73r410],[2,-6,6,14,6,2,10,10,12,1]⟩,⟨[fg73r443,fg73r121,fg73r444,fg73r445,fg73r446,fg73r447,fg73r97,fg73r448,fg73r449,fg73r450],[4,32,4,24,20,8,8,8,4,1]⟩,⟨[fg73r46,fg73r451,fg73r452,fg73r426,fg73r212,fg73r429,fg73r321,fg73r453,fg73r134,fg73r431],[1,6,2,16,2,-6,12,6,14,6]⟩,⟨[fg73r205,fg73r395,fg73r398,fg73r121,fg73r454,fg73r162,fg73r61,fg73r455,fg73r456],[2,-3,6,2,3,6,5,1,1]⟩,⟨[fg73r1,fg73r457,fg73r458,fg73r459,fg73r73,fg73r134,fg73r460,fg73r377,fg73r461,fg73r462],[24,4,8,20,32,8,-4,-8,4,-1]⟩,⟨[fg73r198,fg73r463,fg73r168,fg73r464,fg73r465,fg73r212,fg73r466,fg73r139,fg73r336,fg73r467],[1,1,8,1,2,2,2,17,8,-1]⟩,⟨[fg73r205,fg73r395,fg73r379,fg73r468,fg73r469,fg73r470,fg73r170,fg73r121,fg73r218,fg73r471],[3,29,38,31,12,5,38,3,14,-8]⟩]
private theorem fg73k10:WidePrice73.allOkay73 9 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r472,fg73r473,fg73r474,fg73r475,fg73r447,fg73r129,fg73r476,fg73r477],[1,-1294326688974542644,2094931868703832064,854239885478986752,54420533233798232,854239885478986752,83740001551829165,59960417672951624]⟩,⟨[fg73r472,fg73r129,fg73r447,fg73r474,fg73r475,fg73r478,fg73r479,fg73r480],[1,854239885478986752,54420533233798232,2094931868703832064,854239885478986752,83740001551829165,59960417672951624,-323581672243635661]⟩,⟨[fg73r472,fg73r129,fg73r447,fg73r474,fg73r475,fg73r478,fg73r481,fg73r482],[1,854239885478986752,54420533233798232,2094931868703832064,854239885478986752,83740001551829165,59960417672951624,-323581672243635661]⟩,⟨[fg73r472,fg73r129,fg73r447,fg73r474,fg73r475,fg73r478,fg73r483,fg73r484],[1,854239885478986752,54420533233798232,2094931868703832064,854239885478986752,83740001551829165,59960417672951624,323581672243635661]⟩,⟨[fg73r472,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r488,fg73r478,fg73r489,fg73r490,fg73r491],[3,8847515262548456448,2562719656436960256,163261599701394696,6284795606111496192,4189863737407664128,2094931868703832064,251220004655487495,179881253018854872,467787787733128192,701490039849642513]⟩]
private theorem fg73k11:WidePrice73.allOkay73 11 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r492,fg73r493,fg73r447,fg73r494,fg73r121,fg73r475,fg73r495,fg73r473,fg73r477,fg73r496,fg73r485,fg73r497],[1,623998853400512512,47620012528588093,1247997706801025024,1247997706801025024,1377739523217660928,1000869188309086720,90209877117882704,73755347806292022,53465871993417936,1247997706801025024,1377739523217660928]⟩,⟨[fg73r492,fg73r473,fg73r485,fg73r498,fg73r475,fg73r447,fg73r494,fg73r493,fg73r129,fg73r477,fg73r496,fg73r499],[1,90209877117882704,1247997706801025024,623998853400512512,753740669817148416,47620012528588093,1247997706801025024,623998853400512512,1507481339634296832,73755347806292022,53465871993417936,376870334908574208]⟩,⟨[fg73r492,fg73r500,fg73r498,fg73r447,fg73r493,fg73r121,fg73r473,fg73r501,fg73r477,fg73r496,fg73r502],[1,3743993120403075072,2625737230018685952,47620012528588093,1871996560201537536,5980504901171853312,-1157787829683142320,376870334908574208,73755347806292022,53465871993417936,3743993120403075072]⟩,⟨[fg73r492,fg73r473,fg73r34,fg73r475,fg73r447,fg73r494,fg73r503,fg73r504,fg73r476,fg73r498,fg73r477,fg73r496],[1,714208730518395216,4497733790220223488,376870334908574208,47620012528588093,1871996560201537536,1871996560201537536,1871996560201537536,376870334908574208,2248866895110111744,73755347806292022,53465871993417936]⟩,⟨[fg73r492,fg73r504,fg73r445,fg73r473,fg73r447,fg73r494,fg73r34,fg73r505,fg73r501,fg73r477,fg73r496],[1,1871996560201537536,2625737230018685952,714208730518395216,47620012528588093,1871996560201537536,5251474460037371904,753740669817148416,376870334908574208,73755347806292022,53465871993417936]⟩,⟨[fg73r492,fg73r485,fg73r134,fg73r447,fg73r494,fg73r474,fg73r500,fg73r501,fg73r506,fg73r507,fg73r121,fg73r480],[1,753740669817148416,753740669817148416,47620012528588093,1871996560201537536,1871996560201537536,1118255890384389120,376870334908574208,73755347806292022,53465871993417936,364515220567240704,-289446957420785580]⟩,⟨[fg73r492,fg73r485,fg73r134,fg73r447,fg73r494,fg73r474,fg73r500,fg73r501,fg73r506,fg73r508,fg73r121,fg73r482],[1,753740669817148416,753740669817148416,47620012528588093,1871996560201537536,1871996560201537536,1118255890384389120,376870334908574208,73755347806292022,53465871993417936,364515220567240704,-289446957420785580]⟩,⟨[fg73r492,fg73r485,fg73r134,fg73r447,fg73r494,fg73r474,fg73r500,fg73r501,fg73r506,fg73r509,fg73r121,fg73r484],[1,753740669817148416,753740669817148416,47620012528588093,1871996560201537536,1871996560201537536,1118255890384389120,376870334908574208,73755347806292022,53465871993417936,364515220567240704,289446957420785580]⟩,⟨[fg73r492,fg73r121,fg73r485,fg73r486,fg73r447,fg73r494,fg73r487,fg73r501,fg73r506,fg73r510,fg73r491],[1,1118255890384389120,2625737230018685952,753740669817148416,47620012528588093,1871996560201537536,1871996560201537536,376870334908574208,73755347806292022,53465871993417936,206589734103632100]⟩,⟨[fg73r511,fg73r61,fg73r512,fg73r218,fg73r513,fg73r493,fg73r447,fg73r139,fg73r500,fg73r490,fg73r506,fg73r514,fg73r515],[1,3784462899138314468,935320053132856684,1595975172407706624,1851691365742222268,81080167653869932,54420533233798232,81080167653869932,4719782952271171152,854239885478986752,83740001551829165,59960417672951624,996036341001832092]⟩,⟨[fg73r511,fg73r493,fg73r480,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r512,fg73r490,fg73r506,fg73r509,fg73r515],[3,2094931868703832064,76720917621009049,6752583393844624384,2094931868703832064,163261599701394696,2094931868703832064,4787925517223119872,4657651525140792320,2562719656436960256,251220004655487495,179881253018854872,6691491754489940812]⟩,⟨[fg73r511,fg73r493,fg73r516,fg73r218,fg73r517,fg73r518,fg73r139,fg73r519,fg73r61,fg73r490,fg73r477,fg73r520,fg73r521],[3,2094931868703832064,6752583393844624384,9343407082017201068,2197101829050543188,2460549696090249132,2094931868703832064,163261599701394696,6752583393844624384,2562719656436960256,251220004655487495,179881253018854872,462922841435555567]⟩,⟨[fg73r511,fg73r522,fg73r516,fg73r218,fg73r517,fg73r518,fg73r519,fg73r61,fg73r490,fg73r506,fg73r520,fg73r484],[1,2094931868703832064,5044103622886650880,6606022141845453796,34056653448903708,820183232030083044,54420533233798232,7139035491590482944,854239885478986752,83740001551829165,59960417672951624,503462925262490533]⟩,⟨[fg73r511,fg73r522,fg73r516,fg73r218,fg73r517,fg73r518,fg73r519,fg73r490,fg73r61,fg73r506,fg73r507,fg73r523],[1,2094931868703832064,5044103622886650880,6606022141845453796,34056653448903708,820183232030083044,54420533233798232,854239885478986752,7139035491590482944,83740001551829165,59960417672951624,323581672243635661]⟩,⟨[fg73r511,fg73r522,fg73r516,fg73r218,fg73r517,fg73r518,fg73r490,fg73r519,fg73r61,fg73r506,fg73r509,fg73r524],[1,2094931868703832064,5044103622886650880,6606022141845453796,34056653448903708,820183232030083044,854239885478986752,54420533233798232,7139035491590482944,83740001551829165,59960417672951624,323581672243635661]⟩,⟨[fg73r511,fg73r498,fg73r34,fg73r1,fg73r525,fg73r526,fg73r139,fg73r493,fg73r194,fg73r296,fg73r519,fg73r527,fg73r528],[1,1595975172407706624,2931402360650758144,130273992082327552,58869892800569548,820183232030083044,741735286928719872,741735286928719872,854239885478986752,130273992082327552,54420533233798232,83740001551829165,59960417672951624]⟩,⟨[fg73r511,fg73r525,fg73r34,fg73r218,fg73r526,fg73r61,fg73r529,fg73r519,fg73r527,fg73r103,fg73r528],[1,800605179729289420,5898343508365637632,741735286928719872,820183232030083044,1240691983224845312,854239885478986752,54420533233798232,83740001551829165,2094931868703832064,59960417672951624]⟩,⟨[fg73r511,fg73r498,fg73r504,fg73r194,fg73r516,fg73r526,fg73r218,fg73r525,fg73r519,fg73r527,fg73r32,fg73r528],[1,854239885478986752,2094931868703832064,854239885478986752,5898343508365637632,820183232030083044,6640078795294357504,800605179729289420,54420533233798232,83740001551829165,7993275377069469696,59960417672951624]⟩,⟨[fg73r511,fg73r488,fg73r525,fg73r218,fg73r526,fg73r490,fg73r500,fg73r519,fg73r527,fg73r530,fg73r531,fg73r528],[1,2094931868703832064,800605179729289420,1595975172407706624,820183232030083044,5044103622886650880,854239885478986752,54420533233798232,83740001551829165,854239885478986752,7993275377069469696,59960417672951624]⟩,⟨[fg73r511,fg73r532,fg73r218,fg73r526,fg73r525,fg73r89,fg73r490,fg73r61,fg73r519,fg73r527,fg73r533,fg73r528],[1,854239885478986752,741735286928719872,820183232030083044,800605179729289420,5044103622886650880,854239885478986752,2094931868703832064,54420533233798232,83740001551829165,2094931868703832064,59960417672951624]⟩,⟨[fg73r511,fg73r534,fg73r32,fg73r519,fg73r516,fg73r526,fg73r535,fg73r194,fg73r218,fg73r506,fg73r536,fg73r537],[1,854239885478986752,7993275377069469696,54420533233798232,5898343508365637632,820183232030083044,2094931868703832064,854239885478986752,6640078795294357504,83740001551829165,59960417672951624,200151294932322355]⟩,⟨[fg73r511,fg73r123,fg73r526,fg73r538,fg73r139,fg73r218,fg73r519,fg73r34,fg73r506,fg73r536,fg73r493,fg73r537],[3,2562719656436960256,2460549696090249132,4657651525140792320,2094931868703832064,130273992082327552,163261599701394696,9315303050281584640,251220004655487495,179881253018854872,2094931868703832064,76720917621009049]⟩,⟨[fg73r511,fg73r539,fg73r32,fg73r526,fg73r540,fg73r541,fg73r218,fg73r194,fg73r477,fg73r507,fg73r34,fg73r519],[1,2094931868703832064,2094931868703832064,820183232030083044,854239885478986752,200151294932322355,741735286928719872,854239885478986752,83740001551829165,59960417672951624,5898343508365637632,54420533233798232]⟩,⟨[fg73r511,fg73r542,fg73r32,fg73r526,fg73r540,fg73r543,fg73r218,fg73r194,fg73r506,fg73r508,fg73r34,fg73r519],[1,2094931868703832064,2094931868703832064,820183232030083044,854239885478986752,200151294932322355,741735286928719872,854239885478986752,83740001551829165,59960417672951624,5898343508365637632,54420533233798232]⟩,⟨[fg73r511,fg73r544,fg73r500,fg73r61,fg73r526,fg73r218,fg73r519,fg73r545,fg73r546,fg73r506,fg73r509,fg73r490],[3,970745016730906983,2400048276462420992,2400048276462420992,4941933662539939756,3547233533998274560,163261599701394696,3183065648049382912,620345991612422656,251220004655487495,179881253018854872,2562719656436960256]⟩,⟨[fg73r511,fg73r547,fg73r548,fg73r61,fg73r500,fg73r218,fg73r546,fg73r519,fg73r545,fg73r506,fg73r549,fg73r490],[3,970745016730906983,4941933662539939756,2400048276462420992,2400048276462420992,3547233533998274560,620345991612422656,163261599701394696,3183065648049382912,251220004655487495,179881253018854872,2562719656436960256]⟩,⟨[fg73r550,fg73r474,fg73r493,fg73r447,fg73r494,fg73r121,fg73r475,fg73r495,fg73r473,fg73r477,fg73r496,fg73r485,fg73r497],[1,18188928,33401088,8885753,66802176,66802176,60520320,46960704,826272,3732075,2061747,66802176,60520320]⟩,⟨[fg73r550,fg73r551,fg73r500,fg73r498,fg73r447,fg73r493,fg73r121,fg73r473,fg73r502,fg73r477,fg73r496,fg73r499],[1,18188928,291351168,145511424,8885753,100203264,401141376,-84164832,291351168,3732075,2061747,13559616]⟩,⟨[fg73r550,fg73r504,fg73r473,fg73r34,fg73r474,fg73r447,fg73r494,fg73r485,fg73r498,fg73r477,fg73r496,fg73r499],[1,50101632,-15874272,104340096,68290560,8885753,100203264,50101632,27119232,3732075,2061747,13559616]⟩,⟨[fg73r550,fg73r551,fg73r500,fg73r498,fg73r447,fg73r493,fg73r121,fg73r473,fg73r501,fg73r477,fg73r496,fg73r502],[1,18188928,291351168,145511424,8885753,100203264,401141376,-84164832,13559616,3732075,2061747,291351168]⟩,⟨[fg73r550,fg73r473,fg73r34,fg73r474,fg73r475,fg73r447,fg73r494,fg73r503,fg73r504,fg73r476,fg73r498,fg73r477,fg73r496],[1,34227360,227525760,18188928,13559616,8885753,100203264,100203264,100203264,13559616,113762880,3732075,2061747]⟩,⟨[fg73r550,fg73r504,fg73r445,fg73r493,fg73r473,fg73r447,fg73r494,fg73r34,fg73r505,fg73r501,fg73r477,fg73r496],[1,91108800,145511424,9094464,43321824,8885753,91108800,254644992,36213696,13559616,3732075,2061747]⟩]
private theorem fg73k12:WidePrice73.allOkay73 12 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r550,fg73r485,fg73r121,fg73r447,fg73r494,fg73r474,fg73r500,fg73r134,fg73r501,fg73r552,fg73r553,fg73r554],[1,27119232,45964800,8885753,100203264,118392192,73084032,27119232,13559616,3732075,2061747,-16493976]⟩,⟨[fg73r550,fg73r485,fg73r121,fg73r447,fg73r494,fg73r474,fg73r500,fg73r134,fg73r501,fg73r552,fg73r555,fg73r556],[1,27119232,45964800,8885753,100203264,118392192,73084032,27119232,13559616,3732075,2061747,-16493976]⟩,⟨[fg73r550,fg73r485,fg73r134,fg73r447,fg73r494,fg73r474,fg73r500,fg73r501,fg73r552,fg73r557,fg73r121,fg73r558],[1,27119232,27119232,8885753,100203264,118392192,73084032,13559616,3732075,2061747,45964800,16493976]⟩,⟨[fg73r550,fg73r218,fg73r485,fg73r486,fg73r447,fg73r494,fg73r121,fg73r487,fg73r501,fg73r552,fg73r510,fg73r559],[1,18188928,127322496,27119232,8885753,100203264,73084032,118392192,13559616,3732075,2061747,13698639]⟩,⟨[fg73r560,fg73r485,fg73r473,fg73r498,fg73r474,fg73r475,fg73r447,fg73r494,fg73r493,fg73r129,fg73r477,fg73r496,fg73r497],[3,390615876352,-282527458700,195307938176,104380151040,685194469248,295976961171,494996027392,195307938176,685194469248,111668850438,13009863381,290407159104]⟩,⟨[fg73r560,fg73r121,fg73r498,fg73r447,fg73r493,fg73r500,fg73r473,fg73r488,fg73r501,fg73r477,fg73r496,fg73r502],[1,463608974592,458499478272,98658987057,230101321856,460202643712,-224381111684,34793383680,96802386368,37222950146,4336621127,494996027392]⟩,⟨[fg73r560,fg73r473,fg73r474,fg73r475,fg73r447,fg73r494,fg73r503,fg73r504,fg73r476,fg73r129,fg73r477,fg73r496],[1,-29073173508,34793383680,423706094592,98658987057,230101321856,195307938176,195307938176,96802386368,619014032768,37222950146,4336621127]⟩,⟨[fg73r560,fg73r473,fg73r475,fg73r34,fg73r447,fg73r494,fg73r485,fg73r529,fg73r501,fg73r477,fg73r496,fg73r474,fg73r505],[3,-673143335052,36496549120,680084972928,295976961171,690303965568,617310867328,31387052800,290407159104,111668850438,13009863381,690303965568,617310867328]⟩,⟨[fg73r560,fg73r485,fg73r476,fg73r475,fg73r447,fg73r494,fg73r474,fg73r500,fg73r134,fg73r129,fg73r561,fg73r553,fg73r554],[1,97653969088,96802386368,130744187328,98658987057,230101321856,230101321856,97653969088,97653969088,33090218240,37222950146,4336621127,-56095277921]⟩,⟨[fg73r560,fg73r485,fg73r476,fg73r475,fg73r447,fg73r494,fg73r474,fg73r500,fg73r134,fg73r129,fg73r561,fg73r555,fg73r556],[1,97653969088,96802386368,130744187328,98658987057,230101321856,230101321856,97653969088,97653969088,33090218240,37222950146,4336621127,-56095277921]⟩,⟨[fg73r560,fg73r485,fg73r134,fg73r476,fg73r475,fg73r447,fg73r494,fg73r474,fg73r500,fg73r129,fg73r561,fg73r557,fg73r558],[1,97653969088,97653969088,96802386368,130744187328,98658987057,230101321856,230101321856,97653969088,33090218240,37222950146,4336621127,56095277921]⟩,⟨[fg73r560,fg73r485,fg73r486,fg73r447,fg73r494,fg73r61,fg73r487,fg73r488,fg73r501,fg73r561,fg73r510,fg73r490,fg73r559],[3,1375498434816,685194469248,295976961171,690303965568,104380151040,653807416448,36496549120,290407159104,111668850438,13009863381,67883601920,136559184798]⟩,⟨[fg73r562,fg73r485,fg73r473,fg73r498,fg73r474,fg73r475,fg73r447,fg73r494,fg73r493,fg73r129,fg73r477,fg73r496,fg73r497],[3,390615876352,-282527458700,195307938176,104380151040,685194469248,295976961171,390615876352,195307938176,685194469248,111668850438,13009863381,342597234624]⟩,⟨[fg73r562,fg73r551,fg73r121,fg73r498,fg73r447,fg73r493,fg73r500,fg73r473,fg73r501,fg73r477,fg73r496,fg73r502],[1,34793383680,428815590912,458499478272,98658987057,195307938176,564582794752,-259174495364,114199078208,37222950146,4336621127,564582794752]⟩,⟨[fg73r562,fg73r473,fg73r474,fg73r475,fg73r447,fg73r494,fg73r503,fg73r504,fg73r476,fg73r129,fg73r477,fg73r496],[1,-29073173508,34793383680,423706094592,98658987057,195307938176,195307938176,195307938176,114199078208,619014032768,37222950146,4336621127]⟩,⟨[fg73r562,fg73r473,fg73r218,fg73r34,fg73r447,fg73r494,fg73r485,fg73r501,fg73r477,fg73r496,fg73r474,fg73r505],[1,-224381111684,33090218240,261488374656,98658987057,195307938176,195307938176,114199078208,37222950146,4336621127,230101321856,228398156416]⟩,⟨[fg73r562,fg73r485,fg73r476,fg73r475,fg73r447,fg73r494,fg73r474,fg73r500,fg73r134,fg73r129,fg73r561,fg73r553,fg73r554],[1,97653969088,114199078208,130744187328,98658987057,195307938176,230101321856,97653969088,97653969088,33090218240,37222950146,4336621127,-56095277921]⟩,⟨[fg73r562,fg73r485,fg73r476,fg73r475,fg73r447,fg73r494,fg73r474,fg73r500,fg73r134,fg73r129,fg73r561,fg73r555,fg73r556],[1,97653969088,114199078208,130744187328,98658987057,195307938176,230101321856,97653969088,97653969088,33090218240,37222950146,4336621127,-56095277921]⟩,⟨[fg73r562,fg73r485,fg73r134,fg73r476,fg73r475,fg73r447,fg73r494,fg73r474,fg73r500,fg73r129,fg73r561,fg73r557,fg73r558],[1,97653969088,97653969088,114199078208,130744187328,98658987057,195307938176,230101321856,97653969088,33090218240,37222950146,4336621127,56095277921]⟩,⟨[fg73r562,fg73r218,fg73r485,fg73r486,fg73r447,fg73r494,fg73r61,fg73r487,fg73r501,fg73r561,fg73r510,fg73r559],[1,1703165440,456796312832,228398156416,98658987057,195307938176,33090218240,230101321856,114199078208,37222950146,4336621127,45519728266]⟩,⟨[fg73r563,fg73r473,fg73r474,fg73r475,fg73r447,fg73r129,fg73r476,fg73r477,fg73r496],[1,-17248,30080,6528,2537,6528,958,557,84]⟩,⟨[fg73r563,fg73r473,fg73r474,fg73r475,fg73r447,fg73r129,fg73r476,fg73r477,fg73r564],[1,-17248,30080,6528,2537,6528,958,557,84]⟩,⟨[fg73r563,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r566,fg73r567,fg73r554],[1,6528,2537,30080,6528,958,557,84,-4312]⟩,⟨[fg73r563,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r566,fg73r564,fg73r554],[1,6528,2537,30080,6528,958,557,84,-4312]⟩,⟨[fg73r563,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r568,fg73r567,fg73r556],[1,6528,2537,30080,6528,958,557,84,-4312]⟩,⟨[fg73r563,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r569,fg73r567,fg73r558],[1,6528,2537,30080,6528,958,557,84,4312]⟩,⟨[fg73r563,fg73r218,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r488,fg73r570,fg73r489,fg73r567,fg73r559],[1,10496,26112,6528,2537,19584,23552,6528,958,557,84,3169]⟩,⟨[fg73r563,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r488,fg73r218,fg73r565,fg73r489,fg73r564,fg73r559],[1,26112,6528,2537,19584,23552,6528,10496,958,557,84,3169]⟩,⟨[fg73r563,fg73r218,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r488,fg73r565,fg73r489,fg73r571,fg73r572],[1,10496,26112,6528,2537,19584,23552,6528,958,557,84,3169]⟩,⟨[fg73r573,fg73r473,fg73r474,fg73r475,fg73r447,fg73r129,fg73r476,fg73r477,fg73r496],[1,-102297408,177263177,38775278,13854308,38775278,5566088,3320919,579250]⟩,⟨[fg73r573,fg73r473,fg73r474,fg73r475,fg73r447,fg73r129,fg73r476,fg73r477,fg73r564],[1,-102297408,177263177,38775278,13854308,38775278,5566088,3320919,579250]⟩,⟨[fg73r573,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r566,fg73r567,fg73r554],[1,38775278,13854308,177263177,38775278,5566088,3320919,579250,-25574352]⟩]
private theorem fg73k13:WidePrice73.allOkay73 12 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r573,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r566,fg73r564,fg73r554],[1,38775278,13854308,177263177,38775278,5566088,3320919,579250,-25574352]⟩,⟨[fg73r573,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r568,fg73r567,fg73r556],[1,38775278,13854308,177263177,38775278,5566088,3320919,579250,-25574352]⟩,⟨[fg73r573,fg73r129,fg73r447,fg73r474,fg73r475,fg73r565,fg73r569,fg73r567,fg73r558],[1,38775278,13854308,177263177,38775278,5566088,3320919,579250,25574352]⟩,⟨[fg73r573,fg73r218,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r488,fg73r570,fg73r489,fg73r567,fg73r559],[4,243749372,620404448,155101112,55417232,465303336,553951596,155101112,22264352,13283676,2317000,73890019]⟩,⟨[fg73r573,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r488,fg73r218,fg73r565,fg73r489,fg73r564,fg73r559],[4,620404448,155101112,55417232,465303336,553951596,155101112,243749372,22264352,13283676,2317000,73890019]⟩,⟨[fg73r573,fg73r218,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r488,fg73r565,fg73r489,fg73r571,fg73r572],[4,243749372,620404448,155101112,55417232,465303336,553951596,155101112,22264352,13283676,2317000,73890019]⟩]
private theorem fg73k14:WidePrice73.allOkay73 12 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r492,fg73r473,fg73r574,fg73r485,fg73r355,fg73r500,fg73r447,fg73r494,fg73r61,fg73r501,fg73r477,fg73r496,fg73r575],[1,-3029784389884679856,1871996560201537536,2625737230018685952,4497733790220223488,2625737230018685952,47620012528588093,1871996560201537536,5251474460037371904,376870334908574208,73755347806292022,53465871993417936,1871996560201537536]⟩,⟨[fg73r492,fg73r493,fg73r576,fg73r485,fg73r473,fg73r447,fg73r494,fg73r61,fg73r577,fg73r476,fg73r501,fg73r477,fg73r496,fg73r475],[1,623998853400512512,2495995413602050048,2495995413602050048,2586205290719932752,47620012528588093,1247997706801025024,1247997706801025024,1247997706801025024,129741816416635904,247128518491938304,73755347806292022,53465871993417936,129741816416635904]⟩,⟨[fg73r492,fg73r577,fg73r485,fg73r473,fg73r501,fg73r447,fg73r494,fg73r61,fg73r212,fg73r493,fg73r477,fg73r496,fg73r576],[1,1377739523217660928,2755479046435321856,2845688923553204560,376870334908574208,47620012528588093,1247997706801025024,1507481339634296832,129741816416635904,623998853400512512,73755347806292022,53465871993417936,2755479046435321856]⟩,⟨[fg73r492,fg73r577,fg73r485,fg73r473,fg73r447,fg73r494,fg73r474,fg73r212,fg73r501,fg73r477,fg73r496,fg73r493,fg73r576],[1,875245743339561984,1750491486679123968,835713804040808784,47620012528588093,1750491486679123968,1507481339634296832,632235596294734848,376870334908574208,73755347806292022,53465871993417936,121505073522413568,1750491486679123968]⟩,⟨[fg73r492,fg73r577,fg73r485,fg73r473,fg73r447,fg73r494,fg73r493,fg73r212,fg73r474,fg73r501,fg73r477,fg73r496,fg73r576],[1,875245743339561984,1750491486679123968,835713804040808784,47620012528588093,1750491486679123968,121505073522413568,632235596294734848,1507481339634296832,376870334908574208,73755347806292022,53465871993417936,1750491486679123968]⟩,⟨[fg73r578,fg73r61,fg73r579,fg73r218,fg73r513,fg73r493,fg73r447,fg73r494,fg73r500,fg73r501,fg73r580,fg73r581,fg73r582],[1,2335264163629166016,826358936414528400,1401850957496366080,1654141760409397584,72618266597379984,47620012528588093,1799378293604157552,4961001393647851968,376870334908574208,73755347806292022,53465871993417936,877136553865939024]⟩,⟨[fg73r578,fg73r493,fg73r480,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r579,fg73r501,fg73r580,fg73r583,fg73r582],[1,623998853400512512,22552469279470676,2755479046435321856,129741816416635904,47620012528588093,1247997706801025024,1401850957496366080,1377739523217660928,376870334908574208,73755347806292022,53465871993417936,1979897727472204080]⟩,⟨[fg73r578,fg73r584,fg73r480,fg73r516,fg73r501,fg73r585,fg73r586,fg73r494,fg73r493,fg73r34,fg73r580,fg73r583,fg73r218],[1,47620012528588093,22552469279470676,1247997706801025024,376870334908574208,1377739523217660928,727961306434529683,1247997706801025024,623998853400512512,1507481339634296832,73755347806292022,53465871993417936,1272109141079730176]⟩,⟨[fg73r578,fg73r493,fg73r516,fg73r218,fg73r517,fg73r587,fg73r494,fg73r584,fg73r61,fg73r501,fg73r496,fg73r588,fg73r521],[1,623998853400512512,2755479046435321856,3507551787148556691,649778216783131245,727961306434529683,1247997706801025024,47620012528588093,1507481339634296832,376870334908574208,73755347806292022,53465871993417936,137845146700783132]⟩,⟨[fg73r578,fg73r522,fg73r516,fg73r218,fg73r517,fg73r587,fg73r494,fg73r584,fg73r61,fg73r501,fg73r580,fg73r588,fg73r484],[1,1871996560201537536,5251474460037371904,6627546054151119251,25779363382618733,727961306434529683,1871996560201537536,47620012528588093,5251474460037371904,376870334908574208,73755347806292022,53465871993417936,449844573401039388]⟩,⟨[fg73r578,fg73r522,fg73r516,fg73r218,fg73r517,fg73r587,fg73r494,fg73r501,fg73r584,fg73r61,fg73r580,fg73r589,fg73r523],[1,1871996560201537536,5251474460037371904,6627546054151119251,25779363382618733,727961306434529683,1871996560201537536,376870334908574208,47620012528588093,5251474460037371904,73755347806292022,53465871993417936,289446957420785580]⟩,⟨[fg73r578,fg73r522,fg73r516,fg73r218,fg73r517,fg73r587,fg73r494,fg73r584,fg73r61,fg73r501,fg73r580,fg73r583,fg73r524],[1,1871996560201537536,5251474460037371904,6627546054151119251,25779363382618733,727961306434529683,1871996560201537536,47620012528588093,5251474460037371904,376870334908574208,73755347806292022,53465871993417936,289446957420785580]⟩,⟨[fg73r578,fg73r498,fg73r34,fg73r218,fg73r525,fg73r586,fg73r494,fg73r504,fg73r501,fg73r584,fg73r590,fg73r591],[1,753740669817148416,5251474460037371904,648110287679217664,714208730518395216,727961306434529683,1871996560201537536,1871996560201537536,376870334908574208,47620012528588093,73755347806292022,53465871993417936]⟩,⟨[fg73r578,fg73r488,fg73r525,fg73r218,fg73r497,fg73r586,fg73r494,fg73r490,fg73r500,fg73r584,fg73r590,fg73r530,fg73r531,fg73r591],[1,1871996560201537536,714208730518395216,1401850957496366080,376870334908574208,727961306434529683,1871996560201537536,2625737230018685952,2625737230018685952,47620012528588093,73755347806292022,753740669817148416,5251474460037371904,53465871993417936]⟩,⟨[fg73r578,fg73r532,fg73r516,fg73r61,fg73r218,fg73r586,fg73r494,fg73r493,fg73r501,fg73r584,fg73r590,fg73r525,fg73r591],[1,1377739523217660928,2755479046435321856,1507481339634296832,2779590480714027008,727961306434529683,1247997706801025024,623998853400512512,376870334908574208,47620012528588093,73755347806292022,90209877117882704,53465871993417936]⟩,⟨[fg73r511,fg73r592,fg73r593,fg73r218,fg73r493,fg73r447,fg73r139,fg73r500,fg73r594,fg73r129,fg73r506,fg73r514,fg73r515],[1,947437026174555,931530305028158464,1595975172407706624,1008820724577330176,54420533233798232,1008820724577330176,931530305028158464,931530305028158464,1940351029605488640,83740001551829165,59960417672951624,988456844792435652]⟩,⟨[fg73r511,fg73r493,fg73r480,fg73r218,fg73r500,fg73r447,fg73r139,fg73r594,fg73r593,fg73r129,fg73r506,fg73r509,fg73r515],[1,1008820724577330176,180828690045029427,1595975172407706624,931530305028158464,54420533233798232,1008820724577330176,931530305028158464,931530305028158464,1940351029605488640,83740001551829165,59960417672951624,988456844792435652]⟩,⟨[fg73r511,fg73r493,fg73r525,fg73r500,fg73r61,fg73r595,fg73r447,fg73r139,fg73r218,fg73r490,fg73r596,fg73r597,fg73r598,fg73r515],[3,2094931868703832064,306883670484036196,6752583393844624384,2094931868703832064,2328825762570396160,163261599701394696,2094931868703832064,4787925517223119872,2562719656436960256,2077605757914908665,179881253018854872,251220004655487495,6691491754489940812]⟩,⟨[fg73r511,fg73r493,fg73r525,fg73r500,fg73r61,fg73r595,fg73r447,fg73r139,fg73r218,fg73r490,fg73r599,fg73r600,fg73r515,fg73r601],[3,2094931868703832064,306883670484036196,6752583393844624384,2094931868703832064,2328825762570396160,163261599701394696,2094931868703832064,4787925517223119872,2562719656436960256,179881253018854872,2328825762570396160,6691491754489940812,251220004655487495]⟩,⟨[fg73r511,fg73r493,fg73r525,fg73r500,fg73r61,fg73r602,fg73r447,fg73r139,fg73r218,fg73r490,fg73r515,fg73r595,fg73r598,fg73r528],[3,2094931868703832064,306883670484036196,6752583393844624384,2094931868703832064,2077605757914908665,163261599701394696,2094931868703832064,4787925517223119872,2562719656436960256,6691491754489940812,2328825762570396160,251220004655487495,179881253018854872]⟩,⟨[fg73r511,fg73r493,fg73r525,fg73r218,fg73r34,fg73r595,fg73r526,fg73r139,fg73r500,fg73r194,fg73r519,fg73r527,fg73r603,fg73r528],[3,2094931868703832064,306883670484036196,4787925517223119872,4657651525140792320,2328825762570396160,2460549696090249132,2094931868703832064,4657651525140792320,2562719656436960256,163261599701394696,251220004655487495,2328825762570396160,179881253018854872]⟩,⟨[fg73r511,fg73r493,fg73r525,fg73r500,fg73r595,fg73r526,fg73r139,fg73r61,fg73r218,fg73r490,fg73r519,fg73r527,fg73r603,fg73r528],[3,2094931868703832064,306883670484036196,6752583393844624384,2328825762570396160,2460549696090249132,2094931868703832064,2094931868703832064,4787925517223119872,2562719656436960256,163261599701394696,251220004655487495,2328825762570396160,179881253018854872]⟩,⟨[fg73r511,fg73r493,fg73r525,fg73r500,fg73r595,fg73r218,fg73r139,fg73r519,fg73r490,fg73r604,fg73r605,fg73r598,fg73r498,fg73r606],[3,2094931868703832064,306883670484036196,1581727527424104222,790863763712052111,4297429452716691855,2094931868703832064,163261599701394696,2562719656436960256,179881253018854872,2585427933210260081,251220004655487495,490496064506428017,702905358757959312]⟩,⟨[fg73r511,fg73r594,fg73r493,fg73r607,fg73r218,fg73r447,fg73r139,fg73r500,fg73r515,fg73r608,fg73r477,fg73r609,fg73r482],[1,284746628492995584,362037048042167296,646783676535162880,949191495872543744,54420533233798232,1655604401112493056,1578313981563321344,988456844792435652,-931530305028158464,83740001551829165,59960417672951624,180828690045029427]⟩,⟨[fg73r511,fg73r218,fg73r608,fg73r594,fg73r493,fg73r500,fg73r447,fg73r139,fg73r515,fg73r129,fg73r506,fg73r610,fg73r611],[1,1595975172407706624,-931530305028158464,931530305028158464,1008820724577330176,931530305028158464,54420533233798232,1008820724577330176,988456844792435652,1940351029605488640,83740001551829165,59960417672951624,180828690045029427]⟩,⟨[fg73r511,fg73r139,fg73r608,fg73r493,fg73r500,fg73r447,fg73r218,fg73r515,fg73r594,fg73r129,fg73r477,fg73r549,fg73r612],[1,1008820724577330176,-931530305028158464,1008820724577330176,931530305028158464,54420533233798232,1595975172407706624,988456844792435652,931530305028158464,1940351029605488640,83740001551829165,59960417672951624,180828690045029427]⟩,⟨[fg73r511,fg73r218,fg73r534,fg73r516,fg73r526,fg73r608,fg73r519,fg73r32,fg73r194,fg73r506,fg73r536,fg73r613,fg73r537],[1,2450215057886693376,5044103622886650880,5898343508365637632,5010046969437747172,2094931868703832064,54420533233798232,7993275377069469696,854239885478986752,83740001551829165,59960417672951624,2094931868703832064,-323581672243635661]⟩,⟨[fg73r511,fg73r607,fg73r608,fg73r61,fg73r218,fg73r534,fg73r447,fg73r139,fg73r614,fg73r594,fg73r34,fg73r506,fg73r536,fg73r537],[1,152555254138945054,-437301882631940638,1484710852148051848,1311228543914711040,132191374354050530,54420533233798232,305110508277890108,2074567988918937540,284746628492995584,5003375863316861832,83740001551829165,59960417672951624,271337952055571251]⟩,⟨[fg73r511,fg73r608,fg73r516,fg73r526,fg73r538,fg73r89,fg73r490,fg73r61,fg73r519,fg73r506,fg73r536,fg73r575,fg73r537],[1,2094931868703832064,3448128450478944256,5010046969437747172,5044103622886650880,1595975172407706624,854239885478986752,5543060319182776320,54420533233798232,83740001551829165,59960417672951624,2094931868703832064,-323581672243635661]⟩,⟨[fg73r511,fg73r615,fg73r541,fg73r616,fg73r608,fg73r447,fg73r34,fg73r218,fg73r194,fg73r477,fg73r507,fg73r61,fg73r519],[1,2522051811443325440,306931280617195699,427119942739493376,-427119942739493376,34056653448903708,5898343508365637632,1595975172407706624,854239885478986752,83740001551829165,59960417672951624,2094931868703832064,20363879784894524]⟩,⟨[fg73r511,fg73r519,fg73r34,fg73r608,fg73r526,fg73r617,fg73r618,fg73r123,fg73r546,fg73r477,fg73r507,fg73r541],[1,54420533233798232,5898343508365637632,1932089378600922624,2238516809846359012,886808383499568640,644029792866974208,854239885478986752,32568498020581888,83740001551829165,59960417672951624,-323581672243635661]⟩,⟨[fg73r511,fg73r608,fg73r61,fg73r594,fg73r619,fg73r519,fg73r447,fg73r218,fg73r615,fg73r129,fg73r477,fg73r507,fg73r541],[1,-427119942739493376,2094931868703832064,5898343508365637632,5471223565626144256,20363879784894524,34056653448903708,1595975172407706624,2522051811443325440,16840790639617926144,83740001551829165,59960417672951624,306931280617195699]⟩]
private theorem fg73k15:WidePrice73.allOkay73 13 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r511,fg73r516,fg73r218,fg73r608,fg73r526,fg73r61,fg73r519,fg73r617,fg73r490,fg73r477,fg73r507,fg73r575,fg73r541],[1,5044103622886650880,1595975172407706624,2094931868703832064,5010046969437747172,7139035491590482944,54420533233798232,5044103622886650880,854239885478986752,83740001551829165,59960417672951624,2094931868703832064,-323581672243635661]⟩,⟨[fg73r511,fg73r620,fg73r543,fg73r616,fg73r608,fg73r447,fg73r34,fg73r218,fg73r194,fg73r506,fg73r508,fg73r61,fg73r519],[1,2522051811443325440,306931280617195699,427119942739493376,-427119942739493376,34056653448903708,5898343508365637632,1595975172407706624,854239885478986752,83740001551829165,59960417672951624,2094931868703832064,20363879784894524]⟩,⟨[fg73r511,fg73r519,fg73r34,fg73r608,fg73r526,fg73r617,fg73r618,fg73r123,fg73r546,fg73r506,fg73r508,fg73r524],[1,54420533233798232,5898343508365637632,1932089378600922624,2238516809846359012,886808383499568640,644029792866974208,854239885478986752,32568498020581888,83740001551829165,59960417672951624,323581672243635661]⟩,⟨[fg73r511,fg73r218,fg73r61,fg73r519,fg73r619,fg73r594,fg73r447,fg73r620,fg73r608,fg73r129,fg73r506,fg73r508,fg73r543],[1,1595975172407706624,2094931868703832064,20363879784894524,5471223565626144256,5898343508365637632,34056653448903708,2522051811443325440,-427119942739493376,16840790639617926144,83740001551829165,59960417672951624,306931280617195699]⟩,⟨[fg73r511,fg73r61,fg73r519,fg73r218,fg73r526,fg73r516,fg73r608,fg73r617,fg73r490,fg73r506,fg73r508,fg73r575,fg73r524],[1,7139035491590482944,54420533233798232,1595975172407706624,5010046969437747172,5044103622886650880,2094931868703832064,5044103622886650880,854239885478986752,83740001551829165,59960417672951624,2094931868703832064,323581672243635661]⟩,⟨[fg73r511,fg73r594,fg73r608,fg73r500,fg73r621,fg73r622,fg73r139,fg73r218,fg73r493,fg73r129,fg73r506,fg73r549,fg73r623],[1,931530305028158464,-931530305028158464,931530305028158464,-54420533233798232,180828690045029427,1008820724577330176,1595975172407706624,1008820724577330176,1940351029605488640,83740001551829165,59960417672951624,-1042877378026233884]⟩,⟨[fg73r511,fg73r493,fg73r594,fg73r621,fg73r608,fg73r500,fg73r139,fg73r623,fg73r218,fg73r129,fg73r477,fg73r549,fg73r624],[1,1008820724577330176,931530305028158464,-54420533233798232,-931530305028158464,931530305028158464,1008820724577330176,-1042877378026233884,1595975172407706624,1940351029605488640,83740001551829165,59960417672951624,180828690045029427]⟩,⟨[fg73r511,fg73r500,fg73r621,fg73r594,fg73r34,fg73r608,fg73r623,fg73r218,fg73r618,fg73r129,fg73r506,fg73r549,fg73r625],[3,1281359828218480128,-163261599701394696,1281359828218480128,15132310868659952640,6284795606111496192,4941933662539939756,2265873705779794432,2522051811443325440,1281359828218480128,251220004655487495,179881253018854872,970745016730906983]⟩,⟨[fg73r511,fg73r89,fg73r545,fg73r621,fg73r608,fg73r61,fg73r623,fg73r218,fg73r490,fg73r506,fg73r549,fg73r575,fg73r625],[3,-5044103622886650880,5044103622886650880,-163261599701394696,1240691983224845312,1240691983224845312,4941933662539939756,4787925517223119872,2562719656436960256,251220004655487495,179881253018854872,1240691983224845312,970745016730906983]⟩,⟨[fg73r511,fg73r594,fg73r626,fg73r500,fg73r627,fg73r608,fg73r139,fg73r218,fg73r493,fg73r129,fg73r506,fg73r549,fg73r548],[3,2794590915084475392,54420533233798232,2794590915084475392,542486070135088281,-2794590915084475392,3026462173731990528,4787925517223119872,3026462173731990528,5821053088816465920,251220004655487495,179881253018854872,-3074211600844903420]⟩,⟨[fg73r511,fg73r548,fg73r493,fg73r34,fg73r500,fg73r608,fg73r628,fg73r139,fg73r519,fg73r594,fg73r477,fg73r549,fg73r218,fg73r629],[3,752069925132275628,2379678497196827648,6467836765351628800,854239885478986752,-854239885478986752,3233918382675814400,2379678497196827648,163261599701394696,854239885478986752,251220004655487495,179881253018854872,1554007134547305472,219094231867506841]⟩,⟨[fg73r511,fg73r630,fg73r626,fg73r500,fg73r608,fg73r548,fg73r516,fg73r61,fg73r490,fg73r477,fg73r549,fg73r575,fg73r629],[3,15132310868659952640,54420533233798232,4787925517223119872,6284795606111496192,15084561441547039748,10344385351436832768,21417106474771448832,2562719656436960256,251220004655487495,179881253018854872,6284795606111496192,-970745016730906983]⟩,⟨[fg73r511,fg73r594,fg73r608,fg73r500,fg73r545,fg73r631,fg73r139,fg73r218,fg73r493,fg73r129,fg73r506,fg73r549,fg73r632],[1,449320464908079992,-449320464908079992,449320464908079992,602762300150098090,54420533233798232,647163344487271322,1595975172407706624,647163344487271322,493721509245253224,83740001551829165,59960417672951624,24037164552278708]⟩,⟨[fg73r550,fg73r473,fg73r574,fg73r485,fg73r355,fg73r500,fg73r447,fg73r494,fg73r61,fg73r501,fg73r477,fg73r496,fg73r575],[1,-184368096,118392192,145511424,263903616,145511424,8885753,100203264,309211776,13559616,3732075,2061747,118392192]⟩,⟨[fg73r550,fg73r493,fg73r576,fg73r485,fg73r473,fg73r447,fg73r494,fg73r474,fg73r577,fg73r476,fg73r501,fg73r477,fg73r496,fg73r475],[5,100203264,400813056,400813056,271340064,44428765,400813056,291351168,200406528,35392896,32405184,18660375,10308735,35392896]⟩,⟨[fg73r550,fg73r577,fg73r485,fg73r473,fg73r501,fg73r447,fg73r494,fg73r474,fg73r61,fg73r493,fg73r477,fg73r496,fg73r576],[1,54238464,108476928,96739488,13559616,8885753,73084032,37034496,35392896,27119232,3732075,2061747,108476928]⟩,⟨[fg73r550,fg73r577,fg73r485,fg73r473,fg73r447,fg73r494,fg73r474,fg73r212,fg73r501,fg73r477,fg73r496,fg73r493,fg73r576],[1,42440832,84881664,49548960,8885753,84881664,72427392,11797632,13559616,3732075,2061747,15321600,84881664]⟩,⟨[fg73r550,fg73r577,fg73r485,fg73r473,fg73r447,fg73r212,fg73r493,fg73r494,fg73r474,fg73r501,fg73r477,fg73r496,fg73r576],[1,42440832,84881664,49548960,8885753,11797632,15321600,84881664,72427392,13559616,3732075,2061747,84881664]⟩,⟨[fg73r633,fg73r513,fg73r579,fg73r218,fg73r61,fg73r493,fg73r447,fg73r494,fg73r500,fg73r501,fg73r567,fg73r634,fg73r635],[1,35366220,54794556,48121472,52999056,27675324,8885753,72527940,180321552,13559616,3732075,2061747,79859143]⟩,⟨[fg73r633,fg73r493,fg73r554,fg73r500,fg73r61,fg73r636,fg73r587,fg73r494,fg73r218,fg73r501,fg73r567,fg73r637,fg73r638],[1,39464064,3238056,133166592,72427392,45739080,20844216,60739200,2382392,13559616,3732075,2061747,8885753]⟩,⟨[fg73r633,fg73r493,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r638,fg73r61,fg73r501,fg73r567,fg73r639,fg73r640],[1,39464064,133166592,135548984,45739080,20844216,60739200,8885753,72427392,13559616,3732075,2061747,2947185]⟩,⟨[fg73r633,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r501,fg73r638,fg73r61,fg73r567,fg73r641,fg73r642],[1,118392192,291022848,332869304,6275016,20844216,100203264,13559616,8885753,309211776,3732075,2061747,16493976]⟩,⟨[fg73r633,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r638,fg73r61,fg73r501,fg73r567,fg73r637,fg73r643],[1,118392192,291022848,332869304,6275016,20844216,100203264,8885753,309211776,13559616,3732075,2061747,16493976]⟩,⟨[fg73r633,fg73r498,fg73r34,fg73r12,fg73r525,fg73r644,fg73r494,fg73r493,fg73r504,fg73r501,fg73r645,fg73r638,fg73r646],[1,48121472,207013888,23815552,31414048,20844216,55385472,21002240,55385472,13559616,3732075,8885753,2061747]⟩,⟨[fg73r633,fg73r498,fg73r504,fg73r516,fg73r644,fg73r494,fg73r218,fg73r525,fg73r501,fg73r645,fg73r638,fg73r647,fg73r646],[1,27119232,118392192,291022848,20844216,409415040,312025088,52416288,13559616,3732075,8885753,309211776,2061747]⟩,⟨[fg73r633,fg73r488,fg73r525,fg73r218,fg73r497,fg73r644,fg73r494,fg73r490,fg73r500,fg73r645,fg73r638,fg73r530,fg73r531,fg73r646],[1,118392192,52416288,48121472,13559616,20844216,100203264,163700352,127322496,3732075,8885753,27119232,309211776,2061747]⟩,⟨[fg73r633,fg73r532,fg73r516,fg73r61,fg73r218,fg73r644,fg73r494,fg73r493,fg73r501,fg73r645,fg73r638,fg73r525,fg73r646],[1,66583296,133166592,72427392,114704768,20844216,60739200,39464064,13559616,3732075,8885753,12952224,2061747]⟩,⟨[fg73r633,fg73r648,fg73r500,fg73r218,fg73r644,fg73r494,fg73r34,fg73r649,fg73r501,fg73r567,fg73r650,fg73r493,fg73r638],[1,66583296,60739200,48121472,20844216,60739200,72427392,3238056,13559616,3732075,2061747,39464064,8885753]⟩,⟨[fg73r633,fg73r218,fg73r651,fg73r493,fg73r644,fg73r494,fg73r34,fg73r638,fg73r501,fg73r652,fg73r653,fg73r500,fg73r654],[1,48121472,66583296,39464064,20844216,60739200,72427392,8885753,13559616,3732075,2061747,60739200,3238056]⟩,⟨[fg73r633,fg73r655,fg73r218,fg73r61,fg73r644,fg73r494,fg73r656,fg73r638,fg73r545,fg73r500,fg73r501,fg73r567,fg73r637],[1,16493976,17697152,21494016,81692856,100203264,15212160,8885753,42331392,121697280,13559616,3732075,2061747]⟩,⟨[fg73r633,fg73r657,fg73r61,fg73r658,fg73r218,fg73r494,fg73r656,fg73r659,fg73r545,fg73r500,fg73r501,fg73r567,fg73r653],[1,16493976,21494016,-8885753,17697152,100203264,15212160,81692856,42331392,121697280,13559616,3732075,2061747]⟩,⟨[fg73r633,fg73r499,fg73r638,fg73r660,fg73r661,fg73r494,fg73r516,fg73r34,fg73r218,fg73r652,fg73r653,fg73r493,fg73r662],[1,13559616,8885753,66583296,20844216,60739200,60739200,72427392,42277376,3732075,2061747,39464064,3238056]⟩]
private theorem fg73k16:WidePrice73.allOkay73 13 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r633,fg73r661,fg73r638,fg73r497,fg73r663,fg73r500,fg73r490,fg73r218,fg73r494,fg73r493,fg73r652,fg73r653,fg73r531,fg73r662],[1,20844216,8885753,13559616,66583296,60739200,72427392,48121472,60739200,39464064,3732075,2061747,45308160,3238056]⟩,⟨[fg73r633,fg73r664,fg73r661,fg73r61,fg73r218,fg73r494,fg73r656,fg73r638,fg73r545,fg73r500,fg73r501,fg73r567,fg73r653],[1,16493976,81692856,21494016,17697152,100203264,15212160,8885753,42331392,121697280,13559616,3732075,2061747]⟩,⟨[fg73r560,fg73r473,fg73r574,fg73r485,fg73r355,fg73r500,fg73r447,fg73r494,fg73r61,fg73r490,fg73r501,fg73r477,fg73r496,fg73r575],[1,-454482433540,230101321856,458499478272,688600800128,423706094592,98658987057,230101321856,916998956544,34793383680,96802386368,37222950146,4336621127,230101321856]⟩,⟨[fg73r560,fg73r493,fg73r576,fg73r485,fg73r473,fg73r447,fg73r494,fg73r474,fg73r577,fg73r476,fg73r129,fg73r477,fg73r496,fg73r475],[5,195307938176,781231752704,781231752704,49942070636,493294935285,955198671104,564582794752,390615876352,484011931840,751374905728,186114750730,21683105635,946682843904]⟩,⟨[fg73r560,fg73r577,fg73r485,fg73r473,fg73r501,fg73r447,fg73r494,fg73r594,fg73r61,fg73r476,fg73r493,fg73r477,fg73r496,fg73r576],[7,1377201600256,3209496347904,3016030166372,116753826368,690612909399,922108452864,455093147392,2075848433408,560862878208,688600800128,260560651022,30356347889,3209496347904]⟩,⟨[fg73r560,fg73r577,fg73r485,fg73r473,fg73r447,fg73r494,fg73r500,fg73r61,fg73r665,fg73r501,fg73r477,fg73r496,fg73r493,fg73r576],[3,915295791104,1375498434816,1617650890868,295976961171,460202643712,455093147392,1474769089536,52190075520,342597234624,111668850438,13009863381,230101321856,1830591582208]⟩,⟨[fg73r560,fg73r577,fg73r485,fg73r473,fg73r447,fg73r494,fg73r61,fg73r212,fg73r474,fg73r665,fg73r501,fg73r477,fg73r496,fg73r576],[1,228398156416,456796312832,232415201148,98658987057,230101321856,261488374656,228398156416,230101321856,17396691840,114199078208,37222950146,4336621127,456796312832]⟩,⟨[fg73r666,fg73r493,fg73r667,fg73r218,fg73r61,fg73r500,fg73r447,fg73r494,fg73r579,fg73r490,fg73r501,fg73r652,fg73r634,fg73r635],[3,230101321856,92264762978,489183415296,455093147392,1726211431168,295976961171,460202643712,915295791104,104380151040,290407159104,111668850438,13009863381,1043489709151]⟩,⟨[fg73r666,fg73r493,fg73r668,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r592,fg73r490,fg73r501,fg73r652,fg73r634,fg73r635],[3,230101321856,915295791104,1726211431168,455093147392,295976961171,460202643712,489183415296,365383132574,104380151040,290407159104,111668850438,13009863381,1043489709151]⟩,⟨[fg73r666,fg73r493,fg73r554,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r579,fg73r490,fg73r501,fg73r652,fg73r637,fg73r635],[3,230101321856,-53235172835,1726211431168,455093147392,295976961171,460202643712,489183415296,915295791104,104380151040,290407159104,111668850438,13009863381,1043489709151]⟩,⟨[fg73r666,fg73r638,fg73r554,fg73r34,fg73r500,fg73r218,fg73r669,fg73r644,fg73r494,fg73r493,fg73r194,fg73r501,fg73r652,fg73r637],[3,295976961171,-53235172835,1474769089536,355822492672,489183415296,915295791104,491124911886,460202643712,230101321856,104380151040,290407159104,111668850438,13009863381]⟩,⟨[fg73r666,fg73r493,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r638,fg73r61,fg73r490,fg73r501,fg73r496,fg73r639,fg73r640],[3,230101321856,1726211431168,1791223967246,424170879218,491124911886,460202643712,295976961171,1370388938496,104380151040,290407159104,111668850438,13009863381,92264762978]⟩,⟨[fg73r666,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r638,fg73r61,fg73r490,fg73r501,fg73r652,fg73r639,fg73r558],[1,230101321856,882205572864,980576858842,64689852454,163708303962,230101321856,98658987057,916998956544,34793383680,96802386368,37222950146,4336621127,69105141302]⟩,⟨[fg73r666,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r501,fg73r638,fg73r490,fg73r61,fg73r652,fg73r641,fg73r642],[1,230101321856,882205572864,980576858842,64689852454,163708303962,230101321856,96802386368,98658987057,34793383680,916998956544,37222950146,4336621127,56095277921]⟩,⟨[fg73r666,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r490,fg73r638,fg73r61,fg73r501,fg73r652,fg73r637,fg73r643],[1,230101321856,882205572864,980576858842,64689852454,163708303962,230101321856,34793383680,98658987057,916998956544,96802386368,37222950146,4336621127,56095277921]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r61,fg73r644,fg73r494,fg73r516,fg73r490,fg73r501,fg73r638,fg73r670,fg73r671,fg73r646],[3,230101321856,-212940691340,1300099055360,1370388938496,491124911886,460202643712,426112375808,104380151040,290407159104,295976961171,111668850438,915295791104,13009863381]⟩,⟨[fg73r666,fg73r488,fg73r525,fg73r212,fg73r34,fg73r644,fg73r494,fg73r493,fg73r516,fg73r501,fg73r638,fg73r672,fg73r498,fg73r646],[3,104380151040,-178147307660,703115776,1579149240576,491124911886,494996027392,195307938176,390615876352,290407159104,295976961171,111668850438,880502407424,13009863381]⟩,⟨[fg73r666,fg73r532,fg73r516,fg73r61,fg73r644,fg73r494,fg73r493,fg73r490,fg73r501,fg73r638,fg73r672,fg73r525,fg73r218,fg73r646],[3,915295791104,1726211431168,1370388938496,491124911886,460202643712,230101321856,104380151040,290407159104,295976961171,111668850438,-212940691340,1300099055360,13009863381]⟩,⟨[fg73r666,fg73r673,fg73r490,fg73r500,fg73r644,fg73r494,fg73r649,fg73r61,fg73r638,fg73r501,fg73r652,fg73r650,fg73r493,fg73r218],[3,915295791104,104380151040,1726211431168,491124911886,460202643712,-53235172835,1370388938496,295976961171,290407159104,111668850438,13009863381,230101321856,489183415296]⟩,⟨[fg73r562,fg73r473,fg73r574,fg73r485,fg73r355,fg73r500,fg73r447,fg73r494,fg73r61,fg73r501,fg73r477,fg73r496,fg73r575],[1,-454482433540,230101321856,458499478272,688600800128,458499478272,98658987057,195307938176,951792340224,114199078208,37222950146,4336621127,230101321856]⟩,⟨[fg73r562,fg73r493,fg73r576,fg73r485,fg73r473,fg73r447,fg73r494,fg73r474,fg73r577,fg73r476,fg73r129,fg73r477,fg73r496,fg73r475],[5,195307938176,781231752704,781231752704,49942070636,493294935285,781231752704,564582794752,390615876352,570995391040,751374905728,186114750730,21683105635,946682843904]⟩,⟨[fg73r562,fg73r577,fg73r485,fg73r473,fg73r501,fg73r447,fg73r494,fg73r594,fg73r61,fg73r476,fg73r493,fg73r477,fg73r496,fg73r576],[7,1377201600256,3209496347904,3016030166372,116753826368,690612909399,678554767104,455093147392,2075848433408,682639721088,688600800128,260560651022,30356347889,3209496347904]⟩,⟨[fg73r562,fg73r577,fg73r485,fg73r473,fg73r447,fg73r494,fg73r500,fg73r61,fg73r501,fg73r477,fg73r496,fg73r493,fg73r576],[3,915295791104,1375498434816,1617650890868,295976961171,355822492672,455093147392,1474769089536,342597234624,111668850438,13009863381,230101321856,1830591582208]⟩,⟨[fg73r562,fg73r577,fg73r485,fg73r473,fg73r447,fg73r494,fg73r61,fg73r212,fg73r474,fg73r501,fg73r477,fg73r496,fg73r576],[1,228398156416,456796312832,232415201148,98658987057,195307938176,261488374656,228398156416,230101321856,114199078208,37222950146,4336621127,456796312832]⟩,⟨[fg73r674,fg73r493,fg73r667,fg73r218,fg73r61,fg73r500,fg73r447,fg73r494,fg73r579,fg73r501,fg73r652,fg73r634,fg73r635],[3,230101321856,92264762978,489183415296,559473298432,1830591582208,295976961171,355822492672,915295791104,342597234624,111668850438,13009863381,1043489709151]⟩,⟨[fg73r674,fg73r493,fg73r668,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r592,fg73r501,fg73r652,fg73r634,fg73r635],[3,230101321856,915295791104,1830591582208,559473298432,295976961171,355822492672,489183415296,365383132574,342597234624,111668850438,13009863381,1043489709151]⟩,⟨[fg73r674,fg73r493,fg73r554,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r579,fg73r501,fg73r652,fg73r637,fg73r635],[3,230101321856,-53235172835,1830591582208,559473298432,295976961171,355822492672,489183415296,915295791104,342597234624,111668850438,13009863381,1043489709151]⟩,⟨[fg73r674,fg73r638,fg73r554,fg73r34,fg73r500,fg73r218,fg73r669,fg73r644,fg73r494,fg73r493,fg73r501,fg73r652,fg73r637],[3,295976961171,-53235172835,1474769089536,355822492672,489183415296,915295791104,491124911886,355822492672,230101321856,342597234624,111668850438,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r638,fg73r61,fg73r501,fg73r496,fg73r639,fg73r640],[3,230101321856,1830591582208,1895604118286,424170879218,491124911886,355822492672,295976961171,1474769089536,342597234624,111668850438,13009863381,92264762978]⟩,⟨[fg73r674,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r638,fg73r61,fg73r501,fg73r652,fg73r639,fg73r558],[1,230101321856,916998956544,1015370242522,64689852454,163708303962,195307938176,98658987057,951792340224,114199078208,37222950146,4336621127,69105141302]⟩,⟨[fg73r674,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r501,fg73r638,fg73r61,fg73r652,fg73r641,fg73r642],[1,230101321856,916998956544,1015370242522,64689852454,163708303962,195307938176,114199078208,98658987057,951792340224,37222950146,4336621127,56095277921]⟩,⟨[fg73r674,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r494,fg73r638,fg73r61,fg73r501,fg73r652,fg73r637,fg73r643],[1,230101321856,916998956544,1015370242522,64689852454,163708303962,195307938176,98658987057,951792340224,114199078208,37222950146,4336621127,56095277921]⟩]
private theorem fg73k17:WidePrice73.allOkay73 13 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r61,fg73r644,fg73r494,fg73r516,fg73r501,fg73r638,fg73r670,fg73r671,fg73r646],[3,230101321856,-212940691340,1404479206400,1474769089536,491124911886,355822492672,426112375808,342597234624,295976961171,111668850438,915295791104,13009863381]⟩,⟨[fg73r674,fg73r525,fg73r212,fg73r34,fg73r644,fg73r494,fg73r493,fg73r516,fg73r501,fg73r638,fg73r672,fg73r498,fg73r646],[3,-212940691340,70289883136,1474769089536,491124911886,355822492672,230101321856,355822492672,342597234624,295976961171,111668850438,915295791104,13009863381]⟩,⟨[fg73r674,fg73r532,fg73r516,fg73r61,fg73r644,fg73r494,fg73r493,fg73r501,fg73r638,fg73r672,fg73r525,fg73r218,fg73r646],[3,915295791104,1830591582208,1474769089536,491124911886,355822492672,230101321856,342597234624,295976961171,111668850438,-212940691340,1404479206400,13009863381]⟩,⟨[fg73r674,fg73r673,fg73r500,fg73r644,fg73r494,fg73r649,fg73r61,fg73r638,fg73r501,fg73r652,fg73r650,fg73r493,fg73r218],[3,915295791104,1830591582208,491124911886,355822492672,-53235172835,1474769089536,295976961171,342597234624,111668850438,13009863381,230101321856,489183415296]⟩,⟨[fg73r675,fg73r61,fg73r512,fg73r516,fg73r513,fg73r493,fg73r447,fg73r139,fg73r500,fg73r490,fg73r552,fg73r676,fg73r677,fg73r678],[1,29420,12676,6528,11636,6148,2537,6148,35568,6528,958,557,84,17297]⟩,⟨[fg73r675,fg73r493,fg73r554,fg73r500,fg73r61,fg73r447,fg73r139,fg73r516,fg73r512,fg73r490,fg73r552,fg73r557,fg73r677,fg73r678],[3,30080,2104,60160,30080,7611,30080,19584,49664,19584,2874,1671,252,75163]⟩,⟨[fg73r675,fg73r493,fg73r512,fg73r516,fg73r61,fg73r447,fg73r139,fg73r678,fg73r500,fg73r490,fg73r552,fg73r679,fg73r677,fg73r640],[3,30080,49664,19584,30080,7611,30080,75163,60160,19584,2874,1671,252,2909]⟩,⟨[fg73r675,fg73r522,fg73r516,fg73r218,fg73r636,fg73r518,fg73r680,fg73r490,fg73r61,fg73r552,fg73r553,fg73r677,fg73r642],[1,30080,66688,59150,1010,5518,2537,6528,96768,958,557,84,4312]⟩,⟨[fg73r675,fg73r522,fg73r516,fg73r218,fg73r636,fg73r518,fg73r490,fg73r680,fg73r61,fg73r552,fg73r557,fg73r677,fg73r643],[1,30080,66688,59150,1010,5518,6528,2537,96768,958,557,84,4312]⟩,⟨[fg73r675,fg73r530,fg73r525,fg73r139,fg73r605,fg73r516,fg73r681,fg73r61,fg73r493,fg73r682,fg73r683,fg73r680,fg73r684],[3,9792,8416,30080,39872,19584,16554,9792,30080,2874,252,7611,1671]⟩,⟨[fg73r675,fg73r212,fg73r685,fg73r681,fg73r194,fg73r686,fg73r680,fg73r34,fg73r552,fg73r687,fg73r61,fg73r649,fg73r688],[1,13056,6528,5518,6528,30080,2537,73216,958,557,30080,3208,84]⟩,⟨[fg73r675,fg73r689,fg73r493,fg73r500,fg73r681,fg73r139,fg73r680,fg73r683,fg73r61,fg73r516,fg73r561,fg73r690,fg73r490,fg73r654],[3,49664,30080,10496,16554,30080,7611,252,79744,69248,2874,1671,19584,2104]⟩,⟨[fg73r675,fg73r680,fg73r691,fg73r546,fg73r692,fg73r681,fg73r123,fg73r552,fg73r555,fg73r34,fg73r677,fg73r643],[1,2537,18560,6016,31104,29582,6528,958,557,73216,84,4312]⟩,⟨[fg73r675,fg73r693,fg73r212,fg73r694,fg73r680,fg73r681,fg73r34,fg73r695,fg73r194,fg73r552,fg73r555,fg73r61,fg73r677],[1,30080,13056,3208,2537,5518,73216,6528,6528,958,557,30080,84]⟩,⟨[fg73r675,fg73r696,fg73r680,fg73r546,fg73r61,fg73r681,fg73r516,fg73r34,fg73r123,fg73r552,fg73r555,fg73r677,fg73r643],[1,12544,2537,6016,31104,29582,31104,42112,6528,958,557,84,4312]⟩,⟨[fg73r675,fg73r655,fg73r218,fg73r61,fg73r516,fg73r681,fg73r680,fg73r545,fg73r490,fg73r552,fg73r557,fg73r546,fg73r677],[3,12936,31488,74624,74624,63658,7611,31360,19584,2874,1671,11776,252]⟩,⟨[fg73r675,fg73r657,fg73r61,fg73r218,fg73r621,fg73r516,fg73r697,fg73r545,fg73r490,fg73r552,fg73r690,fg73r546,fg73r677],[3,12936,74624,31488,-7611,74624,63658,31360,19584,2874,1671,11776,252]⟩,⟨[fg73r675,fg73r664,fg73r698,fg73r61,fg73r218,fg73r516,fg73r680,fg73r545,fg73r490,fg73r552,fg73r690,fg73r546,fg73r677],[3,12936,63658,74624,31488,74624,7611,31360,19584,2874,1671,11776,252]⟩,⟨[fg73r699,fg73r61,fg73r512,fg73r218,fg73r513,fg73r493,fg73r447,fg73r139,fg73r500,fg73r490,fg73r552,fg73r676,fg73r677,fg73r678],[1,178952649,73890019,57955913,71918954,35114741,13854308,35114741,252842668,38775278,5566088,3320919,579250,100035003]⟩,⟨[fg73r699,fg73r493,fg73r554,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r512,fg73r490,fg73r552,fg73r557,fg73r677,fg73r678],[6,354526354,23817065,941704376,354526354,83125848,354526354,347735478,587178022,232651668,33396528,19925514,3475500,887885834]⟩,⟨[fg73r699,fg73r493,fg73r512,fg73r218,fg73r61,fg73r447,fg73r139,fg73r678,fg73r500,fg73r490,fg73r552,fg73r679,fg73r677,fg73r640],[6,354526354,587178022,347735478,354526354,83125848,354526354,887885834,941704376,232651668,33396528,19925514,3475500,35959477]⟩,⟨[fg73r699,fg73r680,fg73r218,fg73r34,fg73r681,fg73r139,fg73r700,fg73r701,fg73r552,fg73r679,fg73r123,fg73r677,fg73r640],[8,110834464,109120950,2038509864,271125816,354526354,354526354,664728578,44528704,26567352,310202224,4634000,107033695]⟩,⟨[fg73r699,fg73r218,fg73r680,fg73r516,fg73r493,fg73r681,fg73r139,fg73r702,fg73r61,fg73r490,fg73r552,fg73r679,fg73r677,fg73r640],[6,702261832,83125848,941704376,354526354,203344362,354526354,587178022,941704376,232651668,33396528,19925514,3475500,35959477]⟩,⟨[fg73r699,fg73r522,fg73r516,fg73r218,fg73r636,fg73r518,fg73r680,fg73r490,fg73r61,fg73r552,fg73r553,fg73r677,fg73r642],[1,177263177,393301632,446372994,4884551,33890727,13854308,38775278,570564809,5566088,3320919,579250,25574352]⟩,⟨[fg73r699,fg73r522,fg73r516,fg73r218,fg73r636,fg73r518,fg73r490,fg73r680,fg73r61,fg73r552,fg73r557,fg73r677,fg73r643],[1,177263177,393301632,446372994,4884551,33890727,38775278,13854308,570564809,5566088,3320919,579250,25574352]⟩,⟨[fg73r699,fg73r513,fg73r525,fg73r551,fg73r34,fg73r681,fg73r488,fg73r682,fg73r683,fg73r498,fg73r680,fg73r684],[1,23404089,36604499,19180635,432076910,33890727,38775278,5566088,579250,57955913,13854308,3320919]⟩,⟨[fg73r699,fg73r532,fg73r516,fg73r61,fg73r681,fg73r139,fg73r493,fg73r490,fg73r682,fg73r683,fg73r525,fg73r680,fg73r218,fg73r684],[3,293589011,470852188,470852188,101672181,177263177,177263177,116325834,16698264,1737750,47634130,41562924,351130916,9962757]⟩,⟨[fg73r699,fg73r685,fg73r194,fg73r648,fg73r649,fg73r681,fg73r139,fg73r34,fg73r680,fg73r552,fg73r687,fg73r493,fg73r688],[6,347735478,232651668,239442544,23817065,203344362,354526354,1174356044,83125848,33396528,19925514,354526354,3475500]⟩,⟨[fg73r699,fg73r680,fg73r123,fg73r673,fg73r681,fg73r139,fg73r34,fg73r649,fg73r552,fg73r687,fg73r493,fg73r218,fg73r688],[6,83125848,232651668,587178022,203344362,354526354,1174356044,23817065,33396528,19925514,354526354,347735478,3475500]⟩,⟨[fg73r699,fg73r689,fg73r493,fg73r500,fg73r681,fg73r139,fg73r680,fg73r683,fg73r61,fg73r516,fg73r561,fg73r690,fg73r490,fg73r654],[6,587178022,354526354,702261832,203344362,354526354,83125848,3475500,941704376,239442544,33396528,19925514,232651668,23817065]⟩,⟨[fg73r699,fg73r655,fg73r218,fg73r500,fg73r61,fg73r681,fg73r546,fg73r680,fg73r545,fg73r552,fg73r557,fg73r490,fg73r677],[2,51148704,23586560,291750508,291750508,252431986,46162633,27708616,123713189,11132176,6641838,77550556,1158500]⟩,⟨[fg73r699,fg73r657,fg73r61,fg73r500,fg73r621,fg73r218,fg73r546,fg73r697,fg73r545,fg73r552,fg73r690,fg73r490,fg73r677],[2,51148704,291750508,291750508,-27708616,23586560,46162633,252431986,123713189,11132176,6641838,77550556,1158500]⟩]
private theorem fg73k18:WidePrice73.allOkay73 13 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r699,fg73r664,fg73r698,fg73r61,fg73r500,fg73r218,fg73r546,fg73r680,fg73r545,fg73r552,fg73r690,fg73r490,fg73r677],[2,51148704,252431986,291750508,291750508,23586560,46162633,27708616,123713189,11132176,6641838,77550556,1158500]⟩,⟨[fg73r703,fg73r473,fg73r474,fg73r475,fg73r447,fg73r476,fg73r129,fg73r477,fg73r496,fg73r616],[1,-270176,463296,102656,31497,51328,102656,14206,8845,1876]⟩,⟨[fg73r703,fg73r473,fg73r474,fg73r475,fg73r447,fg73r476,fg73r129,fg73r477,fg73r496,fg73r704],[1,-270176,463296,102656,31497,51328,102656,14206,8845,1876]⟩,⟨[fg73r703,fg73r476,fg73r475,fg73r447,fg73r474,fg73r129,fg73r552,fg73r553,fg73r677,fg73r554],[1,51328,102656,31497,463296,102656,14206,8845,1876,-67544]⟩,⟨[fg73r703,fg73r476,fg73r475,fg73r447,fg73r474,fg73r129,fg73r552,fg73r553,fg73r704,fg73r554],[1,51328,102656,31497,463296,102656,14206,8845,1876,-67544]⟩,⟨[fg73r703,fg73r476,fg73r475,fg73r447,fg73r474,fg73r129,fg73r552,fg73r555,fg73r677,fg73r556],[1,51328,102656,31497,463296,102656,14206,8845,1876,-67544]⟩,⟨[fg73r703,fg73r476,fg73r475,fg73r447,fg73r474,fg73r129,fg73r552,fg73r557,fg73r677,fg73r558],[1,51328,102656,31497,463296,102656,14206,8845,1876,67544]⟩,⟨[fg73r703,fg73r218,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r501,fg73r561,fg73r510,fg73r677,fg73r559],[1,360640,205312,102656,31497,102656,463296,51328,14206,8845,1876,47409]⟩,⟨[fg73r703,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r501,fg73r218,fg73r552,fg73r510,fg73r704,fg73r559],[1,205312,102656,31497,102656,463296,51328,360640,14206,8845,1876,47409]⟩,⟨[fg73r703,fg73r218,fg73r485,fg73r486,fg73r447,fg73r61,fg73r487,fg73r501,fg73r552,fg73r510,fg73r705,fg73r572],[1,360640,205312,102656,31497,102656,463296,51328,14206,8845,1876,47409]⟩]
private theorem fg73k19:WidePrice73.allOkay73 13 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r492,fg73r574,fg73r473,fg73r706,fg73r34,fg73r447,fg73r494,fg73r707,fg73r485,fg73r501,fg73r477,fg73r496,fg73r474,fg73r505],[1,559127945192194560,-1716915774875336880,559127945192194560,1312868615009342976,47620012528588093,1871996560201537536,559127945192194560,1312868615009342976,376870334908574208,73755347806292022,53465871993417936,1312868615009342976,1871996560201537536]⟩,⟨[fg73r492,fg73r473,fg73r474,fg73r708,fg73r447,fg73r494,fg73r485,fg73r121,fg73r501,fg73r477,fg73r496,fg73r709,fg73r710],[1,-1157787829683142320,1871996560201537536,1871996560201537536,47620012528588093,1871996560201537536,2625737230018685952,1118255890384389120,376870334908574208,73755347806292022,53465871993417936,376870334908574208,376870334908574208]⟩,⟨[fg73r578,fg73r513,fg73r711,fg73r218,fg73r493,fg73r712,fg73r447,fg73r494,fg73r500,fg73r121,fg73r501,fg73r580,fg73r581,fg73r582],[1,1423887580340784,826358936414528400,1401850957496366080,898977203011908384,826358936414528400,47620012528588093,973019357189629152,1799378293604157552,143812645614419184,376870334908574208,73755347806292022,53465871993417936,877136553865939024]⟩,⟨[fg73r578,fg73r121,fg73r480,fg73r658,fg73r712,fg73r711,fg73r218,fg73r494,fg73r493,fg73r500,fg73r501,fg73r580,fg73r583,fg73r713],[5,729030441134481408,801632108006183844,-238100062642940465,4133218569652982784,4133218569652982784,7009254787481830400,4862249010787464192,4497733790220223488,8995467580440446976,1884351674542871040,368776739031460110,267329359967089680,-4626630607133317153]⟩,⟨[fg73r578,fg73r714,fg73r500,fg73r493,fg73r712,fg73r711,fg73r480,fg73r494,fg73r218,fg73r121,fg73r501,fg73r580,fg73r583,fg73r715],[15,238100062642940465,26986402741321340928,13493201370660670464,12399655708958948352,12399655708958948352,2404896324018551532,14586747032362392576,21027764362445491200,2187091323403444224,5653055023628613120,1106330217094380330,801988079901269040,-13641791758757010994]⟩,⟨[fg73r578,fg73r480,fg73r500,fg73r493,fg73r712,fg73r631,fg73r711,fg73r494,fg73r218,fg73r121,fg73r501,fg73r580,fg73r583,fg73r527],[5,801632108006183844,8995467580440446976,4497733790220223488,4133218569652982784,238100062642940465,4133218569652982784,4862249010787464192,7009254787481830400,729030441134481408,1884351674542871040,368776739031460110,267329359967089680,4388530544490376688]⟩,⟨[fg73r578,fg73r584,fg73r480,fg73r500,fg73r716,fg73r61,fg73r493,fg73r494,fg73r218,fg73r711,fg73r501,fg73r580,fg73r583,fg73r717],[12,571440150343057116,998590937788177795,27242058105747624808,-4367767838607178098,9354240398397205788,8943908853675209510,13520049868743240922,7568950275689758654,4367767838607178098,4522444018902890496,885064173675504264,641590463921015232,9253261214266634306]⟩,⟨[fg73r578,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r447,fg73r494,fg73r218,fg73r501,fg73r719,fg73r720,fg73r721,fg73r582],[1,623998853400512512,90209877117882704,2755479046435321856,129741816416635904,688869761608830464,47620012528588093,1247997706801025024,1401850957496366080,376870334908574208,615114413802538442,53465871993417936,73755347806292022,1979897727472204080]⟩,⟨[fg73r578,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r447,fg73r494,fg73r218,fg73r501,fg73r722,fg73r723,fg73r582,fg73r599],[1,623998853400512512,90209877117882704,2755479046435321856,129741816416635904,688869761608830464,47620012528588093,1247997706801025024,1401850957496366080,376870334908574208,53465871993417936,688869761608830464,1979897727472204080,73755347806292022]⟩,⟨[fg73r578,fg73r493,fg73r525,fg73r500,fg73r61,fg73r724,fg73r447,fg73r494,fg73r218,fg73r501,fg73r582,fg73r718,fg73r721,fg73r591],[1,623998853400512512,90209877117882704,2755479046435321856,129741816416635904,615114413802538442,47620012528588093,1247997706801025024,1401850957496366080,376870334908574208,1979897727472204080,688869761608830464,73755347806292022,53465871993417936]⟩,⟨[fg73r578,fg73r493,fg73r525,fg73r218,fg73r34,fg73r718,fg73r586,fg73r494,fg73r500,fg73r501,fg73r584,fg73r590,fg73r725,fg73r591],[1,623998853400512512,90209877117882704,1401850957496366080,129741816416635904,688869761608830464,727961306434529683,1247997706801025024,2625737230018685952,376870334908574208,47620012528588093,73755347806292022,688869761608830464,53465871993417936]⟩,⟨[fg73r578,fg73r493,fg73r525,fg73r500,fg73r718,fg73r586,fg73r494,fg73r61,fg73r218,fg73r501,fg73r584,fg73r590,fg73r725,fg73r591],[1,623998853400512512,90209877117882704,2755479046435321856,688869761608830464,727961306434529683,1247997706801025024,129741816416635904,1401850957496366080,376870334908574208,47620012528588093,73755347806292022,688869761608830464,53465871993417936]⟩,⟨[fg73r578,fg73r493,fg73r525,fg73r500,fg73r718,fg73r218,fg73r494,fg73r584,fg73r498,fg73r501,fg73r726,fg73r605,fg73r721,fg73r601],[1,623998853400512512,90209877117882704,1716303634374116684,234152963786545830,1012005067882399398,1247997706801025024,47620012528588093,389845889613966682,376870334908574208,53465871993417936,519587706030602586,73755347806292022,208650548711653637]⟩,⟨[fg73r578,fg73r727,fg73r493,fg73r121,fg73r728,fg73r218,fg73r447,fg73r501,fg73r500,fg73r582,fg73r729,fg73r496,fg73r730,fg73r482],[1,243010147044827136,121505073522413568,729030441134481408,875245743339561984,526605214156804096,47620012528588093,376870334908574208,1993501633723951104,974910167716006192,-875245743339561984,73755347806292022,53465871993417936,208928451010202196]⟩,⟨[fg73r578,fg73r731,fg73r729,fg73r218,fg73r500,fg73r121,fg73r447,fg73r582,fg73r728,fg73r501,fg73r580,fg73r732,fg73r611],[1,182257610283620352,-935998280100768768,648110287679217664,1871996560201537536,364515220567240704,47620012528588093,1096415241238419760,935998280100768768,376870334908574208,73755347806292022,53465871993417936,178552182629598804]⟩,⟨[fg73r578,fg73r493,fg73r729,fg73r728,fg73r218,fg73r500,fg73r447,fg73r494,fg73r611,fg73r733,fg73r582,fg73r501,fg73r580,fg73r732],[1,121505073522413568,-753740669817148416,753740669817148416,526605214156804096,1750491486679123968,47620012528588093,243010147044827136,148175914248995412,121505073522413568,731900020671179056,376870334908574208,73755347806292022,53465871993417936]⟩,⟨[fg73r578,fg73r218,fg73r729,fg73r493,fg73r734,fg73r500,fg73r447,fg73r582,fg73r490,fg73r497,fg73r121,fg73r580,fg73r732,fg73r494,fg73r611],[5,7009254787481830400,-4133218569652982784,4497733790220223488,4133218569652982784,8995467580440446976,238100062642940465,4388530544490376688,3768703349085742080,1884351674542871040,4497733790220223488,368776739031460110,267329359967089680,4862249010787464192,801632108006183844]⟩,⟨[fg73r578,fg73r494,fg73r729,fg73r493,fg73r500,fg73r728,fg73r447,fg73r218,fg73r582,fg73r121,fg73r501,fg73r496,fg73r735,fg73r612],[5,729030441134481408,-4133218569652982784,364515220567240704,8995467580440446976,4133218569652982784,238100062642940465,2876036217828847616,4388530544490376688,729030441134481408,1884351674542871040,368776739031460110,267329359967089680,801632108006183844]⟩,⟨[fg73r578,fg73r493,fg73r728,fg73r500,fg73r729,fg73r447,fg73r494,fg73r582,fg73r218,fg73r121,fg73r501,fg73r580,fg73r736,fg73r537],[5,364515220567240704,4133218569652982784,8995467580440446976,-4133218569652982784,238100062642940465,729030441134481408,4388530544490376688,2876036217828847616,729030441134481408,1884351674542871040,368776739031460110,267329359967089680,801632108006183844]⟩,⟨[fg73r578,fg73r500,fg73r584,fg73r497,fg73r729,fg73r586,fg73r494,fg73r218,fg73r737,fg73r490,fg73r495,fg73r496,fg73r589,fg73r738,fg73r541],[1,2248866895110111744,47620012528588093,1878174117372204288,1871996560201537536,1473465233357455763,1871996560201537536,652228659126328832,376870334908574208,2625737230018685952,1501303782463630080,73755347806292022,53465871993417936,749622298370037248,-289446957420785580]⟩,⟨[fg73r578,fg73r584,fg73r218,fg73r499,fg73r729,fg73r500,fg73r586,fg73r494,fg73r34,fg73r545,fg73r738,fg73r496,fg73r589,fg73r541],[1,47620012528588093,1029098994034903040,376870334908574208,1118255890384389120,1871996560201537536,1473465233357455763,1871996560201537536,364515220567240704,753740669817148416,372751963461463040,73755347806292022,53465871993417936,-289446957420785580]⟩,⟨[fg73r578,fg73r218,fg73r34,fg73r540,fg73r729,fg73r586,fg73r494,fg73r739,fg73r584,fg73r501,fg73r496,fg73r589,fg73r541],[1,648110287679217664,5251474460037371904,1689738949917917184,935998280100768768,2599957866636067219,1871996560201537536,935998280100768768,47620012528588093,376870334908574208,73755347806292022,53465871993417936,-289446957420785580]⟩,⟨[fg73r578,fg73r218,fg73r545,fg73r89,fg73r729,fg73r586,fg73r494,fg73r500,fg73r584,fg73r501,fg73r496,fg73r589,fg73r716,fg73r541],[1,1401850957496366080,1499244596740074496,-2244748523663000576,372751963461463040,1473465233357455763,1871996560201537536,1499244596740074496,47620012528588093,376870334908574208,73755347806292022,53465871993417936,372751963461463040,-289446957420785580]⟩,⟨[fg73r578,fg73r584,fg73r712,fg73r738,fg73r586,fg73r12,fg73r218,fg73r740,fg73r34,fg73r501,fg73r496,fg73r589,fg73r729,fg73r541],[1,47620012528588093,376870334908574208,749622298370037248,1473465233357455763,1871996560201537536,1217534161489190144,188435167454287104,5439909627491659008,376870334908574208,73755347806292022,53465871993417936,1871996560201537536,-289446957420785580]⟩,⟨[fg73r578,fg73r741,fg73r584,fg73r742,fg73r516,fg73r447,fg73r494,fg73r729,fg73r539,fg73r501,fg73r496,fg73r589,fg73r738,fg73r541],[3,4149093261037465600,9062335986275440,2261222009451445248,11605330119074650112,133797701599488839,5615989680604612608,1045921587548273664,6831290102507784192,1130611004725722624,221266043418876066,160397615980253808,1102381198999906304,839481653364589308]⟩,⟨[fg73r578,fg73r729,fg73r516,fg73r738,fg73r541,fg73r447,fg73r494,fg73r742,fg73r741,fg73r501,fg73r496,fg73r589,fg73r539,fg73r584],[3,1045921587548273664,11605330119074650112,1102381198999906304,839481653364589308,133797701599488839,5615989680604612608,2261222009451445248,4149093261037465600,1130611004725722624,221266043418876066,160397615980253808,6831290102507784192,9062335986275440]⟩,⟨[fg73r578,fg73r738,fg73r500,fg73r729,fg73r586,fg73r494,fg73r218,fg73r584,fg73r545,fg73r501,fg73r580,fg73r743,fg73r656,fg73r524],[1,190494353177842688,1871996560201537536,571483059533528064,1473465233357455763,1871996560201537536,1029098994034903040,47620012528588093,844869474958958592,376870334908574208,73755347806292022,53465871993417936,91128805141810176,289446957420785580]⟩,⟨[fg73r578,fg73r544,fg73r738,fg73r501,fg73r500,fg73r586,fg73r494,fg73r218,fg73r584,fg73r545,fg73r656,fg73r729,fg73r580,fg73r583],[1,289446957420785580,190494353177842688,376870334908574208,1871996560201537536,1473465233357455763,1871996560201537536,1029098994034903040,47620012528588093,844869474958958592,91128805141810176,571483059533528064,73755347806292022,53465871993417936]⟩,⟨[fg73r578,fg73r121,fg73r729,fg73r500,fg73r658,fg73r494,fg73r622,fg73r728,fg73r218,fg73r493,fg73r501,fg73r580,fg73r735,fg73r713],[5,729030441134481408,-4133218569652982784,8995467580440446976,-238100062642940465,729030441134481408,801632108006183844,4133218569652982784,2876036217828847616,364515220567240704,1884351674542871040,368776739031460110,267329359967089680,-4626630607133317153]⟩,⟨[fg73r578,fg73r493,fg73r728,fg73r658,fg73r729,fg73r500,fg73r494,fg73r713,fg73r218,fg73r121,fg73r501,fg73r496,fg73r735,fg73r624],[5,364515220567240704,4133218569652982784,-238100062642940465,-4133218569652982784,8995467580440446976,729030441134481408,-4626630607133317153,2876036217828847616,729030441134481408,1884351674542871040,368776739031460110,267329359967089680,801632108006183844]⟩,⟨[fg73r578,fg73r658,fg73r500,fg73r545,fg73r738,fg73r737,fg73r494,fg73r218,fg73r713,fg73r729,fg73r497,fg73r580,fg73r735,fg73r490,fg73r625],[3,-142860037585764279,5745731497021248512,2001738376618173440,1247997706801025024,129741816416635904,5615989680604612608,2957555165688073216,4420395700072367289,3614251303986439168,1130611004725722624,221266043418876066,160397615980253808,1871996560201537536,868340872262356740]⟩,⟨[fg73r578,fg73r744,fg73r658,fg73r121,fg73r729,fg73r218,fg73r494,fg73r713,fg73r516,fg73r501,fg73r580,fg73r735,fg73r545,fg73r625],[1,372751963461463040,-47620012528588093,1499244596740074496,372751963461463040,2528343590774977536,1871996560201537536,1473465233357455763,1871996560201537536,376870334908574208,73755347806292022,53465871993417936,1126492633278611456,289446957420785580]⟩]
private theorem fg73k20:WidePrice73.allOkay73 14 fg73c20=true:=by decide +kernel
@[reducible] private noncomputable def fg73c21:List FQ.C:=[⟨[fg73r578,fg73r658,fg73r713,fg73r712,fg73r738,fg73r494,fg73r218,fg73r740,fg73r34,fg73r501,fg73r580,fg73r735,fg73r729,fg73r625],[1,-47620012528588093,1473465233357455763,376870334908574208,749622298370037248,1871996560201537536,4025529001791496448,1124433447555055872,6375907907592427776,376870334908574208,73755347806292022,53465871993417936,1871996560201537536,289446957420785580]⟩,⟨[fg73r578,fg73r218,fg73r741,fg73r729,fg73r738,fg73r742,fg73r494,fg73r658,fg73r713,fg73r501,fg73r580,fg73r735,fg73r516,fg73r625],[1,2277096700835928064,623998853400512512,2625737230018685952,1126492633278611456,753740669817148416,1871996560201537536,-47620012528588093,1473465233357455763,376870334908574208,73755347806292022,53465871993417936,4627475606636859392,289446957420785580]⟩,⟨[fg73r578,fg73r658,fg73r713,fg73r742,fg73r729,fg73r741,fg73r494,fg73r218,fg73r738,fg73r501,fg73r580,fg73r735,fg73r516,fg73r625],[1,-47620012528588093,1473465233357455763,753740669817148416,2625737230018685952,623998853400512512,1871996560201537536,2277096700835928064,1126492633278611456,376870334908574208,73755347806292022,53465871993417936,4627475606636859392,289446957420785580]⟩,⟨[fg73r578,fg73r121,fg73r714,fg73r500,fg73r627,fg73r494,fg73r729,fg73r728,fg73r218,fg73r493,fg73r501,fg73r580,fg73r735,fg73r715],[15,2187091323403444224,238100062642940465,26986402741321340928,2404896324018551532,2187091323403444224,-12399655708958948352,12399655708958948352,8628108653486542848,1093545661701722112,5653055023628613120,1106330217094380330,801988079901269040,-13641791758757010994]⟩,⟨[fg73r578,fg73r714,fg73r728,fg73r500,fg73r729,fg73r121,fg73r494,fg73r218,fg73r715,fg73r493,fg73r501,fg73r496,fg73r735,fg73r629],[15,238100062642940465,12399655708958948352,26986402741321340928,-12399655708958948352,2187091323403444224,2187091323403444224,8628108653486542848,-13641791758757010994,1093545661701722112,5653055023628613120,1106330217094380330,801988079901269040,2404896324018551532]⟩,⟨[fg73r578,fg73r547,fg73r715,fg73r738,fg73r218,fg73r729,fg73r494,fg73r656,fg73r584,fg73r545,fg73r500,fg73r501,fg73r580,fg73r735],[1,289446957420785580,1473465233357455763,190494353177842688,1029098994034903040,571483059533528064,1871996560201537536,91128805141810176,47620012528588093,844869474958958592,1871996560201537536,376870334908574208,73755347806292022,53465871993417936]⟩,⟨[fg73r578,fg73r729,fg73r500,fg73r545,fg73r631,fg73r738,fg73r728,fg73r218,fg73r493,fg73r494,fg73r501,fg73r580,fg73r735,fg73r527],[7,-1005754016225753808,12739460700843522048,1952957725963522200,333340087700116651,893996055699334536,3687742183323757416,5231218463451470608,364515220567240704,5363976334196007216,2638092344360019456,516287434644044154,374261103953925552,158423022507021328]⟩,⟨[fg73r511,fg73r525,fg73r500,fg73r493,fg73r745,fg73r447,fg73r139,fg73r218,fg73r594,fg73r129,fg73r719,fg73r597,fg73r746,fg73r515],[1,723314760180117708,931530305028158464,1008820724577330176,232882576257039616,54420533233798232,1008820724577330176,1595975172407706624,931530305028158464,1940351029605488640,149142574705210451,59960417672951624,83740001551829165,988456844792435652]⟩,⟨[fg73r511,fg73r525,fg73r500,fg73r493,fg73r745,fg73r447,fg73r139,fg73r218,fg73r594,fg73r129,fg73r599,fg73r723,fg73r515,fg73r601],[1,723314760180117708,931530305028158464,1008820724577330176,232882576257039616,54420533233798232,1008820724577330176,1595975172407706624,931530305028158464,1940351029605488640,59960417672951624,232882576257039616,988456844792435652,83740001551829165]⟩,⟨[fg73r511,fg73r525,fg73r500,fg73r493,fg73r602,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r515,fg73r747,fg73r598,fg73r528],[1,723314760180117708,931530305028158464,1008820724577330176,149142574705210451,54420533233798232,1008820724577330176,1595975172407706624,931530305028158464,1940351029605488640,988456844792435652,232882576257039616,83740001551829165,59960417672951624]⟩,⟨[fg73r511,fg73r525,fg73r500,fg73r493,fg73r605,fg73r745,fg73r526,fg73r139,fg73r218,fg73r594,fg73r129,fg73r519,fg73r746,fg73r528],[3,976803682898669516,1004880018621949980,2429891874911148724,2982851494104209020,251220004655487495,450789658846349172,2429891874911148724,4787925517223119872,1004880018621949980,451920399428889684,163261599701394696,251220004655487495,179881253018854872]⟩,⟨[fg73r511,fg73r525,fg73r500,fg73r493,fg73r745,fg73r594,fg73r139,fg73r218,fg73r519,fg73r129,fg73r748,fg73r477,fg73r746,fg73r606],[1,723314760180117708,931530305028158464,1008820724577330176,232882576257039616,931530305028158464,1008820724577330176,1595975172407706624,54420533233798232,1940351029605488640,59960417672951624,30738678313644421,53001323238184744,1042877378026233884]⟩,⟨[fg73r511,fg73r519,fg73r749,fg73r750,fg73r526,fg73r617,fg73r546,fg73r490,fg73r751,fg73r477,fg73r507,fg73r752,fg73r541],[1,54420533233798232,2522051811443325440,1932089378600922624,2238516809846359012,886808383499568640,32568498020581888,5898343508365637632,2522051811443325440,83740001551829165,59960417672951624,644029792866974208,-323581672243635661]⟩,⟨[fg73r511,fg73r753,fg73r34,fg73r754,fg73r218,fg73r608,fg73r526,fg73r755,fg73r519,fg73r756,fg73r757,fg73r477,fg73r507,fg73r541],[3,3803411639661805568,14552632722041164800,3142397803055748096,404835730942526464,1240691983224845312,4941933662539939756,1901705819830902784,163261599701394696,1281359828218480128,1281359828218480128,251220004655487495,179881253018854872,-970745016730906983]⟩,⟨[fg73r511,fg73r61,fg73r616,fg73r541,fg73r447,fg73r34,fg73r218,fg73r608,fg73r756,fg73r757,fg73r477,fg73r507,fg73r615,fg73r519],[1,2094931868703832064,427119942739493376,306931280617195699,34056653448903708,5898343508365637632,1595975172407706624,-427119942739493376,427119942739493376,427119942739493376,83740001551829165,59960417672951624,2522051811443325440,20363879784894524]⟩,⟨[fg73r511,fg73r741,fg73r519,fg73r758,fg73r618,fg73r526,fg73r608,fg73r539,fg73r756,fg73r757,fg73r477,fg73r507,fg73r34,fg73r541],[7,130273992082327552,380943732636587624,5979679198352907264,4801325032254056448,3384574292012879676,8424295898409262080,12219906380870469632,2989839599176453632,2989839599176453632,586180010862804155,419722923710661368,41158130566477135872,789904889512167781]⟩,⟨[fg73r511,fg73r608,fg73r741,fg73r618,fg73r541,fg73r526,fg73r758,fg73r34,fg73r756,fg73r757,fg73r477,fg73r507,fg73r539,fg73r519],[7,8424295898409262080,130273992082327552,4801325032254056448,789904889512167781,3384574292012879676,5979679198352907264,41158130566477135872,2989839599176453632,2989839599176453632,586180010862804155,419722923710661368,12219906380870469632,380943732636587624]⟩,⟨[fg73r511,fg73r519,fg73r749,fg73r750,fg73r526,fg73r617,fg73r546,fg73r490,fg73r751,fg73r506,fg73r508,fg73r752,fg73r524],[1,54420533233798232,2522051811443325440,1932089378600922624,2238516809846359012,886808383499568640,32568498020581888,5898343508365637632,2522051811443325440,83740001551829165,59960417672951624,644029792866974208,323581672243635661]⟩,⟨[fg73r511,fg73r755,fg73r34,fg73r519,fg73r218,fg73r754,fg73r526,fg73r753,fg73r608,fg73r756,fg73r757,fg73r506,fg73r508,fg73r524],[3,1901705819830902784,14552632722041164800,163261599701394696,404835730942526464,3142397803055748096,4941933662539939756,3803411639661805568,1240691983224845312,1281359828218480128,1281359828218480128,251220004655487495,179881253018854872,970745016730906983]⟩,⟨[fg73r511,fg73r61,fg73r616,fg73r543,fg73r447,fg73r34,fg73r218,fg73r608,fg73r756,fg73r757,fg73r506,fg73r508,fg73r620,fg73r519],[1,2094931868703832064,427119942739493376,306931280617195699,34056653448903708,5898343508365637632,1595975172407706624,-427119942739493376,427119942739493376,427119942739493376,83740001551829165,59960417672951624,2522051811443325440,20363879784894524]⟩,⟨[fg73r511,fg73r741,fg73r519,fg73r758,fg73r618,fg73r526,fg73r608,fg73r542,fg73r756,fg73r757,fg73r506,fg73r508,fg73r34,fg73r543],[7,130273992082327552,380943732636587624,5979679198352907264,4801325032254056448,3384574292012879676,8424295898409262080,12219906380870469632,2989839599176453632,2989839599176453632,586180010862804155,419722923710661368,41158130566477135872,789904889512167781]⟩,⟨[fg73r511,fg73r608,fg73r758,fg73r741,fg73r618,fg73r526,fg73r543,fg73r34,fg73r756,fg73r757,fg73r506,fg73r508,fg73r542,fg73r519],[7,8424295898409262080,5979679198352907264,130273992082327552,4801325032254056448,3384574292012879676,789904889512167781,41158130566477135872,2989839599176453632,2989839599176453632,586180010862804155,419722923710661368,12219906380870469632,380943732636587624]⟩,⟨[fg73r511,fg73r500,fg73r34,fg73r621,fg73r618,fg73r608,fg73r616,fg73r623,fg73r218,fg73r756,fg73r757,fg73r506,fg73r549,fg73r625],[3,1281359828218480128,16413670696878432768,-163261599701394696,2522051811443325440,6284795606111496192,1281359828218480128,4941933662539939756,2265873705779794432,1281359828218480128,1281359828218480128,251220004655487495,179881253018854872,970745016730906983]⟩,⟨[fg73r511,fg73r621,fg73r623,fg73r616,fg73r618,fg73r218,fg73r740,fg73r34,fg73r756,fg73r757,fg73r506,fg73r549,fg73r608,fg73r625],[3,-163261599701394696,4941933662539939756,1281359828218480128,2522051811443325440,4187913448107514624,640679914109240064,18335710439206152960,1281359828218480128,1281359828218480128,251220004655487495,179881253018854872,6284795606111496192,970745016730906983]⟩,⟨[fg73r511,fg73r61,fg73r741,fg73r608,fg73r618,fg73r758,fg73r621,fg73r623,fg73r756,fg73r757,fg73r506,fg73r549,fg73r516,fg73r625],[3,481972652557042176,4029206186555316736,8847515262548456448,3803411639661805568,2562719656436960256,-163261599701394696,4941933662539939756,1281359828218480128,1281359828218480128,251220004655487495,179881253018854872,13665824338541596160,970745016730906983]⟩,⟨[fg73r511,fg73r621,fg73r623,fg73r758,fg73r608,fg73r741,fg73r61,fg73r618,fg73r756,fg73r757,fg73r506,fg73r549,fg73r516,fg73r625],[3,-163261599701394696,4941933662539939756,2562719656436960256,8847515262548456448,4029206186555316736,481972652557042176,3803411639661805568,1281359828218480128,1281359828218480128,251220004655487495,179881253018854872,13665824338541596160,970745016730906983]⟩,⟨[fg73r550,fg73r574,fg73r473,fg73r706,fg73r34,fg73r447,fg73r494,fg73r707,fg73r485,fg73r501,fg73r477,fg73r496,fg73r474,fg73r505],[1,36542016,-102517920,36542016,63661248,8885753,100203264,36542016,63661248,13559616,3732075,2061747,81850176,100203264]⟩,⟨[fg73r550,fg73r473,fg73r474,fg73r708,fg73r447,fg73r494,fg73r485,fg73r121,fg73r501,fg73r477,fg73r496,fg73r709,fg73r710],[1,-65975904,118392192,100203264,8885753,100203264,127322496,73084032,13559616,3732075,2061747,13559616,13559616]⟩,⟨[fg73r633,fg73r592,fg73r711,fg73r218,fg73r493,fg73r712,fg73r447,fg73r494,fg73r500,fg73r121,fg73r501,fg73r567,fg73r634,fg73r635],[5,18555723,199749888,240607360,263903616,199749888,44428765,237112704,436862592,37362816,67798080,18660375,10308735,250849931]⟩,⟨[fg73r633,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r447,fg73r494,fg73r218,fg73r501,fg73r759,fg73r652,fg73r760,fg73r635],[1,39464064,12952224,133166592,5844096,33291648,8885753,60739200,48121472,13559616,33291648,3732075,2061747,103436623]⟩,⟨[fg73r633,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r447,fg73r494,fg73r218,fg73r501,fg73r683,fg73r761,fg73r635,fg73r762],[1,39464064,12952224,133166592,5844096,33291648,8885753,60739200,48121472,13559616,2061747,29559573,103436623,3732075]⟩,⟨[fg73r633,fg73r493,fg73r525,fg73r500,fg73r61,fg73r763,fg73r447,fg73r494,fg73r218,fg73r501,fg73r635,fg73r718,fg73r762,fg73r646],[1,39464064,12952224,133166592,5844096,29559573,8885753,60739200,48121472,13559616,103436623,33291648,3732075,2061747]⟩]
private theorem fg73k21:WidePrice73.allOkay73 14 fg73c21=true:=by decide +kernel
@[reducible] private noncomputable def fg73c22:List FQ.C:=[⟨[fg73r633,fg73r493,fg73r525,fg73r218,fg73r34,fg73r718,fg73r644,fg73r494,fg73r500,fg73r501,fg73r645,fg73r638,fg73r764,fg73r646],[1,39464064,12952224,48121472,5844096,33291648,20844216,60739200,127322496,13559616,3732075,8885753,33291648,2061747]⟩,⟨[fg73r633,fg73r493,fg73r525,fg73r500,fg73r718,fg73r644,fg73r494,fg73r61,fg73r218,fg73r501,fg73r645,fg73r638,fg73r764,fg73r646],[1,39464064,12952224,133166592,33291648,20844216,60739200,5844096,48121472,13559616,3732075,8885753,33291648,2061747]⟩,⟨[fg73r633,fg73r493,fg73r525,fg73r500,fg73r718,fg73r218,fg73r494,fg73r638,fg73r498,fg73r501,fg73r765,fg73r605,fg73r762,fg73r766],[1,39464064,12952224,80573832,9917316,27669188,60739200,8885753,20452284,13559616,2061747,26296380,3732075,18825048]⟩,⟨[fg73r633,fg73r727,fg73r493,fg73r121,fg73r728,fg73r218,fg73r447,fg73r501,fg73r500,fg73r635,fg73r729,fg73r567,fg73r767,fg73r556],[1,12454272,15321600,37362816,42440832,5680640,8885753,13559616,97335936,55151695,-42440832,3732075,2061747,12387240]⟩,⟨[fg73r633,fg73r218,fg73r729,fg73r737,fg73r768,fg73r447,fg73r728,fg73r769,fg73r635,fg73r516,fg73r476,fg73r121,fg73r567,fg73r650,fg73r649],[1,80034176,-59141376,9039744,27228672,8885753,50101632,41061888,88552783,82014336,13559616,437760,3732075,2061747,15364008]⟩,⟨[fg73r633,fg73r638,fg73r673,fg73r61,fg73r218,fg73r644,fg73r494,fg73r649,fg73r729,fg73r501,fg73r567,fg73r650,fg73r716,fg73r516],[1,8885753,263903616,309211776,339144320,257628600,100203264,-16493976,118392192,13559616,3732075,2061747,118392192,291022848]⟩,⟨[fg73r633,fg73r218,fg73r729,fg73r493,fg73r734,fg73r500,fg73r447,fg73r635,fg73r490,fg73r497,fg73r121,fg73r567,fg73r650,fg73r494,fg73r649],[5,240607360,-199749888,263903616,199749888,436862592,44428765,250849931,135596160,67798080,172958976,18660375,10308735,237112704,49481928]⟩,⟨[fg73r633,fg73r729,fg73r689,fg73r500,fg73r644,fg73r494,fg73r61,fg73r516,fg73r638,fg73r501,fg73r652,fg73r653,fg73r716,fg73r654],[1,118392192,263903616,75240704,257628600,100203264,309211776,215782144,8885753,13559616,3732075,2061747,118392192,-16493976]⟩,⟨[fg73r633,fg73r218,fg73r729,fg73r490,fg73r493,fg73r734,fg73r447,fg73r635,fg73r500,fg73r497,fg73r121,fg73r652,fg73r653,fg73r494,fg73r654],[5,240607360,-199749888,135596160,263903616,199749888,44428765,250849931,436862592,67798080,172958976,18660375,10308735,237112704,49481928]⟩,⟨[fg73r633,fg73r728,fg73r500,fg73r218,fg73r121,fg73r729,fg73r447,fg73r139,fg73r635,fg73r770,fg73r501,fg73r496,fg73r704,fg73r771],[1,59196096,118392192,21002240,64153728,-59196096,8885753,18188928,88662223,32076864,13559616,3732075,2061747,13104072]⟩,⟨[fg73r633,fg73r635,fg73r729,fg73r493,fg73r218,fg73r772,fg73r500,fg73r447,fg73r728,fg73r494,fg73r501,fg73r496,fg73r704,fg73r771],[1,42697423,-36213696,15321600,5680640,6227136,84881664,8885753,36213696,12454272,13559616,3732075,2061747,9273672]⟩,⟨[fg73r633,fg73r490,fg73r493,fg73r500,fg73r734,fg73r729,fg73r447,fg73r635,fg73r218,fg73r497,fg73r121,fg73r496,fg73r704,fg73r494,fg73r771],[5,135596160,263903616,436862592,199749888,-199749888,44428765,250849931,240607360,67798080,172958976,18660375,10308735,237112704,49481928]⟩,⟨[fg73r633,fg73r737,fg73r500,fg73r545,fg73r218,fg73r644,fg73r494,fg73r738,fg73r638,fg73r729,fg73r497,fg73r34,fg73r567,fg73r773,fg73r643],[1,9039744,109243008,9039744,8657408,81692856,100203264,39464064,8885753,109352448,13559616,136581120,3732075,2061747,16493976]⟩,⟨[fg73r633,fg73r729,fg73r218,fg73r121,fg73r744,fg73r644,fg73r494,fg73r638,fg73r516,fg73r501,fg73r567,fg73r773,fg73r545,fg73r643],[1,30424320,87476096,69778944,30424320,81692856,100203264,8885753,100203264,13559616,3732075,2061747,57543552,16493976]⟩,⟨[fg73r633,fg73r638,fg73r712,fg73r738,fg73r644,fg73r494,fg73r218,fg73r740,fg73r34,fg73r501,fg73r567,fg73r773,fg73r729,fg73r643],[1,8885753,13559616,43983936,81692856,100203264,174781856,56881440,347904288,13559616,3732075,2061747,118392192,16493976]⟩,⟨[fg73r633,fg73r218,fg73r741,fg73r729,fg73r738,fg73r644,fg73r494,fg73r742,fg73r638,fg73r501,fg73r567,fg73r773,fg73r516,fg73r643],[1,72373376,45527040,145511424,57543552,81692856,100203264,27119232,8885753,13559616,3732075,2061747,245495808,16493976]⟩,⟨[fg73r633,fg73r218,fg73r638,fg73r742,fg73r741,fg73r644,fg73r494,fg73r729,fg73r738,fg73r501,fg73r567,fg73r773,fg73r516,fg73r643],[1,72373376,8885753,27119232,45527040,81692856,100203264,145511424,57543552,13559616,3732075,2061747,245495808,16493976]⟩,⟨[fg73r633,fg73r121,fg73r729,fg73r500,fg73r658,fg73r494,fg73r774,fg73r728,fg73r218,fg73r493,fg73r501,fg73r567,fg73r653,fg73r659],[5,37362816,-199749888,436862592,-44428765,37362816,49481928,199749888,40857472,64153728,67798080,18660375,10308735,-295278696]⟩,⟨[fg73r633,fg73r493,fg73r728,fg73r658,fg73r729,fg73r500,fg73r494,fg73r659,fg73r218,fg73r121,fg73r501,fg73r567,fg73r653,fg73r775],[5,64153728,199749888,-44428765,-199749888,436862592,37362816,-295278696,40857472,37362816,67798080,18660375,10308735,49481928]⟩,⟨[fg73r633,fg73r121,fg73r714,fg73r500,fg73r776,fg73r494,fg73r729,fg73r728,fg73r218,fg73r493,fg73r501,fg73r567,fg73r653,fg73r661],[15,112088448,44428765,1310587776,148445784,112088448,-599249664,599249664,122572416,192461184,203394240,55981125,30926205,-841407323]⟩,⟨[fg73r633,fg73r516,fg73r638,fg73r737,fg73r712,fg73r660,fg73r729,fg73r494,fg73r493,fg73r777,fg73r476,fg73r34,fg73r652,fg73r653,fg73r662],[1,67687272,8885753,9039744,1382364,115808744,-10422108,57265164,42938100,66595628,13559616,42543432,3732075,2061747,4975074]⟩,⟨[fg73r633,fg73r516,fg73r661,fg73r500,fg73r501,fg73r729,fg73r494,fg73r638,fg73r778,fg73r34,fg73r652,fg73r653,fg73r744,fg73r662],[1,70270720,139236408,29932544,13559616,59196096,100203264,8885753,86315328,131623488,3732075,2061747,59196096,-16493976]⟩,⟨[fg73r633,fg73r714,fg73r500,fg73r61,fg73r661,fg73r779,fg73r729,fg73r494,fg73r516,fg73r501,fg73r652,fg73r653,fg73r716,fg73r662],[3,8885753,225722112,927635328,781771553,791710848,355176576,300609792,647346432,40678848,11196225,6185241,355176576,-49481928]⟩,⟨[fg73r633,fg73r714,fg73r661,fg73r780,fg73r660,fg73r729,fg73r781,fg73r494,fg73r61,fg73r662,fg73r501,fg73r652,fg73r653,fg73r34],[3,8885753,-512921311,939516288,728704128,-292169856,292169856,300609792,638906496,-49481928,40678848,11196225,6185241,1165238400]⟩,⟨[fg73r633,fg73r218,fg73r516,fg73r121,fg73r782,fg73r714,fg73r493,fg73r742,fg73r729,fg73r661,fg73r501,fg73r652,fg73r653,fg73r662],[3,309049728,546652800,876023424,217282176,8885753,300609792,381967488,-381967488,-692516575,40678848,11196225,6185241,155143512]⟩,⟨[fg73r633,fg73r218,fg73r493,fg73r661,fg73r729,fg73r742,fg73r714,fg73r782,fg73r121,fg73r516,fg73r501,fg73r652,fg73r653,fg73r662],[3,309049728,300609792,-692516575,-381967488,381967488,8885753,217282176,876023424,546652800,40678848,11196225,6185241,155143512]⟩,⟨[fg73r633,fg73r729,fg73r500,fg73r545,fg73r783,fg73r738,fg73r728,fg73r218,fg73r493,fg73r494,fg73r501,fg73r567,fg73r653,fg73r638],[7,12394080,619080192,123604272,43925112,53655696,148573008,134621600,82342656,321934176,94917312,26124525,14432229,18275159]⟩,⟨[fg73r666,fg73r493,fg73r667,fg73r218,fg73r500,fg73r121,fg73r447,fg73r494,fg73r737,fg73r711,fg73r476,fg73r129,fg73r652,fg73r634,fg73r635],[5,688600800128,1225306446,815305692160,1203234681856,287938890752,493294935285,461905809152,915295791104,915295791104,484011931840,1603896591232,186114750730,21683105635,518755127113]⟩,⟨[fg73r666,fg73r592,fg73r784,fg73r218,fg73r493,fg73r121,fg73r447,fg73r494,fg73r500,fg73r737,fg73r476,fg73r129,fg73r652,fg73r634,fg73r635],[5,227598641330,915295791104,815305692160,688600800128,287938890752,493294935285,461905809152,1203234681856,915295791104,484011931840,1603896591232,186114750730,21683105635,518755127113]⟩,⟨[fg73r666,fg73r635,fg73r554,fg73r218,fg73r734,fg73r497,fg73r493,fg73r447,fg73r494,fg73r34,fg73r711,fg73r500,fg73r652,fg73r637,fg73r123],[5,518755127113,63824010459,815305692160,915295791104,484011931840,688600800128,493294935285,461905809152,627356900352,915295791104,1203234681856,186114750730,21683105635,1141990782080]⟩,⟨[fg73r666,fg73r737,fg73r554,fg73r658,fg73r121,fg73r711,fg73r218,fg73r494,fg73r493,fg73r500,fg73r476,fg73r129,fg73r652,fg73r637,fg73r659],[5,915295791104,63824010459,-493294935285,287938890752,915295791104,815305692160,461905809152,688600800128,1203234681856,484011931840,1603896591232,186114750730,21683105635,-1012050062398]⟩,⟨[fg73r666,fg73r714,fg73r500,fg73r493,fg73r121,fg73r711,fg73r554,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r652,fg73r637,fg73r661],[5,164431645095,1203234681856,688600800128,287938890752,915295791104,63824010459,461905809152,815305692160,915295791104,484011931840,1603896591232,186114750730,21683105635,-847618417303]⟩]
private theorem fg73k22:WidePrice73.allOkay73 14 fg73c22=true:=by decide +kernel
@[reducible] private noncomputable def fg73c23:List FQ.C:=[⟨[fg73r666,fg73r554,fg73r500,fg73r493,fg73r121,fg73r783,fg73r711,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r652,fg73r637,fg73r785],[5,63824010459,1203234681856,688600800128,287938890752,493294935285,915295791104,461905809152,815305692160,915295791104,484011931840,1603896591232,186114750730,21683105635,518755127113]⟩,⟨[fg73r666,fg73r61,fg73r554,fg73r500,fg73r716,fg73r638,fg73r493,fg73r494,fg73r516,fg73r711,fg73r490,fg73r501,fg73r652,fg73r637,fg73r786],[6,1758528053220,-24616193689,2763906414682,-491124911886,591953922342,623910947674,756696983462,33683231806,491124911886,208760302080,580814318208,223337700876,26019726762,1012050062398]⟩,⟨[fg73r666,fg73r525,fg73r500,fg73r718,fg73r447,fg73r494,fg73r61,fg73r218,fg73r490,fg73r501,fg73r759,fg73r760,fg73r787,fg73r493,fg73r635],[3,-212940691340,1726211431168,457647895552,295976961171,460202643712,455093147392,489183415296,104380151040,290407159104,345979045114,13009863381,111668850438,230101321856,1043489709151]⟩,⟨[fg73r666,fg73r493,fg73r788,fg73r500,fg73r61,fg73r525,fg73r447,fg73r494,fg73r490,fg73r501,fg73r218,fg73r760,fg73r759,fg73r718,fg73r635],[3,230101321856,111668850438,1726211431168,455093147392,-212940691340,295976961171,460202643712,104380151040,290407159104,489183415296,13009863381,457647895552,457647895552,1490165110903]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r490,fg73r501,fg73r683,fg73r761,fg73r635,fg73r718,fg73r670],[3,230101321856,-212940691340,1726211431168,455093147392,295976961171,460202643712,489183415296,104380151040,290407159104,13009863381,457647895552,1043489709151,457647895552,111668850438]⟩,⟨[fg73r666,fg73r493,fg73r500,fg73r61,fg73r525,fg73r447,fg73r494,fg73r218,fg73r490,fg73r501,fg73r683,fg73r761,fg73r635,fg73r788,fg73r718],[3,230101321856,1726211431168,455093147392,-212940691340,295976961171,460202643712,489183415296,104380151040,290407159104,13009863381,457647895552,1490165110903,111668850438,457647895552]⟩,⟨[fg73r666,fg73r525,fg73r789,fg73r218,fg73r644,fg73r787,fg73r121,fg73r764,fg73r665,fg73r501,fg73r638,fg73r718,fg73r493,fg73r500,fg73r646],[1,-224381111684,460202643712,163061138432,14816503378,37222950146,887315069184,192026788990,17396691840,114199078208,98658987057,229249739136,230101321856,883908738304,4336621127]⟩,⟨[fg73r666,fg73r525,fg73r218,fg73r764,fg73r644,fg73r787,fg73r121,fg73r493,fg73r500,fg73r789,fg73r638,fg73r718,fg73r123,fg73r501,fg73r646],[1,-224381111684,163061138432,192026788990,14816503378,37222950146,887315069184,230101321856,883908738304,460202643712,98658987057,229249739136,34793383680,96802386368,4336621127]⟩,⟨[fg73r666,fg73r525,fg73r218,fg73r790,fg73r500,fg73r644,fg73r787,fg73r494,fg73r791,fg73r764,fg73r497,fg73r638,fg73r718,fg73r123,fg73r646],[1,5720210172,886455322240,723394183808,916998956544,14816503378,37222950146,230101321856,230101321856,438673219966,96802386368,98658987057,475896170112,228398156416,4336621127]⟩,⟨[fg73r666,fg73r493,fg73r500,fg73r61,fg73r763,fg73r447,fg73r494,fg73r218,fg73r490,fg73r501,fg73r635,fg73r525,fg73r788,fg73r718,fg73r646],[3,230101321856,1726211431168,455093147392,457647895552,295976961171,460202643712,489183415296,104380151040,290407159104,1490165110903,-212940691340,111668850438,457647895552,13009863381]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r718,fg73r644,fg73r494,fg73r61,fg73r218,fg73r490,fg73r501,fg73r638,fg73r792,fg73r764,fg73r646],[3,230101321856,-212940691340,1726211431168,457647895552,491124911886,460202643712,455093147392,489183415296,104380151040,290407159104,295976961171,111668850438,457647895552,13009863381]⟩,⟨[fg73r666,fg73r493,fg73r500,fg73r525,fg73r644,fg73r494,fg73r61,fg73r218,fg73r490,fg73r501,fg73r638,fg73r792,fg73r764,fg73r718,fg73r646],[3,230101321856,1726211431168,-212940691340,491124911886,460202643712,455093147392,489183415296,104380151040,290407159104,295976961171,111668850438,457647895552,457647895552,13009863381]⟩,⟨[fg73r666,fg73r493,fg73r788,fg73r500,fg73r525,fg73r494,fg73r218,fg73r498,fg73r501,fg73r658,fg73r605,fg73r765,fg73r490,fg73r718,fg73r766],[3,230101321856,111668850438,433881672958,-212940691340,460202643712,298111683583,191071731713,290407159104,-295976961171,646164879105,13009863381,104380151040,39029590143,111668850438]⟩,⟨[fg73r666,fg73r493,fg73r788,fg73r218,fg73r34,fg73r714,fg73r494,fg73r500,fg73r194,fg73r501,fg73r525,fg73r764,fg73r765,fg73r718,fg73r661],[3,230101321856,111668850438,489183415296,559473298432,98658987057,460202643712,1271118283776,104380151040,290407159104,-212940691340,418618305409,13009863381,457647895552,-13009863381]⟩,⟨[fg73r666,fg73r788,fg73r498,fg73r212,fg73r34,fg73r793,fg73r494,fg73r493,fg73r525,fg73r488,fg73r501,fg73r714,fg73r765,fg73r516,fg73r661],[3,111668850438,880502407424,703115776,1579149240576,39029590143,494996027392,195307938176,-178147307660,104380151040,290407159104,98658987057,13009863381,390615876352,-13009863381]⟩,⟨[fg73r666,fg73r488,fg73r788,fg73r218,fg73r497,fg73r714,fg73r494,fg73r490,fg73r500,fg73r525,fg73r530,fg73r765,fg73r531,fg73r718,fg73r661],[1,230101321856,37222950146,163061138432,96802386368,32886329019,230101321856,493292861952,423706094592,5720210172,202378429654,4336621127,899752886700,13009863381,-4336621127]⟩,⟨[fg73r666,fg73r493,fg73r788,fg73r500,fg73r714,fg73r494,fg73r61,fg73r218,fg73r490,fg73r501,fg73r525,fg73r764,fg73r765,fg73r718,fg73r661],[3,230101321856,111668850438,1726211431168,98658987057,460202643712,455093147392,489183415296,104380151040,290407159104,-212940691340,418618305409,13009863381,457647895552,-13009863381]⟩,⟨[fg73r666,fg73r788,fg73r532,fg73r516,fg73r61,fg73r793,fg73r494,fg73r493,fg73r490,fg73r501,fg73r525,fg73r714,fg73r765,fg73r218,fg73r661],[3,111668850438,915295791104,1726211431168,1370388938496,39029590143,460202643712,230101321856,104380151040,290407159104,-212940691340,98658987057,13009863381,1300099055360,-13009863381]⟩,⟨[fg73r666,fg73r493,fg73r788,fg73r500,fg73r783,fg73r494,fg73r218,fg73r498,fg73r501,fg73r525,fg73r605,fg73r765,fg73r490,fg73r718,fg73r638],[3,230101321856,111668850438,433881672958,111668850438,460202643712,298111683583,191071731713,290407159104,-212940691340,646164879105,13009863381,104380151040,39029590143,184308110733]⟩,⟨[fg73r666,fg73r727,fg73r737,fg73r493,fg73r476,fg73r728,fg73r218,fg73r447,fg73r139,fg73r500,fg73r635,fg73r729,fg73r496,fg73r767,fg73r556],[15,173966918400,1141990782080,496699192832,1452035795520,1638689974912,807227101568,1479884805855,322559314816,4071436895104,1625852148699,-2780680756992,558344252190,65049316905,226265415057]⟩,⟨[fg73r666,fg73r728,fg73r737,fg73r500,fg73r649,fg73r447,fg73r794,fg73r34,fg73r493,fg73r638,fg73r729,fg73r501,fg73r652,fg73r650,fg73r218],[1,112151212288,11597794560,201106835456,2879776863,83789709734,98850252288,232493888256,5798897280,14869277323,-123749006848,96802386368,37222950146,4336621127,50909926144]⟩,⟨[fg73r666,fg73r494,fg73r729,fg73r493,fg73r500,fg73r728,fg73r447,fg73r218,fg73r635,fg73r737,fg73r476,fg73r129,fg73r496,fg73r653,fg73r654],[5,173966918400,-915295791104,400661909376,1203234681856,287938890752,493294935285,527366801408,518755127113,627356900352,484011931840,740079918976,186114750730,21683105635,63824010459]⟩,⟨[fg73r666,fg73r493,fg73r728,fg73r737,fg73r500,fg73r729,fg73r447,fg73r494,fg73r635,fg73r218,fg73r476,fg73r129,fg73r652,fg73r704,fg73r771],[5,400661909376,287938890752,627356900352,1203234681856,-915295791104,493294935285,173966918400,518755127113,527366801408,484011931840,740079918976,186114750730,21683105635,63824010459]⟩,⟨[fg73r666,fg73r121,fg73r738,fg73r500,fg73r729,fg73r644,fg73r494,fg73r218,fg73r638,fg73r545,fg73r737,fg73r501,fg73r652,fg73r773,fg73r643],[3,366944519808,36496549120,620717198208,74696263680,494531242766,690303965568,452686866176,295976961171,615607701888,34793383680,290407159104,111668850438,13009863381,168285833763]⟩,⟨[fg73r666,fg73r655,fg73r218,fg73r738,fg73r121,fg73r729,fg73r644,fg73r494,fg73r737,fg73r638,fg73r545,fg73r500,fg73r501,fg73r652,fg73r637],[3,168285833763,452686866176,36496549120,366944519808,74696263680,494531242766,690303965568,34793383680,295976961171,615607701888,620717198208,290407159104,111668850438,13009863381]⟩,⟨[fg73r666,fg73r737,fg73r729,fg73r500,fg73r658,fg73r545,fg73r61,fg73r728,fg73r218,fg73r476,fg73r494,fg73r501,fg73r652,fg73r653,fg73r659],[1,36829130134,-149019685976,261210241818,-98658987057,42549340306,29073173508,112190555842,50870582590,37847003361,5720210172,58955383007,37222950146,4336621127,-134331067990]⟩,⟨[fg73r666,fg73r737,fg73r714,fg73r500,fg73r545,fg73r61,fg73r729,fg73r728,fg73r218,fg73r476,fg73r494,fg73r501,fg73r652,fg73r653,fg73r661],[1,36829130134,32886329019,261210241818,42549340306,29073173508,-149019685976,112190555842,50870582590,37847003361,5720210172,58955383007,37222950146,4336621127,-101444738971]⟩,⟨[fg73r666,fg73r737,fg73r729,fg73r500,fg73r545,fg73r783,fg73r61,fg73r728,fg73r218,fg73r476,fg73r494,fg73r501,fg73r652,fg73r653,fg73r785],[1,36829130134,-149019685976,261210241818,42549340306,98658987057,29073173508,112190555842,50870582590,37847003361,5720210172,58955383007,37222950146,4336621127,35672080933]⟩,⟨[fg73r674,fg73r493,fg73r667,fg73r218,fg73r500,fg73r121,fg73r447,fg73r494,fg73r737,fg73r711,fg73r476,fg73r129,fg73r652,fg73r634,fg73r635],[5,688600800128,1225306446,815305692160,1203234681856,287938890752,493294935285,287938890752,915295791104,915295791104,570995391040,1603896591232,186114750730,21683105635,518755127113]⟩,⟨[fg73r674,fg73r592,fg73r784,fg73r218,fg73r493,fg73r712,fg73r447,fg73r494,fg73r500,fg73r737,fg73r476,fg73r129,fg73r652,fg73r634,fg73r635],[5,227598641330,915295791104,815305692160,688600800128,287938890752,493294935285,287938890752,1203234681856,627356900352,570995391040,740079918976,186114750730,21683105635,518755127113]⟩,⟨[fg73r674,fg73r737,fg73r554,fg73r658,fg73r712,fg73r711,fg73r218,fg73r494,fg73r493,fg73r500,fg73r476,fg73r129,fg73r652,fg73r637,fg73r659],[5,627356900352,63824010459,-493294935285,287938890752,915295791104,815305692160,287938890752,688600800128,1203234681856,570995391040,740079918976,186114750730,21683105635,-1012050062398]⟩,⟨[fg73r674,fg73r714,fg73r500,fg73r493,fg73r712,fg73r711,fg73r554,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r652,fg73r637,fg73r661],[5,164431645095,1203234681856,688600800128,287938890752,915295791104,63824010459,287938890752,815305692160,627356900352,570995391040,740079918976,186114750730,21683105635,-847618417303]⟩]
private theorem fg73k23:WidePrice73.allOkay73 14 fg73c23=true:=by decide +kernel
@[reducible] private noncomputable def fg73c24:List FQ.C:=[⟨[fg73r674,fg73r554,fg73r500,fg73r493,fg73r712,fg73r783,fg73r711,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r652,fg73r637,fg73r785],[5,63824010459,1203234681856,688600800128,287938890752,493294935285,915295791104,287938890752,815305692160,627356900352,570995391040,740079918976,186114750730,21683105635,518755127113]⟩,⟨[fg73r674,fg73r61,fg73r554,fg73r500,fg73r716,fg73r638,fg73r493,fg73r494,fg73r516,fg73r711,fg73r501,fg73r652,fg73r637,fg73r786],[6,1967288355300,-24616193689,2972666716762,-491124911886,591953922342,623910947674,547936681382,33683231806,491124911886,685194469248,223337700876,26019726762,1012050062398]⟩,⟨[fg73r674,fg73r525,fg73r500,fg73r718,fg73r447,fg73r494,fg73r61,fg73r218,fg73r501,fg73r759,fg73r760,fg73r787,fg73r493,fg73r635],[3,-212940691340,1830591582208,457647895552,295976961171,355822492672,559473298432,489183415296,342597234624,345979045114,13009863381,111668850438,230101321856,1043489709151]⟩,⟨[fg73r674,fg73r788,fg73r500,fg73r718,fg73r447,fg73r494,fg73r218,fg73r501,fg73r61,fg73r760,fg73r759,fg73r493,fg73r525,fg73r635],[3,111668850438,1830591582208,457647895552,295976961171,355822492672,489183415296,342597234624,559473298432,13009863381,457647895552,230101321856,-212940691340,1490165110903]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r500,fg73r61,fg73r525,fg73r447,fg73r494,fg73r501,fg73r218,fg73r760,fg73r759,fg73r718,fg73r635],[3,230101321856,111668850438,1830591582208,559473298432,-212940691340,295976961171,355822492672,342597234624,489183415296,13009863381,457647895552,457647895552,1490165110903]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r501,fg73r683,fg73r761,fg73r635,fg73r718,fg73r670],[3,230101321856,-212940691340,1830591582208,559473298432,295976961171,355822492672,489183415296,342597234624,13009863381,457647895552,1043489709151,457647895552,111668850438]⟩,⟨[fg73r674,fg73r493,fg73r500,fg73r61,fg73r525,fg73r447,fg73r494,fg73r218,fg73r501,fg73r683,fg73r761,fg73r635,fg73r788,fg73r718],[3,230101321856,1830591582208,559473298432,-212940691340,295976961171,355822492672,489183415296,342597234624,13009863381,457647895552,1490165110903,111668850438,457647895552]⟩,⟨[fg73r674,fg73r525,fg73r789,fg73r218,fg73r644,fg73r787,fg73r121,fg73r764,fg73r501,fg73r638,fg73r718,fg73r493,fg73r500,fg73r646],[1,-189587728004,355822492672,163061138432,14816503378,37222950146,643761383424,174630097150,114199078208,98658987057,211853047296,195307938176,779528587264,4336621127]⟩,⟨[fg73r674,fg73r525,fg73r218,fg73r764,fg73r644,fg73r787,fg73r121,fg73r493,fg73r500,fg73r789,fg73r638,fg73r718,fg73r501,fg73r646],[1,-189587728004,163061138432,174630097150,14816503378,37222950146,643761383424,195307938176,779528587264,355822492672,98658987057,211853047296,114199078208,4336621127]⟩,⟨[fg73r674,fg73r525,fg73r218,fg73r790,fg73r500,fg73r644,fg73r787,fg73r494,fg73r791,fg73r764,fg73r497,fg73r638,fg73r718,fg73r123,fg73r646],[1,5720210172,886455322240,723394183808,916998956544,14816503378,37222950146,195307938176,230101321856,438673219966,114199078208,98658987057,475896170112,228398156416,4336621127]⟩,⟨[fg73r674,fg73r493,fg73r500,fg73r61,fg73r763,fg73r447,fg73r494,fg73r218,fg73r501,fg73r635,fg73r525,fg73r788,fg73r718,fg73r646],[3,230101321856,1830591582208,559473298432,457647895552,295976961171,355822492672,489183415296,342597234624,1490165110903,-212940691340,111668850438,457647895552,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r501,fg73r635,fg73r792,fg73r759,fg73r718,fg73r646],[3,230101321856,-212940691340,1830591582208,559473298432,295976961171,355822492672,489183415296,342597234624,1043489709151,111668850438,457647895552,457647895552,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r501,fg73r635,fg73r792,fg73r761,fg73r718,fg73r646],[3,230101321856,-212940691340,1830591582208,559473298432,295976961171,355822492672,489183415296,342597234624,1043489709151,111668850438,457647895552,457647895552,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r494,fg73r218,fg73r501,fg73r635,fg73r792,fg73r763,fg73r718,fg73r646],[3,230101321856,-212940691340,1830591582208,559473298432,295976961171,355822492672,489183415296,342597234624,1043489709151,111668850438,457647895552,457647895552,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r718,fg73r644,fg73r494,fg73r61,fg73r218,fg73r501,fg73r638,fg73r792,fg73r764,fg73r646],[3,230101321856,-212940691340,1830591582208,457647895552,491124911886,355822492672,559473298432,489183415296,342597234624,295976961171,111668850438,457647895552,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r500,fg73r525,fg73r644,fg73r494,fg73r61,fg73r218,fg73r501,fg73r638,fg73r792,fg73r764,fg73r718,fg73r646],[3,230101321856,1830591582208,-212940691340,491124911886,355822492672,559473298432,489183415296,342597234624,295976961171,111668850438,457647895552,457647895552,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r500,fg73r644,fg73r494,fg73r61,fg73r218,fg73r501,fg73r638,fg73r792,fg73r764,fg73r718,fg73r525,fg73r646],[3,230101321856,1830591582208,491124911886,355822492672,559473298432,489183415296,342597234624,295976961171,111668850438,457647895552,457647895552,-212940691340,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r500,fg73r525,fg73r494,fg73r218,fg73r498,fg73r501,fg73r658,fg73r605,fg73r765,fg73r718,fg73r766],[3,230101321856,111668850438,433881672958,-212940691340,355822492672,350301759103,138881656193,342597234624,-295976961171,698354954625,13009863381,39029590143,111668850438]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r218,fg73r34,fg73r494,fg73r500,fg73r501,fg73r525,fg73r764,fg73r714,fg73r765,fg73r718,fg73r661],[3,230101321856,111668850438,489183415296,559473298432,355822492672,1271118283776,342597234624,-212940691340,418618305409,98658987057,13009863381,457647895552,-13009863381]⟩,⟨[fg73r674,fg73r788,fg73r498,fg73r34,fg73r516,fg73r494,fg73r493,fg73r525,fg73r501,fg73r714,fg73r765,fg73r513,fg73r793,fg73r661],[1,37222950146,293383616512,526734638080,130322478080,130322478080,64985460096,-59265249924,114199078208,32886329019,4336621127,35144941568,13009863381,-4336621127]⟩,⟨[fg73r674,fg73r488,fg73r788,fg73r218,fg73r497,fg73r714,fg73r494,fg73r490,fg73r500,fg73r525,fg73r530,fg73r765,fg73r718,fg73r531,fg73r661],[1,230101321856,37222950146,163061138432,114199078208,32886329019,195307938176,493292861952,423706094592,5720210172,202378429654,4336621127,13009863381,899752886700,-4336621127]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r500,fg73r494,fg73r61,fg73r218,fg73r501,fg73r525,fg73r764,fg73r714,fg73r765,fg73r718,fg73r661],[3,230101321856,111668850438,1830591582208,355822492672,559473298432,489183415296,342597234624,-212940691340,418618305409,98658987057,13009863381,457647895552,-13009863381]⟩,⟨[fg73r674,fg73r788,fg73r532,fg73r516,fg73r61,fg73r494,fg73r493,fg73r501,fg73r525,fg73r714,fg73r765,fg73r218,fg73r793,fg73r661],[3,111668850438,915295791104,1830591582208,1474769089536,355822492672,230101321856,342597234624,-212940691340,98658987057,13009863381,1404479206400,39029590143,-13009863381]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r500,fg73r783,fg73r494,fg73r218,fg73r498,fg73r501,fg73r525,fg73r605,fg73r765,fg73r718,fg73r638],[3,230101321856,111668850438,433881672958,111668850438,355822492672,350301759103,138881656193,342597234624,-212940691340,698354954625,13009863381,39029590143,184308110733]⟩,⟨[fg73r674,fg73r737,fg73r493,fg73r476,fg73r728,fg73r218,fg73r447,fg73r139,fg73r500,fg73r635,fg73r729,fg73r496,fg73r767,fg73r556],[15,1141990782080,461905809152,1712986173120,1603896591232,842020485248,1479884805855,740079918976,4349783964544,1556265381339,-2745887373312,558344252190,65049316905,191472031377]⟩,⟨[fg73r674,fg73r728,fg73r500,fg73r649,fg73r447,fg73r794,fg73r34,fg73r493,fg73r638,fg73r729,fg73r501,fg73r652,fg73r650,fg73r218],[1,88955623168,177911246336,-2919120417,14202942374,156839225088,313678450176,17396691840,84456044683,-88955623168,114199078208,37222950146,4336621127,74105515264]⟩,⟨[fg73r674,fg73r729,fg73r493,fg73r500,fg73r728,fg73r447,fg73r218,fg73r635,fg73r737,fg73r476,fg73r129,fg73r496,fg73r653,fg73r654],[5,-915295791104,400661909376,1203234681856,287938890752,493294935285,527366801408,518755127113,627356900352,570995391040,740079918976,186114750730,21683105635,63824010459]⟩,⟨[fg73r674,fg73r493,fg73r728,fg73r737,fg73r500,fg73r729,fg73r447,fg73r635,fg73r218,fg73r476,fg73r129,fg73r652,fg73r704,fg73r771],[5,400661909376,287938890752,627356900352,1203234681856,-915295791104,493294935285,518755127113,527366801408,570995391040,740079918976,186114750730,21683105635,63824010459]⟩,⟨[fg73r674,fg73r121,fg73r738,fg73r500,fg73r729,fg73r644,fg73r494,fg73r218,fg73r638,fg73r545,fg73r501,fg73r496,fg73r641,fg73r795],[3,575704821888,1703165440,585923814528,5109496320,494531242766,585923814528,487480249856,295976961171,685194469248,342597234624,111668850438,13009863381,-168285833763]⟩,⟨[fg73r674,fg73r121,fg73r738,fg73r500,fg73r729,fg73r644,fg73r494,fg73r218,fg73r638,fg73r545,fg73r501,fg73r652,fg73r773,fg73r643],[3,575704821888,1703165440,585923814528,5109496320,494531242766,585923814528,487480249856,295976961171,685194469248,342597234624,111668850438,13009863381,168285833763]⟩,⟨[fg73r674,fg73r655,fg73r218,fg73r738,fg73r121,fg73r729,fg73r644,fg73r494,fg73r638,fg73r545,fg73r500,fg73r501,fg73r652,fg73r637],[3,168285833763,487480249856,1703165440,575704821888,5109496320,494531242766,585923814528,295976961171,685194469248,585923814528,342597234624,111668850438,13009863381]⟩,⟨[fg73r674,fg73r737,fg73r729,fg73r500,fg73r658,fg73r545,fg73r728,fg73r218,fg73r493,fg73r476,fg73r501,fg73r652,fg73r653,fg73r659],[1,65902303642,-149019685976,232137068310,-98658987057,42549340306,83117382334,79943756098,29073173508,98853455463,15345622745,37222950146,4336621127,-134331067990]⟩]
private theorem fg73k24:WidePrice73.allOkay73 14 fg73c24=true:=by decide +kernel
@[reducible] private noncomputable def fg73c25:List FQ.C:=[⟨[fg73r674,fg73r737,fg73r714,fg73r500,fg73r545,fg73r729,fg73r728,fg73r218,fg73r493,fg73r476,fg73r501,fg73r652,fg73r653,fg73r661],[1,65902303642,32886329019,232137068310,42549340306,-149019685976,83117382334,79943756098,29073173508,98853455463,15345622745,37222950146,4336621127,-101444738971]⟩,⟨[fg73r674,fg73r737,fg73r729,fg73r500,fg73r545,fg73r783,fg73r728,fg73r218,fg73r493,fg73r476,fg73r501,fg73r652,fg73r653,fg73r785],[1,65902303642,-149019685976,232137068310,42549340306,98658987057,83117382334,79943756098,29073173508,98853455463,15345622745,37222950146,4336621127,35672080933]⟩,⟨[fg73r675,fg73r592,fg73r796,fg73r516,fg73r493,fg73r447,fg73r139,fg73r500,fg73r737,fg73r129,fg73r552,fg73r676,fg73r677,fg73r678],[5,3429,49664,32640,66688,12685,66688,17024,49664,116352,4790,2785,420,59053]⟩,⟨[fg73r675,fg73r493,fg73r554,fg73r516,fg73r500,fg73r447,fg73r139,fg73r737,fg73r796,fg73r129,fg73r552,fg73r557,fg73r677,fg73r678],[5,66688,11784,32640,17024,12685,66688,49664,49664,116352,4790,2785,420,59053]⟩,⟨[fg73r675,fg73r796,fg73r34,fg73r516,fg73r700,fg73r447,fg73r139,fg73r712,fg73r678,fg73r493,fg73r737,fg73r552,fg73r679,fg73r677,fg73r556],[3,28096,38592,28096,8512,7611,36608,21568,32027,28096,6528,2874,1671,252,355]⟩,⟨[fg73r675,fg73r680,fg73r796,fg73r516,fg73r701,fg73r493,fg73r139,fg73r737,fg73r218,fg73r61,fg73r129,fg73r552,fg73r679,fg73r677,fg73r640],[6,15222,16554,160030,71738,65678,65678,16554,120862,143476,10494,5748,3342,504,3059]⟩,⟨[fg73r675,fg73r796,fg73r737,fg73r516,fg73r61,fg73r522,fg73r636,fg73r680,fg73r218,fg73r129,fg73r552,fg73r679,fg73r677,fg73r558],[1,2759,2759,70457,100537,32839,1010,2537,62919,1749,958,557,84,5983]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r516,fg73r490,fg73r759,fg73r561,fg73r798,fg73r678,fg73r683],[3,30080,8416,60160,30080,24832,7611,30080,19584,19584,24832,2874,1671,75163,252]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r516,fg73r490,fg73r683,fg73r761,fg73r798,fg73r678,fg73r799],[3,30080,8416,60160,30080,24832,7611,30080,19584,19584,252,21958,1671,75163,2874]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r635,fg73r447,fg73r139,fg73r516,fg73r490,fg73r683,fg73r798,fg73r759,fg73r678,fg73r797],[3,30080,8416,60160,30080,2874,7611,30080,19584,19584,252,1671,24832,75163,24832]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r797,fg73r447,fg73r139,fg73r61,fg73r516,fg73r490,fg73r682,fg73r683,fg73r798,fg73r759,fg73r493,fg73r678],[3,8416,60160,24832,7611,30080,30080,19584,19584,2874,252,1671,24832,30080,75163]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r516,fg73r490,fg73r682,fg73r683,fg73r798,fg73r759,fg73r678,fg73r797],[3,30080,8416,60160,30080,7611,30080,19584,19584,2874,252,1671,24832,75163,24832]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r516,fg73r490,fg73r670,fg73r477,fg73r683,fg73r678,fg73r759],[3,30080,8416,60160,30080,24832,7611,30080,19584,19584,1671,2874,252,75163,24832]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r516,fg73r490,fg73r670,fg73r761,fg73r683,fg73r678,fg73r799],[3,30080,8416,60160,30080,24832,7611,30080,19584,19584,1671,21958,252,75163,2874]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r763,fg73r447,fg73r139,fg73r516,fg73r490,fg73r670,fg73r797,fg73r683,fg73r678,fg73r799],[3,30080,8416,60160,30080,21958,7611,30080,19584,19584,1671,24832,252,75163,2874]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r797,fg73r447,fg73r139,fg73r61,fg73r516,fg73r490,fg73r682,fg73r670,fg73r683,fg73r678,fg73r761],[3,30080,8416,60160,24832,7611,30080,30080,19584,19584,2874,1671,252,75163,24832]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r516,fg73r490,fg73r682,fg73r670,fg73r683,fg73r761,fg73r678,fg73r797],[3,30080,8416,60160,30080,7611,30080,19584,19584,2874,1671,252,24832,75163,24832]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r635,fg73r447,fg73r139,fg73r516,fg73r490,fg73r683,fg73r797,fg73r678,fg73r759,fg73r684],[3,30080,8416,60160,30080,2874,7611,30080,19584,19584,252,24832,75163,24832,1671]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r635,fg73r447,fg73r139,fg73r516,fg73r490,fg73r683,fg73r797,fg73r678,fg73r761,fg73r684],[3,30080,8416,60160,30080,2874,7611,30080,19584,19584,252,24832,75163,24832,1671]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r61,fg73r763,fg73r447,fg73r139,fg73r516,fg73r490,fg73r683,fg73r797,fg73r799,fg73r678,fg73r684],[3,30080,8416,60160,30080,21958,7611,30080,19584,19584,252,24832,2874,75163,1671]⟩,⟨[fg73r675,fg73r139,fg73r493,fg73r680,fg73r800,fg73r681,fg73r516,fg73r500,fg73r737,fg73r727,fg73r552,fg73r801,fg73r750,fg73r677,fg73r556],[7,101120,101120,17759,116352,8162,45696,47104,15232,77568,6706,3899,-15232,588,20376]⟩,⟨[fg73r675,fg73r32,fg73r737,fg73r649,fg73r681,fg73r794,fg73r34,fg73r768,fg73r680,fg73r750,fg73r552,fg73r687,fg73r516,fg73r688],[1,36608,2176,3752,1166,2176,64512,32256,2537,-2176,958,557,6528,84]⟩,⟨[fg73r675,fg73r212,fg73r649,fg73r194,fg73r61,fg73r685,fg73r681,fg73r34,fg73r750,fg73r552,fg73r687,fg73r802,fg73r680,fg73r688],[1,73216,-4312,6528,30080,66688,65678,73216,30080,958,557,30080,2537,84]⟩,⟨[fg73r675,fg73r680,fg73r61,fg73r673,fg73r681,fg73r139,fg73r737,fg73r34,fg73r649,fg73r750,fg73r552,fg73r687,fg73r493,fg73r516,fg73r688],[1,2537,4352,12928,1166,10752,2176,21504,1064,-2176,958,557,10752,6528,84]⟩,⟨[fg73r675,fg73r680,fg73r673,fg73r61,fg73r490,fg73r218,fg73r681,fg73r649,fg73r750,fg73r552,fg73r687,fg73r716,fg73r516,fg73r688],[1,2537,66688,96768,6528,60160,65678,-4312,30080,958,557,30080,66688,84]⟩,⟨[fg73r675,fg73r803,fg73r121,fg73r750,fg73r139,fg73r493,fg73r681,fg73r680,fg73r683,fg73r804,fg73r516,fg73r561,fg73r690,fg73r737,fg73r654],[1,21568,34624,-2176,19392,19392,1166,2537,84,25920,28096,958,557,2176,-1096]⟩,⟨[fg73r675,fg73r805,fg73r750,fg73r139,fg73r712,fg73r678,fg73r447,fg73r34,fg73r728,fg73r683,fg73r806,fg73r561,fg73r690,fg73r737,fg73r654],[1,14048,-14048,15040,4352,20041,2537,40960,7520,84,21568,958,557,2176,4840]⟩,⟨[fg73r675,fg73r493,fg73r737,fg73r500,fg73r750,fg73r447,fg73r139,fg73r678,fg73r516,fg73r129,fg73r477,fg73r564,fg73r704,fg73r771],[5,66688,49664,17024,-49664,12685,66688,59053,32640,116352,4790,2785,420,11784]⟩,⟨[fg73r675,fg73r680,fg73r490,fg73r546,fg73r681,fg73r212,fg73r696,fg73r807,fg73r808,fg73r552,fg73r555,fg73r677,fg73r643],[1,2537,73216,6016,29582,31104,12544,33344,33344,958,557,84,4312]⟩,⟨[fg73r675,fg73r447,fg73r500,fg73r712,fg73r121,fg73r545,fg73r809,fg73r752,fg73r218,fg73r737,fg73r552,fg73r555,fg73r677,fg73r643],[4,10148,24165,15461,221285,120320,142538,8055,108371,8704,3832,2228,336,17248]⟩,⟨[fg73r675,fg73r810,fg73r680,fg73r750,fg73r516,fg73r695,fg73r681,fg73r752,fg73r218,fg73r194,fg73r552,fg73r555,fg73r677,fg73r643],[1,73216,2537,103296,73216,6528,74382,34432,25728,6528,958,557,84,22616]⟩,⟨[fg73r675,fg73r34,fg73r680,fg73r692,fg73r691,fg73r681,fg73r750,fg73r752,fg73r123,fg73r552,fg73r555,fg73r677,fg73r643],[3,219648,7611,69248,49664,76714,90240,30080,19584,2874,1671,252,12936]⟩]
private theorem fg73k25:WidePrice73.allOkay73 14 fg73c25=true:=by decide +kernel
@[reducible] private noncomputable def fg73c26:List FQ.C:=[⟨[fg73r675,fg73r752,fg73r500,fg73r739,fg73r737,fg73r447,fg73r678,fg73r218,fg73r129,fg73r552,fg73r555,fg73r809,fg73r677,fg73r643],[3,36608,19584,90240,200064,7611,122267,324352,580608,2874,1671,290304,252,12936]⟩,⟨[fg73r675,fg73r750,fg73r545,fg73r61,fg73r89,fg73r681,fg73r680,fg73r516,fg73r490,fg73r552,fg73r555,fg73r716,fg73r677,fg73r643],[3,23552,66688,43136,-86272,63658,7611,19584,19584,2874,1671,23552,252,12936]⟩,⟨[fg73r675,fg73r737,fg73r750,fg73r500,fg73r621,fg73r774,fg73r139,fg73r516,fg73r493,fg73r129,fg73r552,fg73r690,fg73r677,fg73r697],[5,49664,-49664,17024,-12685,11784,66688,32640,66688,116352,4790,2785,420,-71738]⟩,⟨[fg73r675,fg73r493,fg73r737,fg73r621,fg73r750,fg73r500,fg73r139,fg73r697,fg73r516,fg73r129,fg73r552,fg73r690,fg73r677,fg73r775],[5,66688,49664,-12685,-49664,17024,66688,-71738,32640,116352,4790,2785,420,11784]⟩,⟨[fg73r675,fg73r737,fg73r626,fg73r500,fg73r776,fg73r750,fg73r139,fg73r516,fg73r493,fg73r129,fg73r552,fg73r690,fg73r677,fg73r698],[15,148992,12685,51072,35352,-148992,200064,97920,200064,349056,14370,8355,1260,-202529]⟩,⟨[fg73r675,fg73r712,fg73r61,fg73r737,fg73r212,fg73r750,fg73r545,fg73r139,fg73r516,fg73r680,fg73r493,fg73r561,fg73r690,fg73r677,fg73r698],[1,1472,1472,2176,1408,-3648,7856,8624,5120,2537,8624,958,557,84,-1778]⟩,⟨[fg73r675,fg73r737,fg73r750,fg73r212,fg73r545,fg73r783,fg73r139,fg73r516,fg73r493,fg73r129,fg73r552,fg73r690,fg73r677,fg73r680],[1,3648,-3648,2880,7856,1778,8624,3648,8624,4416,958,557,84,759]⟩,⟨[fg73r699,fg73r592,fg73r796,fg73r218,fg73r493,fg73r447,fg73r139,fg73r500,fg73r737,fg73r129,fg73r552,fg73r676,fg73r677,fg73r678],[5,18965271,293589011,289779565,393301632,69271540,393301632,293589011,293589011,686890643,27830440,16604595,2896250,348452847]⟩,⟨[fg73r699,fg73r493,fg73r554,fg73r218,fg73r500,fg73r447,fg73r139,fg73r737,fg73r796,fg73r129,fg73r552,fg73r557,fg73r677,fg73r678],[5,393301632,68779056,289779565,293589011,69271540,393301632,293589011,293589011,686890643,27830440,16604595,2896250,348452847]⟩,⟨[fg73r699,fg73r796,fg73r34,fg73r516,fg73r640,fg73r700,fg73r139,fg73r680,fg73r636,fg73r493,fg73r737,fg73r552,fg73r679,fg73r677,fg73r712],[12,203344362,1845873886,203344362,53869863,95049816,745150890,166251696,803765502,650101074,155101112,66793056,39851028,6951000,48243250]⟩,⟨[fg73r699,fg73r697,fg73r493,fg73r737,fg73r621,fg73r500,fg73r139,fg73r218,fg73r796,fg73r129,fg73r552,fg73r679,fg73r677,fg73r556],[5,-417724387,393301632,293589011,-69271540,293589011,393301632,289779565,293589011,686890643,27830440,16604595,2896250,18965271]⟩,⟨[fg73r699,fg73r796,fg73r626,fg73r500,fg73r556,fg73r493,fg73r139,fg73r737,fg73r218,fg73r129,fg73r552,fg73r679,fg73r677,fg73r698],[15,880767033,69271540,880767033,56895813,1179904896,1179904896,880767033,869338695,2060671929,83491320,49813785,8688750,-1183901621]⟩,⟨[fg73r699,fg73r737,fg73r556,fg73r218,fg73r783,fg73r796,fg73r139,fg73r493,fg73r500,fg73r129,fg73r552,fg73r679,fg73r677,fg73r811],[5,293589011,18965271,289779565,69271540,293589011,393301632,393301632,293589011,686890643,27830440,16604595,2896250,348452847]⟩,⟨[fg73r699,fg73r796,fg73r737,fg73r516,fg73r61,fg73r522,fg73r636,fg73r680,fg73r218,fg73r129,fg73r552,fg73r679,fg73r677,fg73r558],[2,33890727,33890727,830263093,1184789447,388417081,9769102,27708616,936405817,24121625,11132176,6641838,1158500,71074218]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r218,fg73r490,fg73r759,fg73r561,fg73r798,fg73r678,fg73r683],[6,354526354,95268260,941704376,354526354,293589011,83125848,354526354,347735478,232651668,293589011,33396528,19925514,887885834,3475500]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r218,fg73r490,fg73r683,fg73r761,fg73r798,fg73r678,fg73r799],[6,354526354,95268260,941704376,354526354,293589011,83125848,354526354,347735478,232651668,3475500,260192483,19925514,887885834,33396528]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r635,fg73r447,fg73r139,fg73r218,fg73r490,fg73r683,fg73r798,fg73r759,fg73r678,fg73r797],[6,354526354,95268260,941704376,354526354,33396528,83125848,354526354,347735478,232651668,3475500,19925514,293589011,887885834,293589011]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r797,fg73r447,fg73r139,fg73r61,fg73r218,fg73r490,fg73r682,fg73r683,fg73r798,fg73r759,fg73r493,fg73r678],[6,95268260,941704376,293589011,83125848,354526354,354526354,347735478,232651668,33396528,3475500,19925514,293589011,354526354,887885834]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r490,fg73r682,fg73r683,fg73r798,fg73r759,fg73r678,fg73r797],[6,354526354,95268260,941704376,354526354,83125848,354526354,347735478,232651668,33396528,3475500,19925514,293589011,887885834,293589011]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r218,fg73r490,fg73r670,fg73r477,fg73r683,fg73r678,fg73r759],[6,354526354,95268260,941704376,354526354,293589011,83125848,354526354,347735478,232651668,19925514,33396528,3475500,887885834,293589011]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r218,fg73r490,fg73r670,fg73r761,fg73r683,fg73r678,fg73r799],[6,354526354,95268260,941704376,354526354,293589011,83125848,354526354,347735478,232651668,19925514,260192483,3475500,887885834,33396528]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r763,fg73r447,fg73r139,fg73r218,fg73r490,fg73r670,fg73r797,fg73r683,fg73r678,fg73r799],[6,354526354,95268260,941704376,354526354,260192483,83125848,354526354,347735478,232651668,19925514,293589011,3475500,887885834,33396528]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r797,fg73r447,fg73r139,fg73r61,fg73r218,fg73r490,fg73r682,fg73r670,fg73r683,fg73r678,fg73r761],[6,354526354,95268260,941704376,293589011,83125848,354526354,354526354,347735478,232651668,33396528,19925514,3475500,887885834,293589011]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r490,fg73r682,fg73r670,fg73r683,fg73r761,fg73r678,fg73r797],[6,354526354,95268260,941704376,354526354,83125848,354526354,347735478,232651668,33396528,19925514,3475500,293589011,887885834,293589011]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r635,fg73r447,fg73r139,fg73r218,fg73r490,fg73r683,fg73r797,fg73r678,fg73r759,fg73r684],[6,354526354,95268260,941704376,354526354,33396528,83125848,354526354,347735478,232651668,3475500,293589011,887885834,293589011,19925514]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r635,fg73r447,fg73r139,fg73r218,fg73r490,fg73r683,fg73r797,fg73r678,fg73r761,fg73r684],[6,354526354,95268260,941704376,354526354,33396528,83125848,354526354,347735478,232651668,3475500,293589011,887885834,293589011,19925514]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r763,fg73r447,fg73r139,fg73r218,fg73r490,fg73r683,fg73r797,fg73r799,fg73r678,fg73r684],[6,354526354,95268260,941704376,354526354,260192483,83125848,354526354,347735478,232651668,3475500,293589011,33396528,887885834,19925514]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r490,fg73r682,fg73r683,fg73r763,fg73r678,fg73r797,fg73r684],[6,354526354,95268260,941704376,354526354,83125848,354526354,347735478,232651668,33396528,3475500,293589011,887885834,293589011,19925514]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r218,fg73r490,fg73r682,fg73r683,fg73r678,fg73r759,fg73r684],[6,354526354,95268260,941704376,354526354,293589011,83125848,354526354,347735478,232651668,33396528,3475500,887885834,293589011,19925514]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r218,fg73r490,fg73r682,fg73r683,fg73r678,fg73r761,fg73r684],[6,354526354,95268260,941704376,354526354,293589011,83125848,354526354,347735478,232651668,33396528,3475500,887885834,293589011,19925514]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r61,fg73r797,fg73r447,fg73r139,fg73r218,fg73r490,fg73r682,fg73r683,fg73r678,fg73r763,fg73r684],[6,354526354,95268260,941704376,354526354,293589011,83125848,354526354,347735478,232651668,33396528,3475500,887885834,293589011,19925514]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r797,fg73r681,fg73r139,fg73r61,fg73r218,fg73r490,fg73r682,fg73r683,fg73r812,fg73r680,fg73r684],[6,354526354,95268260,941704376,293589011,203344362,354526354,354526354,347735478,232651668,33396528,3475500,293589011,83125848,19925514]⟩]
private theorem fg73k26:WidePrice73.allOkay73 14 fg73c26=true:=by decide +kernel
@[reducible] private noncomputable def fg73c27:List FQ.C:=[⟨[fg73r699,fg73r493,fg73r500,fg73r525,fg73r681,fg73r139,fg73r61,fg73r218,fg73r490,fg73r682,fg73r683,fg73r812,fg73r680,fg73r797,fg73r684],[6,354526354,941704376,95268260,203344362,354526354,354526354,347735478,232651668,33396528,3475500,293589011,83125848,293589011,19925514]⟩,⟨[fg73r699,fg73r212,fg73r649,fg73r737,fg73r61,fg73r685,fg73r681,fg73r34,fg73r756,fg73r750,fg73r552,fg73r687,fg73r680,fg73r688],[3,1006037157,-76723056,38775278,531789531,1179904896,1165251243,1257455452,570564809,531789531,16698264,9962757,41562924,1737750]⟩,⟨[fg73r699,fg73r32,fg73r737,fg73r34,fg73r649,fg73r681,fg73r794,fg73r768,fg73r680,fg73r750,fg73r552,fg73r687,fg73r218,fg73r688],[12,2127158124,155101112,5029821808,263672585,96486500,155101112,2282259236,166251696,-155101112,66793056,39851028,695470956,6951000]⟩,⟨[fg73r699,fg73r680,fg73r673,fg73r61,fg73r490,fg73r218,fg73r681,fg73r649,fg73r750,fg73r552,fg73r687,fg73r716,fg73r516,fg73r688],[1,13854308,393301632,570564809,38775278,451257545,388417081,-25574352,177263177,5566088,3320919,177263177,393301632,579250]⟩,⟨[fg73r699,fg73r803,fg73r750,fg73r139,fg73r712,fg73r680,fg73r681,fg73r34,fg73r516,fg73r683,fg73r493,fg73r561,fg73r690,fg73r737,fg73r654],[3,218763216,-44895477,192228336,6120199,41562924,11881227,443646631,44895477,1737750,192228336,16698264,9962757,38775278,19391112]⟩,⟨[fg73r699,fg73r493,fg73r737,fg73r500,fg73r750,fg73r447,fg73r139,fg73r678,fg73r218,fg73r129,fg73r477,fg73r564,fg73r704,fg73r771],[5,393301632,293589011,293589011,-293589011,69271540,393301632,348452847,289779565,686890643,27830440,16604595,2896250,68779056]⟩,⟨[fg73r699,fg73r516,fg73r680,fg73r750,fg73r34,fg73r681,fg73r752,fg73r545,fg73r737,fg73r218,fg73r552,fg73r555,fg73r677,fg73r643],[3,38775278,41562924,493014253,1063579062,378647979,177263177,38775278,38775278,35379840,16698264,9962757,1737750,76723056]⟩,⟨[fg73r699,fg73r750,fg73r34,fg73r739,fg73r752,fg73r500,fg73r681,fg73r680,fg73r712,fg73r737,fg73r552,fg73r555,fg73r677,fg73r643],[3,516600813,1222075612,15188718,189056457,35379840,378647979,41562924,26981998,38775278,16698264,9962757,1737750,76723056]⟩,⟨[fg73r699,fg73r750,fg73r545,fg73r61,fg73r89,fg73r681,fg73r680,fg73r218,fg73r490,fg73r552,fg73r555,fg73r716,fg73r677,fg73r643],[1,46162633,131100544,46162633,-131100544,126215993,13854308,57955913,38775278,5566088,3320919,46162633,579250,25574352]⟩,⟨[fg73r699,fg73r737,fg73r750,fg73r500,fg73r621,fg73r774,fg73r139,fg73r218,fg73r493,fg73r129,fg73r552,fg73r690,fg73r677,fg73r697],[5,293589011,-293589011,293589011,-69271540,68779056,393301632,289779565,393301632,686890643,27830440,16604595,2896250,-417724387]⟩,⟨[fg73r699,fg73r493,fg73r737,fg73r621,fg73r750,fg73r500,fg73r139,fg73r697,fg73r218,fg73r129,fg73r552,fg73r690,fg73r677,fg73r775],[5,393301632,293589011,-69271540,-293589011,293589011,393301632,-417724387,289779565,686890643,27830440,16604595,2896250,68779056]⟩,⟨[fg73r699,fg73r737,fg73r626,fg73r500,fg73r776,fg73r750,fg73r139,fg73r218,fg73r493,fg73r129,fg73r552,fg73r690,fg73r677,fg73r698],[15,880767033,69271540,880767033,206337168,-880767033,1179904896,869338695,1179904896,2060671929,83491320,49813785,8688750,-1183901621]⟩,⟨[fg73r699,fg73r698,fg73r493,fg73r34,fg73r516,fg73r750,fg73r660,fg73r139,fg73r680,fg73r212,fg73r737,fg73r561,fg73r690,fg73r677,fg73r662],[18,144729750,1141129618,2747562572,232651668,-232651668,1373781286,1141129618,249377544,97923184,232651668,100189584,59776542,10426500,110226473]⟩,⟨[fg73r699,fg73r779,fg73r626,fg73r500,fg73r750,fg73r698,fg73r516,fg73r61,fg73r490,fg73r561,fg73r690,fg73r716,fg73r677,fg73r662],[3,1179904896,13854308,173867739,531789531,1179105551,1006037157,1711694427,116325834,16698264,9962757,531789531,1737750,-76723056]⟩,⟨[fg73r699,fg73r737,fg73r750,fg73r500,fg73r545,fg73r783,fg73r139,fg73r218,fg73r493,fg73r129,fg73r552,fg73r690,fg73r677,fg73r680],[1,22035639,-22035639,22035639,45852704,10180551,51148704,57955913,51148704,27331639,5566088,3320919,579250,3673757]⟩,⟨[fg73r813,fg73r61,fg73r579,fg73r218,fg73r513,fg73r493,fg73r447,fg73r139,fg73r500,fg73r501,fg73r567,fg73r634,fg73r814,fg73r635],[1,594348,189636,565952,202356,86980,31497,86980,783984,51328,14206,8845,1876,253297]⟩,⟨[fg73r813,fg73r493,fg73r554,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r579,fg73r501,fg73r567,fg73r637,fg73r814,fg73r635],[1,154432,9672,514176,257088,31497,154432,565952,257088,51328,14206,8845,1876,388201]⟩,⟨[fg73r813,fg73r493,fg73r579,fg73r218,fg73r61,fg73r447,fg73r139,fg73r635,fg73r500,fg73r501,fg73r567,fg73r639,fg73r814,fg73r640],[1,154432,257088,565952,257088,31497,154432,388201,514176,51328,14206,8845,1876,16863]⟩,⟨[fg73r813,fg73r636,fg73r139,fg73r700,fg73r1,fg73r644,fg73r638,fg73r34,fg73r815,fg73r501,fg73r567,fg73r639,fg73r814,fg73r640],[1,334304,231648,231648,463296,94478,31497,205312,463296,51328,14206,8845,1876,94079]⟩,⟨[fg73r813,fg73r218,fg73r34,fg73r522,fg73r636,fg73r32,fg73r644,fg73r638,fg73r501,fg73r567,fg73r639,fg73r814,fg73r640],[1,463296,1131904,463296,102656,463296,94478,31497,51328,14206,8845,1876,94079]⟩,⟨[fg73r813,fg73r638,fg73r34,fg73r636,fg73r32,fg73r644,fg73r522,fg73r501,fg73r567,fg73r639,fg73r218,fg73r814,fg73r640],[1,31497,1131904,102656,463296,94478,463296,51328,14206,8845,463296,1876,94079]⟩,⟨[fg73r813,fg73r34,fg73r636,fg73r61,fg73r644,fg73r218,fg73r638,fg73r816,fg73r501,fg73r567,fg73r639,fg73r814,fg73r556],[1,1131904,102656,463296,94478,463296,31497,463296,51328,14206,8845,1876,21745]⟩,⟨[fg73r813,fg73r638,fg73r702,fg73r34,fg73r493,fg73r644,fg73r139,fg73r501,fg73r567,fg73r639,fg73r218,fg73r814,fg73r640],[1,31497,257088,514176,154432,94478,154432,51328,14206,8845,308864,1876,16863]⟩,⟨[fg73r813,fg73r638,fg73r34,fg73r218,fg73r702,fg73r497,fg73r644,fg73r139,fg73r493,fg73r567,fg73r639,fg73r123,fg73r814,fg73r640],[1,31497,514176,308864,257088,51328,94478,154432,154432,14206,8845,102656,1876,16863]⟩,⟨[fg73r813,fg73r218,fg73r638,fg73r516,fg73r817,fg73r644,fg73r702,fg73r61,fg73r501,fg73r567,fg73r639,fg73r814,fg73r556],[1,1595200,31497,1131904,463296,94478,102656,1595200,51328,14206,8845,1876,21745]⟩,⟨[fg73r813,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r501,fg73r638,fg73r61,fg73r567,fg73r641,fg73r814,fg73r642],[1,463296,1131904,1689678,8178,94478,51328,31497,1595200,14206,8845,1876,67544]⟩,⟨[fg73r813,fg73r522,fg73r516,fg73r218,fg73r636,fg73r587,fg73r638,fg73r61,fg73r501,fg73r567,fg73r637,fg73r814,fg73r643],[1,463296,1131904,1689678,8178,94478,31497,1595200,51328,14206,8845,1876,67544]⟩,⟨[fg73r813,fg73r498,fg73r121,fg73r1,fg73r525,fg73r644,fg73r139,fg73r493,fg73r501,fg73r645,fg73r818,fg73r638,fg73r296,fg73r646],[1,565952,721280,926592,-270176,94478,463296,463296,51328,14206,1876,31497,926592,8845]⟩,⟨[fg73r813,fg73r504,fg73r498,fg73r516,fg73r644,fg73r525,fg73r501,fg73r645,fg73r818,fg73r32,fg73r638,fg73r218,fg73r646],[1,463296,102656,1131904,94478,193120,51328,14206,1876,1595200,31497,1595200,8845]⟩,⟨[fg73r813,fg73r525,fg73r498,fg73r34,fg73r644,fg73r61,fg73r501,fg73r645,fg73r818,fg73r103,fg73r638,fg73r218,fg73r646],[1,193120,102656,1131904,94478,463296,51328,14206,1876,463296,31497,463296,8845]⟩,⟨[fg73r813,fg73r532,fg73r218,fg73r644,fg73r525,fg73r89,fg73r61,fg73r645,fg73r818,fg73r533,fg73r638,fg73r501,fg73r646],[1,102656,463296,94478,193120,1131904,463296,14206,1876,463296,31497,51328,8845]⟩,⟨[fg73r813,fg73r32,fg73r34,fg73r649,fg73r644,fg73r794,fg73r768,fg73r638,fg73r501,fg73r567,fg73r650,fg73r218,fg73r819],[1,463296,1131904,48280,94478,102656,463296,31497,51328,14206,8845,565952,1876]⟩]
private theorem fg73k27:WidePrice73.allOkay73 14 fg73c27=true:=by decide +kernel
@[reducible] private noncomputable def fg73c28:List FQ.C:=[⟨[fg73r813,fg73r194,fg73r648,fg73r139,fg73r34,fg73r644,fg73r497,fg73r218,fg73r638,fg73r567,fg73r650,fg73r493,fg73r649,fg73r819],[1,102656,257088,154432,514176,94478,51328,565952,31497,14206,8845,154432,9672,1876]⟩,⟨[fg73r813,fg73r638,fg73r673,fg73r644,fg73r139,fg73r34,fg73r649,fg73r501,fg73r567,fg73r650,fg73r493,fg73r218,fg73r819],[1,31497,257088,94478,154432,514176,9672,51328,14206,8845,154432,565952,1876]⟩,⟨[fg73r813,fg73r803,fg73r139,fg73r218,fg73r638,fg73r644,fg73r34,fg73r818,fg73r493,fg73r501,fg73r652,fg73r653,fg73r654],[1,257088,154432,308864,31497,94478,514176,1876,154432,51328,14206,8845,9672]⟩,⟨[fg73r813,fg73r689,fg73r493,fg73r500,fg73r644,fg73r139,fg73r638,fg73r818,fg73r61,fg73r218,fg73r501,fg73r652,fg73r653,fg73r654],[1,257088,154432,514176,94478,154432,31497,1876,514176,308864,51328,14206,8845,9672]⟩,⟨[fg73r813,fg73r655,fg73r218,fg73r500,fg73r61,fg73r644,fg73r656,fg73r638,fg73r545,fg73r501,fg73r567,fg73r637,fg73r814],[3,202632,1337216,1442560,1442560,1004714,180320,94491,488288,153984,42618,26535,5628]⟩,⟨[fg73r813,fg73r657,fg73r61,fg73r500,fg73r658,fg73r218,fg73r656,fg73r659,fg73r545,fg73r501,fg73r567,fg73r653,fg73r814],[3,202632,1442560,1442560,-94491,1337216,180320,1004714,488288,153984,42618,26535,5628]⟩,⟨[fg73r813,fg73r660,fg73r499,fg73r218,fg73r661,fg73r500,fg73r638,fg73r782,fg73r652,fg73r653,fg73r32,fg73r814,fg73r662],[1,102656,51328,463296,94478,1131904,31497,463296,14206,8845,1595200,1876,48280]⟩,⟨[fg73r813,fg73r661,fg73r779,fg73r139,fg73r497,fg73r490,fg73r218,fg73r638,fg73r493,fg73r652,fg73r653,fg73r531,fg73r814,fg73r662],[1,94478,257088,154432,51328,514176,308864,31497,154432,14206,8845,411520,1876,9672]⟩,⟨[fg73r813,fg73r661,fg73r218,fg73r820,fg73r662,fg73r34,fg73r638,fg73r61,fg73r501,fg73r652,fg73r653,fg73r814,fg73r660],[1,94478,463296,463296,48280,1131904,31497,463296,51328,14206,8845,1876,102656]⟩,⟨[fg73r813,fg73r34,fg73r660,fg73r661,fg73r218,fg73r782,fg73r638,fg73r501,fg73r652,fg73r653,fg73r32,fg73r814,fg73r662],[1,1131904,102656,94478,463296,463296,31497,51328,14206,8845,463296,1876,48280]⟩,⟨[fg73r813,fg73r664,fg73r661,fg73r61,fg73r500,fg73r218,fg73r656,fg73r638,fg73r545,fg73r501,fg73r567,fg73r653,fg73r814],[3,202632,1004714,1442560,1442560,1337216,180320,94491,488288,153984,42618,26535,5628]⟩]
private theorem fg73k28:WidePrice73.allOkay73 14 fg73c28=true:=by decide +kernel
@[reducible] private noncomputable def fg73c29:List FQ.C:=[⟨[fg73r578,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r447,fg73r494,fg73r218,fg73r121,fg73r501,fg73r822,fg73r720,fg73r823,fg73r582],[5,3206528432024735376,8995467580440446976,4497733790220223488,4133218569652982784,1033304642413245696,238100062642940465,4862249010787464192,7009254787481830400,729030441134481408,1884351674542871040,664527903381785586,267329359967089680,368776739031460110,4388530544490376688]⟩,⟨[fg73r578,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r447,fg73r494,fg73r218,fg73r121,fg73r501,fg73r722,fg73r824,fg73r582,fg73r599],[5,3206528432024735376,8995467580440446976,4497733790220223488,4133218569652982784,1033304642413245696,238100062642940465,4862249010787464192,7009254787481830400,729030441134481408,1884351674542871040,267329359967089680,1033304642413245696,4388530544490376688,368776739031460110]⟩,⟨[fg73r578,fg73r525,fg73r500,fg73r493,fg73r712,fg73r825,fg73r447,fg73r494,fg73r218,fg73r121,fg73r501,fg73r582,fg73r821,fg73r823,fg73r591],[5,3206528432024735376,8995467580440446976,4497733790220223488,4133218569652982784,664527903381785586,238100062642940465,4862249010787464192,7009254787481830400,729030441134481408,1884351674542871040,4388530544490376688,1033304642413245696,368776739031460110,267329359967089680]⟩,⟨[fg73r578,fg73r525,fg73r500,fg73r493,fg73r605,fg73r821,fg73r586,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r498,fg73r584,fg73r823,fg73r591],[1,286890804601328096,1444678634284470416,722339317142235208,311208582979396284,73755347806292022,137918523984193507,1149657243059302328,827022335966714916,295021391225168088,376870334908574208,131323503858355848,574828621529651164,47620012528588093,73755347806292022,53465871993417936]⟩,⟨[fg73r578,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r121,fg73r494,fg73r218,fg73r584,fg73r501,fg73r826,fg73r496,fg73r823,fg73r601],[5,3206528432024735376,8995467580440446976,4497733790220223488,4133218569652982784,1033304642413245696,729030441134481408,4862249010787464192,7009254787481830400,238100062642940465,1884351674542871040,267329359967089680,137460176519483454,231316562511976656,4626630607133317153]⟩,⟨[fg73r633,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r447,fg73r494,fg73r218,fg73r121,fg73r501,fg73r827,fg73r652,fg73r760,fg73r635],[5,197927712,436862592,263903616,199749888,49937472,44428765,237112704,240607360,37362816,67798080,49937472,18660375,10308735,250849931]⟩,⟨[fg73r633,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r447,fg73r494,fg73r218,fg73r121,fg73r501,fg73r683,fg73r828,fg73r635,fg73r829],[5,197927712,436862592,263903616,199749888,49937472,44428765,237112704,240607360,37362816,67798080,10308735,31277097,250849931,18660375]⟩,⟨[fg73r633,fg73r525,fg73r500,fg73r493,fg73r712,fg73r830,fg73r447,fg73r494,fg73r218,fg73r121,fg73r501,fg73r635,fg73r821,fg73r829,fg73r646],[5,197927712,436862592,263903616,199749888,31277097,44428765,237112704,240607360,37362816,67798080,250849931,49937472,18660375,10308735]⟩,⟨[fg73r633,fg73r525,fg73r500,fg73r493,fg73r605,fg73r821,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r498,fg73r635,fg73r829,fg73r646],[1,22904424,70691400,44440164,13821246,3732075,8885753,55763100,20239922,14928300,13559616,17665668,27881550,126631,3732075,2061747]⟩,⟨[fg73r633,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r121,fg73r494,fg73r218,fg73r638,fg73r501,fg73r831,fg73r498,fg73r829,fg73r766],[1,39398400,87185376,52687152,39669264,9917316,6911136,47516112,47653616,8885753,13559616,2061747,467856,3732075,58494312]⟩,⟨[fg73r633,fg73r12,fg73r661,fg73r738,fg73r729,fg73r662,fg73r740,fg73r218,fg73r832,fg73r638,fg73r501,fg73r652,fg73r653,fg73r34,fg73r833],[1,100203264,81692856,43983936,118392192,-16493976,6779808,24476960,13559616,8885753,13559616,3732075,2061747,297802656,13559616]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r447,fg73r494,fg73r218,fg73r490,fg73r501,fg73r827,fg73r760,fg73r787,fg73r834,fg73r635],[3,230101321856,-212940691340,1726211431168,455093147392,111668850438,295976961171,460202643712,489183415296,104380151040,290407159104,345979045114,13009863381,111668850438,345979045114,1043489709151]⟩,⟨[fg73r666,fg73r788,fg73r500,fg73r493,fg73r121,fg73r821,fg73r447,fg73r494,fg73r737,fg73r476,fg73r129,fg73r218,fg73r760,fg73r827,fg73r525,fg73r635],[5,186114750730,1203234681856,688600800128,287938890752,228823947776,493294935285,461905809152,915295791104,484011931840,1603896591232,815305692160,21683105635,228823947776,255296041836,1263214130033]⟩,⟨[fg73r666,fg73r525,fg73r500,fg73r493,fg73r605,fg73r821,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r683,fg73r835,fg73r635,fg73r498],[3,84842909828,653606093840,378993122440,67371442140,111668850438,295976961171,311310843128,385718069252,446675401752,290407159104,654831736008,13009863381,111668850438,106248930447,103465346044]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r121,fg73r821,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r683,fg73r828,fg73r635,fg73r737,fg73r670],[5,688600800128,255296041836,1203234681856,287938890752,228823947776,493294935285,461905809152,815305692160,484011931840,1603896591232,21683105635,228823947776,518755127113,915295791104,186114750730]⟩,⟨[fg73r666,fg73r500,fg73r788,fg73r121,fg73r821,fg73r447,fg73r494,fg73r737,fg73r476,fg73r129,fg73r683,fg73r218,fg73r635,fg73r828,fg73r525,fg73r493],[5,1203234681856,186114750730,287938890752,228823947776,493294935285,461905809152,915295791104,484011931840,1603896591232,21683105635,815305692160,1263214130033,228823947776,255296041836,688600800128]⟩,⟨[fg73r666,fg73r525,fg73r500,fg73r493,fg73r605,fg73r498,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r635,fg73r821,fg73r835,fg73r646],[3,84842909828,653606093840,378993122440,67371442140,103465346044,295976961171,311310843128,385718069252,446675401752,290407159104,654831736008,106248930447,111668850438,111668850438,13009863381]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r121,fg73r763,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r635,fg73r836,fg73r787,fg73r837,fg73r646],[5,688600800128,255296041836,1203234681856,287938890752,42709197046,493294935285,461905809152,815305692160,484011931840,1603896591232,518755127113,228823947776,186114750730,915295791104,21683105635]⟩,⟨[fg73r666,fg73r791,fg73r525,fg73r218,fg73r787,fg73r830,fg73r447,fg73r494,fg73r790,fg73r665,fg73r501,fg73r635,fg73r718,fg73r500,fg73r834,fg73r646],[1,230101321856,5720210172,886455322240,37222950146,438673219966,98658987057,230101321856,723394183808,17396691840,114199078208,1641217389429,37222950146,916998956544,438673219966,4336621127]⟩,⟨[fg73r666,fg73r500,fg73r788,fg73r121,fg73r737,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r635,fg73r821,fg73r493,fg73r830,fg73r525,fg73r646],[5,1203234681856,186114750730,287938890752,915295791104,493294935285,461905809152,815305692160,484011931840,1603896591232,1263214130033,228823947776,688600800128,228823947776,255296041836,21683105635]⟩,⟨[fg73r666,fg73r525,fg73r500,fg73r493,fg73r605,fg73r821,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r498,fg73r635,fg73r835,fg73r646],[3,84842909828,653606093840,378993122440,67371442140,111668850438,295976961171,311310843128,385718069252,446675401752,290407159104,654831736008,103465346044,106248930447,111668850438,13009863381]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r605,fg73r821,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r498,fg73r635,fg73r835,fg73r737,fg73r646],[3,378993122440,84842909828,653606093840,67371442140,111668850438,295976961171,311310843128,385718069252,290407159104,654831736008,103465346044,106248930447,111668850438,446675401752,13009863381]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r218,fg73r494,fg73r638,fg73r490,fg73r501,fg73r831,fg73r764,fg73r787,fg73r834,fg73r766],[3,230101321856,-212940691340,1726211431168,455093147392,418618305409,489183415296,460202643712,295976961171,104380151040,290407159104,13009863381,306949454971,111668850438,39029590143,111668850438]⟩,⟨[fg73r674,fg73r525,fg73r500,fg73r718,fg73r447,fg73r494,fg73r61,fg73r218,fg73r501,fg73r827,fg73r760,fg73r787,fg73r834,fg73r493,fg73r635],[3,-212940691340,1830591582208,111668850438,295976961171,355822492672,559473298432,489183415296,342597234624,345979045114,13009863381,111668850438,345979045114,230101321856,1043489709151]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r447,fg73r494,fg73r218,fg73r501,fg73r827,fg73r760,fg73r787,fg73r834,fg73r635],[3,230101321856,-212940691340,1830591582208,559473298432,111668850438,295976961171,355822492672,489183415296,342597234624,345979045114,13009863381,111668850438,345979045114,1043489709151]⟩,⟨[fg73r674,fg73r788,fg73r500,fg73r493,fg73r712,fg73r447,fg73r494,fg73r737,fg73r476,fg73r129,fg73r218,fg73r760,fg73r827,fg73r821,fg73r525,fg73r635],[5,186114750730,1203234681856,688600800128,287938890752,493294935285,287938890752,627356900352,570995391040,740079918976,815305692160,21683105635,228823947776,228823947776,255296041836,1263214130033]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r500,fg73r121,fg73r821,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r760,fg73r827,fg73r737,fg73r525,fg73r635],[5,688600800128,186114750730,1203234681856,287938890752,228823947776,493294935285,287938890752,815305692160,570995391040,1603896591232,21683105635,228823947776,915295791104,255296041836,1263214130033]⟩,⟨[fg73r674,fg73r525,fg73r500,fg73r493,fg73r605,fg73r821,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r683,fg73r835,fg73r635,fg73r498],[3,84842909828,653606093840,378993122440,67371442140,111668850438,295976961171,206930692088,385718069252,446675401752,342597234624,654831736008,13009863381,111668850438,106248930447,103465346044]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r121,fg73r821,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r683,fg73r828,fg73r635,fg73r737,fg73r670],[5,688600800128,255296041836,1203234681856,287938890752,228823947776,493294935285,287938890752,815305692160,570995391040,1603896591232,21683105635,228823947776,518755127113,915295791104,186114750730]⟩,⟨[fg73r674,fg73r500,fg73r498,fg73r605,fg73r821,fg73r447,fg73r494,fg73r835,fg73r737,fg73r476,fg73r129,fg73r683,fg73r218,fg73r635,fg73r525,fg73r493],[3,653606093840,103465346044,67371442140,111668850438,295976961171,206930692088,111668850438,446675401752,342597234624,654831736008,13009863381,385718069252,106248930447,84842909828,378993122440]⟩,⟨[fg73r674,fg73r493,fg73r500,fg73r121,fg73r821,fg73r447,fg73r494,fg73r788,fg73r476,fg73r129,fg73r683,fg73r635,fg73r828,fg73r737,fg73r525,fg73r218],[5,688600800128,1203234681856,287938890752,228823947776,493294935285,287938890752,186114750730,570995391040,1603896591232,21683105635,1263214130033,228823947776,915295791104,255296041836,815305692160]⟩,⟨[fg73r674,fg73r525,fg73r500,fg73r493,fg73r605,fg73r498,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r635,fg73r821,fg73r835,fg73r646],[3,84842909828,653606093840,378993122440,67371442140,103465346044,295976961171,206930692088,385718069252,446675401752,342597234624,654831736008,106248930447,111668850438,111668850438,13009863381]⟩]
private theorem fg73k29:WidePrice73.allOkay73 15 fg73c29=true:=by decide +kernel
@[reducible] private noncomputable def fg73c30:List FQ.C:=[⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r121,fg73r763,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r635,fg73r836,fg73r787,fg73r837,fg73r646],[5,688600800128,255296041836,1203234681856,287938890752,42709197046,493294935285,287938890752,815305692160,570995391040,1603896591232,518755127113,228823947776,186114750730,915295791104,21683105635]⟩,⟨[fg73r674,fg73r791,fg73r525,fg73r218,fg73r787,fg73r830,fg73r447,fg73r494,fg73r790,fg73r501,fg73r635,fg73r718,fg73r500,fg73r834,fg73r646],[1,230101321856,5720210172,886455322240,37222950146,438673219966,98658987057,195307938176,723394183808,114199078208,1641217389429,37222950146,916998956544,438673219966,4336621127]⟩,⟨[fg73r674,fg73r500,fg73r498,fg73r605,fg73r737,fg73r447,fg73r494,fg73r218,fg73r835,fg73r476,fg73r129,fg73r635,fg73r821,fg73r493,fg73r525,fg73r646],[3,653606093840,103465346044,67371442140,446675401752,295976961171,206930692088,385718069252,111668850438,342597234624,654831736008,106248930447,111668850438,378993122440,84842909828,13009863381]⟩,⟨[fg73r674,fg73r500,fg73r121,fg73r493,fg73r447,fg73r494,fg73r788,fg73r476,fg73r129,fg73r635,fg73r821,fg73r218,fg73r830,fg73r737,fg73r525,fg73r646],[5,1203234681856,287938890752,688600800128,493294935285,287938890752,186114750730,570995391040,1603896591232,1263214130033,228823947776,815305692160,228823947776,915295791104,255296041836,21683105635]⟩,⟨[fg73r674,fg73r525,fg73r500,fg73r493,fg73r605,fg73r821,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r498,fg73r635,fg73r835,fg73r646],[3,84842909828,653606093840,378993122440,67371442140,111668850438,295976961171,206930692088,385718069252,446675401752,342597234624,654831736008,103465346044,106248930447,111668850438,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r605,fg73r821,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r498,fg73r635,fg73r835,fg73r737,fg73r646],[3,378993122440,84842909828,653606093840,67371442140,111668850438,295976961171,206930692088,385718069252,342597234624,654831736008,103465346044,106248930447,111668850438,446675401752,13009863381]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r61,fg73r718,fg73r218,fg73r494,fg73r638,fg73r501,fg73r764,fg73r831,fg73r787,fg73r834,fg73r766],[3,230101321856,-212940691340,1830591582208,559473298432,418618305409,489183415296,355822492672,295976961171,342597234624,306949454971,13009863381,111668850438,39029590143,111668850438]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r218,fg73r34,fg73r714,fg73r494,fg73r500,fg73r501,fg73r525,fg73r764,fg73r831,fg73r834,fg73r718,fg73r661],[3,230101321856,111668850438,489183415296,559473298432,98658987057,355822492672,1271118283776,342597234624,-212940691340,418618305409,13009863381,39029590143,418618305409,-13009863381]⟩,⟨[fg73r674,fg73r493,fg73r788,fg73r500,fg73r714,fg73r494,fg73r61,fg73r218,fg73r501,fg73r525,fg73r764,fg73r831,fg73r834,fg73r718,fg73r661],[3,230101321856,111668850438,1830591582208,98658987057,355822492672,559473298432,489183415296,342597234624,-212940691340,418618305409,13009863381,39029590143,418618305409,-13009863381]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r827,fg73r561,fg73r798,fg73r678,fg73r683],[5,47136,17024,66688,12416,12685,66688,32640,49664,116352,12416,4790,2785,59053,420]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r683,fg73r828,fg73r798,fg73r678,fg73r839],[5,47136,17024,66688,12416,12685,66688,32640,49664,116352,420,7626,2785,59053,4790]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r763,fg73r447,fg73r139,fg73r516,fg73r837,fg73r129,fg73r683,fg73r840,fg73r798,fg73r678,fg73r799],[5,47136,17024,66688,7626,12685,66688,32640,49664,116352,420,12416,2785,59053,4790]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r635,fg73r447,fg73r139,fg73r516,fg73r129,fg73r683,fg73r838,fg73r798,fg73r827,fg73r737,fg73r678],[5,66688,47136,17024,4790,12685,66688,32640,116352,420,12416,2785,12416,49664,59053]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r682,fg73r683,fg73r798,fg73r827,fg73r678,fg73r838],[5,47136,17024,66688,12685,66688,32640,49664,116352,4790,420,2785,12416,59053,12416]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r838,fg73r447,fg73r139,fg73r516,fg73r129,fg73r682,fg73r683,fg73r798,fg73r827,fg73r737,fg73r678],[5,66688,47136,17024,12416,12685,66688,32640,116352,4790,420,2785,12416,49664,59053]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r670,fg73r477,fg73r683,fg73r678,fg73r827],[5,47136,17024,66688,12416,12685,66688,32640,49664,116352,2785,4790,420,59053,12416]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r670,fg73r828,fg73r683,fg73r678,fg73r839],[5,47136,17024,66688,12416,12685,66688,32640,49664,116352,2785,7626,420,59053,4790]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r763,fg73r447,fg73r139,fg73r516,fg73r837,fg73r129,fg73r670,fg73r840,fg73r683,fg73r678,fg73r799],[5,47136,17024,66688,7626,12685,66688,32640,49664,116352,2785,12416,420,59053,4790]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r682,fg73r670,fg73r683,fg73r828,fg73r678,fg73r838],[5,47136,17024,66688,12685,66688,32640,49664,116352,4790,2785,420,12416,59053,12416]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r500,fg73r838,fg73r447,fg73r139,fg73r516,fg73r129,fg73r682,fg73r670,fg73r683,fg73r828,fg73r737,fg73r678],[5,66688,47136,17024,12416,12685,66688,32640,116352,4790,2785,420,12416,49664,59053]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r635,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r683,fg73r838,fg73r678,fg73r827,fg73r684],[5,47136,17024,66688,4790,12685,66688,32640,49664,116352,420,12416,59053,12416,2785]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r635,fg73r447,fg73r139,fg73r516,fg73r737,fg73r129,fg73r683,fg73r838,fg73r678,fg73r828,fg73r684],[5,47136,17024,66688,4790,12685,66688,32640,49664,116352,420,12416,59053,12416,2785]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r763,fg73r447,fg73r139,fg73r516,fg73r837,fg73r129,fg73r683,fg73r840,fg73r799,fg73r678,fg73r684],[5,47136,17024,66688,7626,12685,66688,32640,49664,116352,420,12416,4790,59053,2785]⟩,⟨[fg73r675,fg73r493,fg73r525,fg73r61,fg73r797,fg73r516,fg73r139,fg73r680,fg73r490,fg73r841,fg73r605,fg73r799,fg73r530,fg73r842,fg73r843,fg73r844],[3,30080,8416,1905,2874,19584,30080,7611,15774,1671,31985,2874,1905,252,5013,14994]⟩,⟨[fg73r675,fg73r739,fg73r34,fg73r680,fg73r212,fg73r681,fg73r61,fg73r750,fg73r845,fg73r846,fg73r552,fg73r555,fg73r695,fg73r677,fg73r643],[1,15040,73216,2537,13056,35598,30080,15040,3264,3264,958,557,21568,84,4312]⟩,⟨[fg73r675,fg73r750,fg73r695,fg73r680,fg73r681,fg73r61,fg73r740,fg73r34,fg73r845,fg73r846,fg73r552,fg73r555,fg73r752,fg73r677,fg73r643],[9,270720,58752,22833,230142,138496,69248,728192,29376,29376,8622,5013,90240,756,38808]⟩,⟨[fg73r675,fg73r212,fg73r678,fg73r742,fg73r61,fg73r447,fg73r750,fg73r693,fg73r845,fg73r846,fg73r552,fg73r555,fg73r34,fg73r677,fg73r694],[1,13056,5001,6528,30080,2537,-6528,43136,3264,3264,958,557,73216,84,6472]⟩,⟨[fg73r675,fg73r750,fg73r516,fg73r742,fg73r693,fg73r447,fg73r694,fg73r34,fg73r845,fg73r846,fg73r552,fg73r555,fg73r61,fg73r677,fg73r678],[1,-6528,13056,6528,43136,2537,6472,60160,3264,3264,958,557,43136,84,5001]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r827,fg73r561,fg73r798,fg73r678,fg73r683],[20,1100464896,1174356044,1573206528,293589011,277086160,1573206528,1159118260,1174356044,2747562572,293589011,111321760,66418380,1393811388,11585000]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r683,fg73r828,fg73r798,fg73r678,fg73r839],[20,1100464896,1174356044,1573206528,293589011,277086160,1573206528,1159118260,1174356044,2747562572,11585000,182267251,66418380,1393811388,111321760]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r763,fg73r447,fg73r139,fg73r218,fg73r837,fg73r129,fg73r683,fg73r840,fg73r798,fg73r678,fg73r799],[20,1100464896,1174356044,1573206528,182267251,277086160,1573206528,1159118260,1174356044,2747562572,11585000,293589011,66418380,1393811388,111321760]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r635,fg73r447,fg73r139,fg73r218,fg73r129,fg73r683,fg73r838,fg73r798,fg73r827,fg73r737,fg73r678],[20,1573206528,1100464896,1174356044,111321760,277086160,1573206528,1159118260,2747562572,11585000,293589011,66418380,293589011,1174356044,1393811388]⟩]
private theorem fg73k30:WidePrice73.allOkay73 15 fg73c30=true:=by decide +kernel
@[reducible] private noncomputable def fg73c31:List FQ.C:=[⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r682,fg73r683,fg73r798,fg73r827,fg73r678,fg73r838],[20,1100464896,1174356044,1573206528,277086160,1573206528,1159118260,1174356044,2747562572,111321760,11585000,66418380,293589011,1393811388,293589011]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r838,fg73r447,fg73r139,fg73r218,fg73r129,fg73r682,fg73r683,fg73r798,fg73r827,fg73r737,fg73r678],[20,1573206528,1100464896,1174356044,293589011,277086160,1573206528,1159118260,2747562572,111321760,11585000,66418380,293589011,1174356044,1393811388]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r670,fg73r477,fg73r683,fg73r678,fg73r827],[20,1100464896,1174356044,1573206528,293589011,277086160,1573206528,1159118260,1174356044,2747562572,66418380,111321760,11585000,1393811388,293589011]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r670,fg73r828,fg73r683,fg73r678,fg73r839],[20,1100464896,1174356044,1573206528,293589011,277086160,1573206528,1159118260,1174356044,2747562572,66418380,182267251,11585000,1393811388,111321760]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r763,fg73r447,fg73r139,fg73r218,fg73r837,fg73r129,fg73r670,fg73r840,fg73r683,fg73r678,fg73r799],[20,1100464896,1174356044,1573206528,182267251,277086160,1573206528,1159118260,1174356044,2747562572,66418380,293589011,11585000,1393811388,111321760]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r682,fg73r670,fg73r683,fg73r828,fg73r678,fg73r838],[20,1100464896,1174356044,1573206528,277086160,1573206528,1159118260,1174356044,2747562572,111321760,66418380,11585000,293589011,1393811388,293589011]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r838,fg73r447,fg73r139,fg73r218,fg73r129,fg73r682,fg73r670,fg73r683,fg73r828,fg73r737,fg73r678],[20,1573206528,1100464896,1174356044,293589011,277086160,1573206528,1159118260,2747562572,111321760,66418380,11585000,293589011,1174356044,1393811388]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r635,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r683,fg73r838,fg73r678,fg73r827,fg73r684],[20,1100464896,1174356044,1573206528,111321760,277086160,1573206528,1159118260,1174356044,2747562572,11585000,293589011,1393811388,293589011,66418380]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r635,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r683,fg73r838,fg73r678,fg73r828,fg73r684],[20,1100464896,1174356044,1573206528,111321760,277086160,1573206528,1159118260,1174356044,2747562572,11585000,293589011,1393811388,293589011,66418380]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r763,fg73r447,fg73r139,fg73r218,fg73r837,fg73r129,fg73r683,fg73r840,fg73r799,fg73r678,fg73r684],[20,1100464896,1174356044,1573206528,182267251,277086160,1573206528,1159118260,1174356044,2747562572,11585000,293589011,111321760,1393811388,66418380]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r605,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r683,fg73r839,fg73r680,fg73r684],[3,92162834,66793056,199527529,182267251,16698264,31913931,199527529,173867739,66793056,84053334,1737750,16698264,9648993,9962757]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r838,fg73r447,fg73r139,fg73r218,fg73r129,fg73r682,fg73r683,fg73r830,fg73r737,fg73r678,fg73r684],[20,1573206528,1100464896,1174356044,293589011,277086160,1573206528,1159118260,2747562572,111321760,11585000,293589011,1174356044,1393811388,66418380]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r682,fg73r683,fg73r678,fg73r827,fg73r684],[20,1100464896,1174356044,1573206528,293589011,277086160,1573206528,1159118260,1174356044,2747562572,111321760,11585000,1393811388,293589011,66418380]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r682,fg73r683,fg73r678,fg73r828,fg73r684],[20,1100464896,1174356044,1573206528,293589011,277086160,1573206528,1159118260,1174356044,2747562572,111321760,11585000,1393811388,293589011,66418380]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r447,fg73r139,fg73r218,fg73r737,fg73r129,fg73r682,fg73r683,fg73r678,fg73r830,fg73r684],[20,1100464896,1174356044,1573206528,293589011,277086160,1573206528,1159118260,1174356044,2747562572,111321760,11585000,1393811388,293589011,66418380]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r838,fg73r447,fg73r139,fg73r218,fg73r129,fg73r605,fg73r683,fg73r839,fg73r737,fg73r680,fg73r684],[3,199527529,92162834,66793056,16698264,31913931,199527529,173867739,84053334,182267251,1737750,16698264,66793056,9648993,9962757]⟩,⟨[fg73r699,fg73r493,fg73r525,fg73r500,fg73r797,fg73r218,fg73r139,fg73r680,fg73r490,fg73r841,fg73r605,fg73r799,fg73r498,fg73r842,fg73r843,fg73r844],[3,177263177,47634130,93173070,16698264,162291357,177263177,41562924,116325834,9962757,188839559,16698264,11576382,1737750,29888271,84673959]⟩,⟨[fg73r699,fg73r680,fg73r712,fg73r752,fg73r681,fg73r218,fg73r740,fg73r34,fg73r845,fg73r846,fg73r552,fg73r555,fg73r750,fg73r677,fg73r643],[2,27708616,38775278,131100544,252431986,42974199,19387639,883541459,38775278,38775278,11132176,6641838,354526354,1158500,51148704]⟩,⟨[fg73r699,fg73r218,fg73r34,fg73r750,fg73r752,fg73r681,fg73r742,fg73r680,fg73r845,fg73r846,fg73r552,fg73r555,fg73r516,fg73r677,fg73r643],[1,11793280,354526354,216038455,84937911,126215993,38775278,13854308,19387639,19387639,5566088,3320919,77550556,579250,25574352]⟩,⟨[fg73r699,fg73r218,fg73r680,fg73r742,fg73r34,fg73r681,fg73r750,fg73r752,fg73r845,fg73r846,fg73r552,fg73r555,fg73r516,fg73r677,fg73r643],[1,11793280,13854308,38775278,354526354,126215993,216038455,84937911,19387639,19387639,5566088,3320919,77550556,579250,25574352]⟩,⟨[fg73r813,fg73r592,fg73r847,fg73r218,fg73r493,fg73r447,fg73r139,fg73r500,fg73r837,fg73r476,fg73r129,fg73r567,fg73r634,fg73r814,fg73r635],[5,44229,771264,2829760,1029248,157485,1029248,771264,771264,256640,1800512,71030,44225,9380,912653]⟩,⟨[fg73r813,fg73r493,fg73r554,fg73r218,fg73r500,fg73r447,fg73r139,fg73r837,fg73r847,fg73r476,fg73r129,fg73r567,fg73r637,fg73r814,fg73r635],[5,1029248,176904,2829760,771264,157485,1029248,771264,771264,256640,1800512,71030,44225,9380,912653]⟩,⟨[fg73r813,fg73r659,fg73r493,fg73r837,fg73r658,fg73r500,fg73r139,fg73r218,fg73r847,fg73r476,fg73r129,fg73r567,fg73r639,fg73r814,fg73r556],[5,-1070138,1029248,771264,-157485,771264,1029248,2829760,771264,256640,1800512,71030,44225,9380,44229]⟩,⟨[fg73r813,fg73r847,fg73r714,fg73r500,fg73r556,fg73r493,fg73r139,fg73r837,fg73r218,fg73r476,fg73r129,fg73r567,fg73r639,fg73r814,fg73r661],[5,771264,52495,771264,44229,1029248,1029248,771264,2829760,256640,1800512,71030,44225,9380,-1017643]⟩,⟨[fg73r813,fg73r837,fg73r556,fg73r218,fg73r783,fg73r847,fg73r139,fg73r493,fg73r500,fg73r476,fg73r129,fg73r567,fg73r639,fg73r814,fg73r785],[5,771264,44229,2829760,157485,771264,1029248,1029248,771264,256640,1800512,71030,44225,9380,912653]⟩,⟨[fg73r813,fg73r847,fg73r837,fg73r516,fg73r61,fg73r522,fg73r636,fg73r638,fg73r218,fg73r476,fg73r129,fg73r567,fg73r639,fg73r814,fg73r558],[1,47239,47239,1084665,1547961,510535,8178,31497,1642439,51328,39061,14206,8845,1876,94079]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r447,fg73r139,fg73r218,fg73r501,fg73r827,fg73r652,fg73r760,fg73r635,fg73r818],[1,154432,38688,514176,257088,128544,31497,154432,565952,51328,128544,14206,8845,388201,1876]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r447,fg73r139,fg73r218,fg73r501,fg73r818,fg73r828,fg73r760,fg73r635,fg73r829],[1,154432,38688,514176,257088,128544,31497,154432,565952,51328,1876,114338,8845,388201,14206]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r848,fg73r447,fg73r139,fg73r218,fg73r501,fg73r818,fg73r760,fg73r827,fg73r635,fg73r834],[1,154432,38688,514176,257088,14206,31497,154432,565952,51328,1876,8845,128544,388201,128544]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r834,fg73r447,fg73r139,fg73r61,fg73r218,fg73r501,fg73r645,fg73r818,fg73r760,fg73r827,fg73r493,fg73r635],[1,38688,514176,128544,31497,154432,257088,565952,51328,14206,1876,8845,128544,154432,388201]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r501,fg73r645,fg73r818,fg73r760,fg73r827,fg73r635,fg73r834],[1,154432,38688,514176,257088,31497,154432,565952,51328,14206,1876,8845,128544,388201,128544]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r447,fg73r139,fg73r218,fg73r501,fg73r683,fg73r496,fg73r818,fg73r635,fg73r827],[1,154432,38688,514176,257088,128544,31497,154432,565952,51328,8845,14206,1876,388201,128544]⟩]
private theorem fg73k31:WidePrice73.allOkay73 15 fg73c31=true:=by decide +kernel
@[reducible] private noncomputable def fg73c32:List FQ.C:=[⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r447,fg73r139,fg73r218,fg73r501,fg73r683,fg73r828,fg73r818,fg73r635,fg73r829],[1,154432,38688,514176,257088,128544,31497,154432,565952,51328,8845,114338,1876,388201,14206]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r830,fg73r447,fg73r139,fg73r218,fg73r501,fg73r683,fg73r834,fg73r818,fg73r635,fg73r829],[1,154432,38688,514176,257088,114338,31497,154432,565952,51328,8845,128544,1876,388201,14206]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r834,fg73r447,fg73r139,fg73r61,fg73r218,fg73r501,fg73r645,fg73r683,fg73r818,fg73r635,fg73r828],[1,154432,38688,514176,128544,31497,154432,257088,565952,51328,14206,8845,1876,388201,128544]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r501,fg73r645,fg73r683,fg73r818,fg73r828,fg73r635,fg73r834],[1,154432,38688,514176,257088,31497,154432,565952,51328,14206,8845,1876,128544,388201,128544]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r848,fg73r447,fg73r139,fg73r218,fg73r501,fg73r818,fg73r834,fg73r635,fg73r827,fg73r646],[1,154432,38688,514176,257088,14206,31497,154432,565952,51328,1876,128544,388201,128544,8845]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r848,fg73r447,fg73r139,fg73r218,fg73r501,fg73r818,fg73r834,fg73r635,fg73r828,fg73r646],[1,154432,38688,514176,257088,14206,31497,154432,565952,51328,1876,128544,388201,128544,8845]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r830,fg73r447,fg73r139,fg73r218,fg73r501,fg73r818,fg73r834,fg73r829,fg73r635,fg73r646],[1,154432,38688,514176,257088,114338,31497,154432,565952,51328,1876,128544,14206,388201,8845]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r447,fg73r139,fg73r218,fg73r501,fg73r645,fg73r818,fg73r830,fg73r635,fg73r834,fg73r646],[1,154432,38688,514176,257088,31497,154432,565952,51328,14206,1876,128544,388201,128544,8845]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r447,fg73r139,fg73r218,fg73r501,fg73r645,fg73r818,fg73r635,fg73r827,fg73r646],[1,154432,38688,514176,257088,128544,31497,154432,565952,51328,14206,1876,388201,128544,8845]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r447,fg73r139,fg73r218,fg73r501,fg73r645,fg73r818,fg73r635,fg73r828,fg73r646],[1,154432,38688,514176,257088,128544,31497,154432,565952,51328,14206,1876,388201,128544,8845]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r447,fg73r139,fg73r218,fg73r501,fg73r645,fg73r818,fg73r635,fg73r830,fg73r646],[1,154432,38688,514176,257088,128544,31497,154432,565952,51328,14206,1876,388201,128544,8845]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r644,fg73r139,fg73r218,fg73r501,fg73r645,fg73r818,fg73r849,fg73r638,fg73r646],[1,154432,38688,514176,257088,128544,94478,154432,565952,51328,14206,1876,128544,31497,8845]⟩,⟨[fg73r813,fg73r493,fg73r218,fg73r34,fg73r525,fg73r644,fg73r139,fg73r500,fg73r501,fg73r645,fg73r818,fg73r849,fg73r638,fg73r834,fg73r646],[1,154432,565952,257088,38688,94478,154432,257088,51328,14206,1876,128544,31497,128544,8845]⟩,⟨[fg73r813,fg73r493,fg73r500,fg73r525,fg73r644,fg73r139,fg73r61,fg73r218,fg73r501,fg73r645,fg73r818,fg73r849,fg73r638,fg73r834,fg73r646],[1,154432,514176,38688,94478,154432,257088,565952,51328,14206,1876,128544,31497,128544,8845]⟩,⟨[fg73r813,fg73r61,fg73r648,fg73r218,fg73r644,fg73r34,fg73r845,fg73r649,fg73r850,fg73r501,fg73r567,fg73r650,fg73r638,fg73r819],[1,463296,1029248,565952,1021070,1131904,463296,-67544,463296,51328,14206,8845,31497,1876]⟩,⟨[fg73r813,fg73r61,fg73r648,fg73r649,fg73r644,fg73r34,fg73r638,fg73r850,fg73r501,fg73r567,fg73r650,fg73r851,fg73r218,fg73r819],[1,463296,1029248,-67544,1021070,1131904,31497,463296,51328,14206,8845,463296,565952,1876]⟩,⟨[fg73r813,fg73r638,fg73r673,fg73r61,fg73r218,fg73r644,fg73r649,fg73r850,fg73r501,fg73r567,fg73r650,fg73r852,fg73r516,fg73r819],[1,31497,1029248,1595200,1697856,1021070,-67544,463296,51328,14206,8845,463296,1131904,1876]⟩,⟨[fg73r813,fg73r493,fg73r837,fg73r500,fg73r850,fg73r447,fg73r139,fg73r635,fg73r218,fg73r476,fg73r129,fg73r496,fg73r704,fg73r853,fg73r771],[5,1029248,771264,771264,-771264,157485,1029248,912653,2829760,256640,1800512,71030,44225,9380,176904]⟩,⟨[fg73r813,fg73r837,fg73r500,fg73r545,fg73r218,fg73r644,fg73r854,fg73r638,fg73r850,fg73r497,fg73r34,fg73r567,fg73r773,fg73r814,fg73r643],[3,102656,102656,102656,1234560,1004714,463296,94491,1287232,153984,2779776,42618,26535,5628,202632]⟩,⟨[fg73r813,fg73r850,fg73r34,fg73r855,fg73r854,fg73r500,fg73r644,fg73r638,fg73r218,fg73r501,fg73r567,fg73r773,fg73r814,fg73r643],[3,1389888,3241728,153984,514624,153984,1004714,94491,1183232,153984,42618,26535,5628,202632]⟩,⟨[fg73r813,fg73r850,fg73r545,fg73r61,fg73r89,fg73r644,fg73r638,fg73r218,fg73r501,fg73r567,fg73r773,fg73r852,fg73r814,fg73r643],[3,360640,1029248,360640,-721280,1004714,94491,1697856,153984,42618,26535,360640,5628,202632]⟩,⟨[fg73r813,fg73r638,fg73r855,fg73r854,fg73r644,fg73r218,fg73r740,fg73r34,fg73r501,fg73r567,fg73r773,fg73r850,fg73r814,fg73r643],[3,94491,153984,514624,1004714,1414208,76992,3472704,153984,42618,26535,1389888,5628,202632]⟩,⟨[fg73r813,fg73r218,fg73r741,fg73r850,fg73r854,fg73r644,fg73r856,fg73r638,fg73r501,fg73r567,fg73r773,fg73r516,fg73r814,fg73r643],[3,410624,926592,1697856,668608,1004714,307968,94491,153984,42618,26535,2469120,5628,202632]⟩,⟨[fg73r813,fg73r218,fg73r638,fg73r856,fg73r741,fg73r644,fg73r850,fg73r854,fg73r501,fg73r567,fg73r773,fg73r516,fg73r814,fg73r643],[3,410624,94491,307968,926592,1004714,1697856,668608,153984,42618,26535,2469120,5628,202632]⟩,⟨[fg73r813,fg73r837,fg73r850,fg73r500,fg73r658,fg73r774,fg73r139,fg73r218,fg73r493,fg73r476,fg73r129,fg73r567,fg73r653,fg73r814,fg73r659],[5,771264,-771264,771264,-157485,176904,1029248,2829760,1029248,256640,1800512,71030,44225,9380,-1070138]⟩,⟨[fg73r813,fg73r493,fg73r837,fg73r658,fg73r850,fg73r500,fg73r139,fg73r659,fg73r218,fg73r476,fg73r129,fg73r567,fg73r653,fg73r814,fg73r775],[5,1029248,771264,-157485,-771264,771264,1029248,-1070138,2829760,256640,1800512,71030,44225,9380,176904]⟩,⟨[fg73r813,fg73r837,fg73r714,fg73r500,fg73r776,fg73r850,fg73r139,fg73r218,fg73r493,fg73r476,fg73r129,fg73r567,fg73r653,fg73r814,fg73r661],[5,771264,52495,771264,176904,-771264,1029248,2829760,1029248,256640,1800512,71030,44225,9380,-1017643]⟩,⟨[fg73r813,fg73r499,fg73r850,fg73r34,fg73r660,fg73r661,fg73r139,fg73r61,fg73r638,fg73r493,fg73r652,fg73r653,fg73r851,fg73r814,fg73r662],[5,256640,926592,3806336,2829760,2325574,463296,926592,157485,463296,71030,44225,926592,9380,-106072]⟩,⟨[fg73r813,fg73r516,fg73r638,fg73r837,fg73r855,fg73r660,fg73r850,fg73r139,fg73r493,fg73r777,fg73r476,fg73r34,fg73r652,fg73r653,fg73r814,fg73r662],[6,283434,188982,205312,78122,3679146,-283434,1021070,1021070,2609008,307968,2218398,85236,53070,11256,105271]⟩,⟨[fg73r813,fg73r660,fg73r661,fg73r61,fg73r501,fg73r850,fg73r638,fg73r778,fg73r34,fg73r652,fg73r653,fg73r851,fg73r814,fg73r662],[1,565952,1021070,463296,51328,463296,31497,463296,1131904,14206,8845,463296,1876,-67544]⟩,⟨[fg73r813,fg73r857,fg73r661,fg73r858,fg73r500,fg73r850,fg73r638,fg73r34,fg73r501,fg73r652,fg73r653,fg73r516,fg73r814,fg73r662],[3,1029248,1004714,668608,307968,360640,94491,1697856,153984,42618,26535,360640,5628,-202632]⟩,⟨[fg73r813,fg73r218,fg73r850,fg73r820,fg73r714,fg73r858,fg73r34,fg73r638,fg73r501,fg73r652,fg73r653,fg73r61,fg73r814,fg73r662],[1,565952,-51328,514624,8178,51328,1131904,6963,51328,14206,8845,463296,1876,61112]⟩]
private theorem fg73k32:WidePrice73.allOkay73 15 fg73c32=true:=by decide +kernel
@[reducible] private noncomputable def fg73c33:List FQ.C:=[⟨[fg73r813,fg73r779,fg73r714,fg73r500,fg73r850,fg73r661,fg73r516,fg73r61,fg73r501,fg73r652,fg73r653,fg73r852,fg73r814,fg73r662],[1,1029248,10499,668608,463296,1031569,463296,1595200,51328,14206,8845,463296,1876,-67544]⟩,⟨[fg73r813,fg73r837,fg73r850,fg73r500,fg73r545,fg73r783,fg73r139,fg73r218,fg73r493,fg73r476,fg73r129,fg73r567,fg73r653,fg73r814,fg73r638],[1,59904,-59904,59904,117936,25330,135088,565952,135088,51328,77056,14206,8845,1876,6167]⟩]
private theorem fg73k33:WidePrice73.allOkay73 15 fg73c33=true:=by decide +kernel
@[reducible] private noncomputable def fg73c34:List FQ.C:=[⟨[fg73r666,fg73r525,fg73r500,fg73r493,fg73r121,fg73r821,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r859,fg73r760,fg73r835,fg73r860,fg73r635],[5,255296041836,1203234681856,688600800128,287938890752,186114750730,493294935285,461905809152,815305692160,915295791104,484011931840,1603896591232,42709197046,21683105635,186114750730,42709197046,518755127113]⟩,⟨[fg73r666,fg73r493,fg73r525,fg73r500,fg73r718,fg73r861,fg73r447,fg73r494,fg73r61,fg73r218,fg73r476,fg73r129,fg73r760,fg73r859,fg73r837,fg73r787,fg73r635],[5,614154899836,106404241252,1436417093148,186114750730,172989522557,493294935285,536351709444,9844710416,815305692160,484011931840,933883488604,21683105635,172989522557,691958090228,186114750730,816538728281]⟩,⟨[fg73r666,fg73r525,fg73r500,fg73r493,fg73r121,fg73r821,fg73r737,fg73r494,fg73r218,fg73r638,fg73r476,fg73r129,fg73r862,fg73r496,fg73r835,fg73r860,fg73r766],[5,255296041836,1203234681856,688600800128,287938890752,163774630871,915295791104,461905809152,815305692160,493294935285,484011931840,1603896591232,21683105635,22340119859,163774630871,65049316905,1012050062398]⟩,⟨[fg73r666,fg73r638,fg73r525,fg73r500,fg73r718,fg73r605,fg73r861,fg73r493,fg73r494,fg73r218,fg73r476,fg73r129,fg73r765,fg73r498,fg73r837,fg73r863,fg73r766],[3,295976961171,84842909828,731665274126,39029590143,28341851997,111668850438,378993122440,311310843128,424747659395,290407159104,654831736008,13009863381,64435755901,446675401752,111668850438,558344252190]⟩,⟨[fg73r666,fg73r638,fg73r525,fg73r500,fg73r718,fg73r121,fg73r861,fg73r493,fg73r494,fg73r218,fg73r476,fg73r129,fg73r863,fg73r862,fg73r837,fg73r787,fg73r766],[7,690612909399,321670266796,1738144842260,44680239718,331626063504,306949454971,946169024292,664540228700,1141427969024,677616704576,2084606364740,215880411304,30356347889,1227797819884,44680239718,1488358470906]⟩,⟨[fg73r674,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r447,fg73r494,fg73r218,fg73r737,fg73r476,fg73r129,fg73r859,fg73r760,fg73r835,fg73r860,fg73r635],[5,255296041836,1203234681856,688600800128,287938890752,186114750730,493294935285,287938890752,815305692160,627356900352,570995391040,740079918976,42709197046,21683105635,186114750730,42709197046,518755127113]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r718,fg73r447,fg73r494,fg73r61,fg73r218,fg73r476,fg73r129,fg73r760,fg73r827,fg73r787,fg73r864,fg73r865,fg73r635],[5,614154899836,106404241252,1436417093148,186114750730,493294935285,362384791044,9844710416,815305692160,570995391040,933883488604,21683105635,172989522557,186114750730,691958090228,172989522557,816538728281]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r718,fg73r121,fg73r861,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r863,fg73r760,fg73r764,fg73r837,fg73r635],[3,378993122440,84842909828,824442882024,85418394092,36093903904,111668850438,295976961171,206930692088,489183415296,342597234624,654831736008,111668850438,13009863381,85418394092,446675401752,106248930447]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r718,fg73r861,fg73r447,fg73r494,fg73r61,fg73r218,fg73r476,fg73r129,fg73r760,fg73r859,fg73r787,fg73r837,fg73r635],[5,614154899836,106404241252,1436417093148,186114750730,172989522557,493294935285,362384791044,9844710416,815305692160,570995391040,933883488604,21683105635,172989522557,186114750730,691958090228,816538728281]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r718,fg73r121,fg73r861,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r683,fg73r635,fg73r863,fg73r837,fg73r764],[3,378993122440,84842909828,824442882024,85418394092,36093903904,111668850438,295976961171,206930692088,489183415296,342597234624,654831736008,13009863381,106248930447,111668850438,446675401752,85418394092]⟩,⟨[fg73r674,fg73r493,fg73r525,fg73r500,fg73r718,fg73r121,fg73r764,fg73r447,fg73r494,fg73r218,fg73r476,fg73r129,fg73r635,fg73r861,fg73r863,fg73r837,fg73r646],[3,378993122440,84842909828,824442882024,85418394092,36093903904,85418394092,295976961171,206930692088,489183415296,342597234624,654831736008,106248930447,111668850438,111668850438,446675401752,13009863381]⟩,⟨[fg73r674,fg73r525,fg73r500,fg73r493,fg73r712,fg73r821,fg73r737,fg73r494,fg73r218,fg73r638,fg73r476,fg73r129,fg73r862,fg73r496,fg73r835,fg73r860,fg73r766],[5,255296041836,1203234681856,688600800128,287938890752,163774630871,627356900352,287938890752,815305692160,493294935285,570995391040,740079918976,21683105635,22340119859,163774630871,65049316905,1012050062398]⟩,⟨[fg73r674,fg73r638,fg73r525,fg73r500,fg73r718,fg73r605,fg73r861,fg73r493,fg73r494,fg73r218,fg73r476,fg73r129,fg73r765,fg73r498,fg73r837,fg73r863,fg73r766],[3,295976961171,84842909828,731665274126,39029590143,28341851997,111668850438,378993122440,206930692088,424747659395,342597234624,654831736008,13009863381,64435755901,446675401752,111668850438,558344252190]⟩,⟨[fg73r674,fg73r638,fg73r525,fg73r500,fg73r605,fg73r821,fg73r493,fg73r494,fg73r218,fg73r476,fg73r129,fg73r862,fg73r498,fg73r835,fg73r737,fg73r866,fg73r766],[3,295976961171,84842909828,731665274126,28341851997,111668850438,378993122440,206930692088,424747659395,342597234624,654831736008,13009863381,64435755901,111668850438,446675401752,39029590143,558344252190]⟩,⟨[fg73r674,fg73r638,fg73r525,fg73r500,fg73r718,fg73r121,fg73r861,fg73r493,fg73r494,fg73r218,fg73r476,fg73r129,fg73r863,fg73r862,fg73r787,fg73r837,fg73r766],[7,690612909399,321670266796,1738144842260,44680239718,331626063504,306949454971,946169024292,420986542940,1141427969024,799393547456,2084606364740,215880411304,30356347889,44680239718,1227797819884,1488358470906]⟩,⟨[fg73r675,fg73r525,fg73r500,fg73r493,fg73r838,fg73r737,fg73r139,fg73r516,fg73r680,fg73r129,fg73r867,fg73r561,fg73r839,fg73r868,fg73r869,fg73r844],[5,47136,17024,66688,4061,49664,66688,32640,12685,116352,2785,729,4061,420,8355,71738]⟩,⟨[fg73r675,fg73r680,fg73r525,fg73r500,fg73r797,fg73r870,fg73r493,fg73r139,fg73r61,fg73r516,fg73r129,fg73r871,fg73r605,fg73r872,fg73r837,fg73r873,fg73r844],[1,2537,5360,3988,1671,958,11304,11304,3342,6528,4968,557,6826,958,3832,84,8830]⟩,⟨[fg73r675,fg73r680,fg73r525,fg73r500,fg73r797,fg73r870,fg73r493,fg73r139,fg73r61,fg73r516,fg73r129,fg73r799,fg73r867,fg73r837,fg73r842,fg73r872,fg73r844],[7,17759,64824,27916,1458,16945,92780,92780,2916,45696,157644,1458,3899,67780,588,5248,102766]⟩,⟨[fg73r675,fg73r218,fg73r832,fg73r750,fg73r752,fg73r681,fg73r810,fg73r680,fg73r833,fg73r874,fg73r875,fg73r552,fg73r555,fg73r516,fg73r677,fg73r643],[1,32256,3264,100032,34432,67854,69952,2537,3264,3264,3264,958,557,73216,84,21800]⟩,⟨[fg73r675,fg73r218,fg73r680,fg73r810,fg73r752,fg73r681,fg73r750,fg73r832,fg73r833,fg73r874,fg73r875,fg73r552,fg73r555,fg73r516,fg73r677,fg73r643],[1,32256,2537,69952,34432,67854,100032,3264,3264,3264,3264,958,557,73216,84,21800]⟩,⟨[fg73r699,fg73r525,fg73r500,fg73r493,fg73r838,fg73r737,fg73r139,fg73r218,fg73r680,fg73r129,fg73r867,fg73r561,fg73r839,fg73r868,fg73r869,fg73r844],[20,1100464896,1174356044,1573206528,94333871,1174356044,1573206528,1159118260,277086160,2747562572,66418380,16987889,94333871,11585000,199255140,1670897548]⟩,⟨[fg73r699,fg73r680,fg73r525,fg73r500,fg73r797,fg73r870,fg73r493,fg73r139,fg73r61,fg73r218,fg73r129,fg73r871,fg73r605,fg73r872,fg73r837,fg73r873,fg73r844],[3,41562924,92162834,186346140,29888271,16698264,199527529,199527529,59776542,173867739,84053334,9962757,122490709,16698264,66793056,1737750,151467015]⟩,⟨[fg73r699,fg73r680,fg73r525,fg73r500,fg73r797,fg73r870,fg73r493,fg73r139,fg73r61,fg73r218,fg73r129,fg73r799,fg73r867,fg73r837,fg73r842,fg73r872,fg73r844],[14,193960312,756735116,869615320,16987889,200415941,1094449414,1094449414,33975778,811382782,1862137400,16987889,46492866,801663764,8109500,60937343,1196808906]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r859,fg73r652,fg73r760,fg73r635,fg73r818],[5,707616,771264,1029248,192816,157485,1029248,2829760,771264,256640,1800512,192816,71030,44225,912653,9380]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r818,fg73r876,fg73r760,fg73r635,fg73r877],[5,707616,771264,1029248,192816,157485,1029248,2829760,771264,256640,1800512,9380,121786,44225,912653,71030]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r830,fg73r447,fg73r139,fg73r218,fg73r864,fg73r476,fg73r129,fg73r818,fg73r865,fg73r760,fg73r635,fg73r829],[5,707616,771264,1029248,121786,157485,1029248,2829760,771264,256640,1800512,9380,192816,44225,912653,71030]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r848,fg73r447,fg73r139,fg73r218,fg73r476,fg73r129,fg73r818,fg73r861,fg73r760,fg73r859,fg73r837,fg73r635],[5,1029248,707616,771264,71030,157485,1029248,2829760,256640,1800512,9380,192816,44225,192816,771264,912653]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r645,fg73r818,fg73r760,fg73r859,fg73r635,fg73r861],[5,707616,771264,1029248,157485,1029248,2829760,771264,256640,1800512,71030,9380,44225,192816,912653,192816]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r861,fg73r447,fg73r139,fg73r218,fg73r476,fg73r129,fg73r645,fg73r818,fg73r760,fg73r859,fg73r837,fg73r635],[5,1029248,707616,771264,192816,157485,1029248,2829760,256640,1800512,71030,9380,44225,192816,771264,912653]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r683,fg73r496,fg73r818,fg73r635,fg73r859],[5,707616,771264,1029248,192816,157485,1029248,2829760,771264,256640,1800512,44225,71030,9380,912653,192816]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r683,fg73r876,fg73r818,fg73r635,fg73r877],[5,707616,771264,1029248,192816,157485,1029248,2829760,771264,256640,1800512,44225,121786,9380,912653,71030]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r830,fg73r447,fg73r139,fg73r218,fg73r864,fg73r476,fg73r129,fg73r683,fg73r865,fg73r818,fg73r635,fg73r829],[5,707616,771264,1029248,121786,157485,1029248,2829760,771264,256640,1800512,44225,192816,9380,912653,71030]⟩]
private theorem fg73k34:WidePrice73.allOkay73 16 fg73c34=true:=by decide +kernel
@[reducible] private noncomputable def fg73c35:List FQ.C:=[⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r645,fg73r683,fg73r818,fg73r876,fg73r635,fg73r861],[5,707616,771264,1029248,157485,1029248,2829760,771264,256640,1800512,71030,44225,9380,192816,912653,192816]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r861,fg73r447,fg73r139,fg73r218,fg73r476,fg73r129,fg73r645,fg73r683,fg73r818,fg73r876,fg73r837,fg73r635],[5,1029248,707616,771264,192816,157485,1029248,2829760,256640,1800512,71030,44225,9380,192816,771264,912653]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r848,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r818,fg73r861,fg73r635,fg73r859,fg73r646],[5,707616,771264,1029248,71030,157485,1029248,2829760,771264,256640,1800512,9380,192816,912653,192816,44225]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r848,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r818,fg73r861,fg73r635,fg73r876,fg73r646],[5,707616,771264,1029248,71030,157485,1029248,2829760,771264,256640,1800512,9380,192816,912653,192816,44225]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r830,fg73r447,fg73r139,fg73r218,fg73r864,fg73r476,fg73r129,fg73r818,fg73r865,fg73r829,fg73r635,fg73r646],[5,707616,771264,1029248,121786,157485,1029248,2829760,771264,256640,1800512,9380,192816,71030,912653,44225]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r605,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r818,fg73r877,fg73r638,fg73r646],[3,229712,170472,520120,487144,42618,57510,520120,1697856,170472,153984,203448,5628,42618,36981,26535]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r861,fg73r447,fg73r139,fg73r218,fg73r476,fg73r129,fg73r645,fg73r818,fg73r878,fg73r837,fg73r635,fg73r646],[5,1029248,707616,771264,192816,157485,1029248,2829760,256640,1800512,71030,9380,192816,771264,912653,44225]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r645,fg73r818,fg73r635,fg73r859,fg73r646],[5,707616,771264,1029248,192816,157485,1029248,2829760,771264,256640,1800512,71030,9380,912653,192816,44225]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r645,fg73r818,fg73r635,fg73r876,fg73r646],[5,707616,771264,1029248,192816,157485,1029248,2829760,771264,256640,1800512,71030,9380,912653,192816,44225]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r447,fg73r139,fg73r218,fg73r837,fg73r476,fg73r129,fg73r645,fg73r818,fg73r635,fg73r878,fg73r646],[5,707616,771264,1029248,192816,157485,1029248,2829760,771264,256640,1800512,71030,9380,912653,192816,44225]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r861,fg73r447,fg73r139,fg73r218,fg73r476,fg73r129,fg73r605,fg73r818,fg73r877,fg73r837,fg73r638,fg73r646],[3,520120,229712,170472,42618,57510,520120,1697856,153984,203448,487144,5628,42618,170472,36981,26535]⟩,⟨[fg73r813,fg73r493,fg73r525,fg73r500,fg73r61,fg73r834,fg73r218,fg73r139,fg73r638,fg73r501,fg73r862,fg73r605,fg73r829,fg73r879,fg73r866,fg73r766],[1,154432,38688,162964,81482,14206,565952,154432,31497,51328,8845,175606,14206,1876,26535,68486]⟩,⟨[fg73r813,fg73r880,fg73r499,fg73r881,fg73r850,fg73r660,fg73r661,fg73r139,fg73r61,fg73r34,fg73r493,fg73r652,fg73r653,fg73r638,fg73r814,fg73r662],[5,926592,256640,926592,926592,2829760,2325574,463296,926592,3806336,463296,71030,44225,157485,9380,-106072]⟩,⟨[fg73r813,fg73r820,fg73r499,fg73r218,fg73r850,fg73r61,fg73r714,fg73r34,fg73r638,fg73r882,fg73r883,fg73r652,fg73r653,fg73r814,fg73r662],[1,514624,51328,565952,-51328,463296,8178,1131904,6963,51328,51328,14206,8845,1876,61112]⟩]
private theorem fg73k35:WidePrice73.allOkay73 16 fg73c35=true:=by decide +kernel
@[reducible] private noncomputable def fg73c36:List FQ.C:=[⟨[fg73r674,fg73r638,fg73r525,fg73r500,fg73r718,fg73r121,fg73r861,fg73r493,fg73r494,fg73r218,fg73r476,fg73r129,fg73r863,fg73r884,fg73r885,fg73r837,fg73r787,fg73r766],[7,690612909399,321670266796,1738144842260,44680239718,331626063504,215880411304,946169024292,420986542940,1141427969024,799393547456,2084606364740,215880411304,30356347889,91069043667,1227797819884,44680239718,1488358470906]⟩,⟨[fg73r813,fg73r525,fg73r500,fg73r493,fg73r861,fg73r837,fg73r139,fg73r218,fg73r638,fg73r476,fg73r129,fg73r884,fg73r652,fg73r877,fg73r886,fg73r885,fg73r766],[5,707616,771264,1029248,60141,771264,1029248,2829760,157485,256640,1800512,44225,10889,60141,9380,132675,1070138]⟩,⟨[fg73r813,fg73r638,fg73r525,fg73r500,fg73r834,fg73r887,fg73r493,fg73r139,fg73r61,fg73r218,fg73r476,fg73r129,fg73r831,fg73r605,fg73r888,fg73r864,fg73r889,fg73r766],[3,94491,229712,488892,79605,42618,520120,520120,159210,1697856,153984,203448,26535,327934,42618,170472,5628,375930]⟩,⟨[fg73r813,fg73r638,fg73r525,fg73r500,fg73r834,fg73r887,fg73r493,fg73r139,fg73r61,fg73r218,fg73r476,fg73r129,fg73r829,fg73r884,fg73r864,fg73r879,fg73r888,fg73r766],[7,220479,973240,1140748,21778,263409,1432236,1432236,43556,3961664,359296,2442316,21778,61915,1053636,13132,77664,1533038]⟩]
private theorem fg73k36:WidePrice73.allOkay73 17 fg73c36=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p1024x338:Rules53 .g 1024 ⟨1871996560201537536,0,-5251474460037371904,1157787829683142320,1467949400335543632,-2625737230018685952,-714208730518395216,0,47620012528588093,1223886272522319872,0,376870334908574208,-775581318963117776,0,73755347806292022,0,53465871993417936⟩:=by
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
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 0 ζ h.so h.q.hc h.bi h.q.hv.1 ezr d1x0 z0x0 z0x1 z0x3 ez d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 1 ζ z0x0 ez re ezr h.q.hc h.bi h.so un z0x1 z0x3 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 2 ζ h.q.hv.2 re h.q.hc h.so h.q.hv.1 z0x0 ut z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 3 ζ z0x0 d2x0 ezr h.q.hc h.bi d3x0 d1x0 h.pay.pole.1 re z0x1 z0x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 0 ζ d0x1 z0x0 d4x0 d2x0 h.q.hc h.bi ay ez ut z0x1 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 4 ζ d1x0 d5x0 z0x0 h.q.hc h.bi d2x0 d3x0 ut z0x1 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 1 ζ z0x0 erz d5x0 h.q.hc h.bi ez h.q.hv.1 ut z0x1 z0x3 h.oddLimit d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 0 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi ut z0x1 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 1 ζ h.so d0x1 ez z0x0 h.q.hc h.bi h.q.hi d0x2 h.pay.pole.1 ut z0x1 z0x3 ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ d0x2 ez z0x0 ut h.q.hc h.bi h.q.hi h.q.he.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ d0x2 ez z0x0 ut h.q.hc h.bi h.q.hi h.q.he.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 3 ζ d0x2 ez z0x0 h.q.hc h.bi erz h.q.he.1 ut z0x1 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 4 ζ d0x2 ez z0x0 h.q.hc h.bi h.so h.q.he.1 erz ut z0x1 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 5 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 6 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 7 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 8 ζ h.q.hv.1 ez kwz h.q.hc h.bi kz ut h.q.hL z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 5 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.bi h.q.hv.2 ut h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 2 ζ h.q.hK d0x0 h.q.he.2 h.so h.q.ha h.q.hc h.bi h.q.hv.2 h.q.hv.1 ut h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 6 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 d0x0 ut h.q.hL z0x1 hg
   ·rcases splitGap53 h.q.hp (by decide) (562) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f9 fg73k10 0 h.q.hv.1 z0x0 h.q.he.2 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d1x0 hg)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 7 ζ cm z0x0 ie ut d1x0 d3x0 h.bi h.so d2x0 h.q.hL z0x1 h.q.he.2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 3 ζ h.q.hv.1 z0x0 d3x1 h.q.ha d0x0 h.q.he.2 h.bi h.so h.q.hv.2 ut h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 4 ζ d3x1 h.q.hv.2 h.so h.q.ha d0x0 z0x0 h.bi h.q.he.2 h.q.hv.1 ut h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 5 ζ z0x0 h.q.hv.2 h.so h.q.ha d3x1 d0x0 h.bi h.q.he.2 h.q.hv.1 ut h.q.hL z0x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (563) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k6 0 hg z0x0 d3x0 d2x3 h.q.he.2 d0x0 d2x1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 6 ζ cm z0x0 h.q.hv.2 d2x1 h.q.hi h.so h.bi h.q.he.2 d0x0 ut h.q.hL z0x1 d3x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 0 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ h.so ie h.q.he.2 her gr h.bi cm h.q.hi ut d0x1 z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 10 ζ hw ie h.q.he.2 her gr h.bi ut cm h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 11 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hL z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 0 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut wax0 wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 7 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 ut wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 1 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut wax3 wax0 hg wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 8 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 ut wax3 wax0 hg wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 2 ζ hk h.q.hv.2 h.so h.q.ha wax0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut hg d0x0 lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 9 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.bi h.q.he.2 ut hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 3 ζ hk h.q.hv.2 h.so rv d0x0 g0x0 h.bi h.q.he.2 av h.pay.pole.1 un re cm lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 10 ζ h.so hk h.q.he.2 d1x0 d0x0 g0x0 h.bi h.q.hv.2 ut cm wax0 d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k7 0 h.q.hv.2 re h.q.hv.1 ie h.b0 h.so hk d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 12 ζ re d1x0 h.q.he.2 hk g0x0 h.bi d4x0 ut cm wax0 wax2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 13 ζ uk hk h.q.he.2 d2x1 g0x0 h.bi uv h.q.hv.2 cm wax0 ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 11 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.bi h.q.hi h.q.he.2 ut cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 14 ζ d3x0 ie h.q.hi h.q.he.2 g0x0 h.bi h.so ut cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 4 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hv.1 h.bi h.q.he.2 cm ut y hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 12 ζ h.so hk h.q.hv.2 d0x0 h.q.he.2 h.bi cm re ut y rv lmu g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k8 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 1 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 13 ζ hw h.so h.q.hv.1 la h.q.he.2 h.q.hc ut h.q.hv.2 hg high.eq wax1 wax2 wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (460) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 14 ζ d1x0 high.eq h.q.he.2 h.q.hv.2 h.q.hv.1 h.q.hc hg la ut h.q.hL wax1 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 15 ζ h.so high.eq la h.q.he.2 h.q.hv.2 h.q.hc h.bi wax0 d1x0 hg ut h.q.hL wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 16 ζ h.q.he.2 high.eq h.so d0x2 h.q.hv.2 h.q.hc hg uv d0x1 h.q.hv.1 h.q.hL wax1 h.bi wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 17 ζ h.bi high.eq h.so h.q.hv.2 la h.q.hc h.q.he.2 hg h.q.hv.1 ut wax1 wax3 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 18 ζ h.so la h.q.hv.2 high.eq h.q.hc h.bi hg h.q.he.2 h.q.hv.1 ut h.q.hL wax2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d2x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 19 ζ h.q.hv.2 cm d0x0 high.eq g0x0 h.bi h.q.he.2 av uv d3x0 wax1 wax2 lm wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 20 ζ cm h.q.he.2 d3x0 high.eq h.q.hv.2 g0x0 h.bi d1x0 high.w2 lm wax1 wax2 wax0
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f6 fg73k6 1 h.q.hv.1 h.q.hv.2 h.q.ha lm hg h.q.he.2 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 21 ζ h.q.he.2 d2x0 d1x0 high.eq g0x0 h.bi d0x1 cm ut wax1 wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 22 ζ h.q.he.2 high.w2 d2x0 high.eq g0x0 h.bi h.q.hv.2 cm ut wax1 wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 23 ζ cm h.q.ha lm g0x0 d2x0 h.q.he.2 d0x1 d1x0 ut wax1 wax2 high.eq wax0
      ·exact False.elim (WidePrice73.f4 fg73k4 0 h.bi d1x0 h.q.he.2 d0x1 d2x0)
     ·exact False.elim (WidePrice73.f6 fg73k6 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k8 2 h.q.hv.1 high.eq lm ie d0x1 ay d1x0)
     ·rcases step53 k (852) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 3 h.q.hv.1 high.eq d2x0 lm g0x0 h.q.hv.2 ie wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 24 ζ d0x2 cm d0x1 ie h.q.hc h.bi high.eq d2x0 ut wax1 wax2 lm wax0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k8 4 d0x1 ay high.eq h.q.hv.1 lm ie d1x0)
     ·rcases step53 k (852) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 5 lm h.q.hv.2 d2x0 high.eq g0x0 h.q.hv.1 ie wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 25 ζ high.eq ie lm wax0 h.q.hc h.bi d0x1 d0x2 ut wax1 wax2 d2x0 cm
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 26 ζ lm h.q.hv.2 high.eq g0x0 h.bi h.q.he.2 cm high.w2 ut h.q.hL y7 high.w5 wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 27 ζ ge8 lm ut h.q.hv.2 g0x0 h.bi h.q.he.2 cm high.w2 high.w5 high.eq h.q.hL wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 28 ζ h.q.hv.1 high.eq h.q.hv.2 g0x1 h.bi d0x0 la h.q.he.2 h.so ut h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 29 ζ h.so la g0x1 high.eq h.q.hv.2 h.bi g0x0 h.q.he.2 h.q.hv.1 ut d0x1 y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 30 ζ g0x1 h.q.hv.2 high.w2 lm av h.bi h.q.he.2 g0x0 high.eq d1x0 h.q.hL y uv d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 31 ζ d1x2 g0x1 h.q.hv.1 high.eq h.q.he.2 h.bi g0x0 ie ut h.q.hL y high.w2 d0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 0 ζ g0x1 g0x0 h.q.ha lm h.bi h.q.he.2 d1x1 d2x0 ut h.q.hL y high.eq d0x0
     ·exact False.elim (WidePrice73.f6 fg73k6 3 d1x2 h.q.hi high.w2 h.q.he.2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 1 ζ h.q.he.2 d1x2 high.eq lm d1x1 h.bi g0x1 g0x0 ut h.q.hL y ie d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 2 ζ g0x1 g0x0 d1x1 high.eq d1x2 h.bi h.q.he.2 lm ut h.q.hL y ie d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 3 ζ h.q.hv.1 g0x1 h.q.hv.2 d0x0 h.bi high.eq la h.q.he.2 h.so ut h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 4 ζ g0x1 la h.q.hv.2 high.eq h.q.hv.1 h.bi h.q.he.2 g0x0 h.so ut d0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 5 ζ d0x0 g0x0 lm h.q.he.2 high.eq h.bi high.w5 cm high.w2 h.q.hv.2 ut h.q.hL y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 6 ζ high.eq h.q.hv.2 high.w2 g0x1 lm la h.q.he.2 h.so h.bi ut h.q.hL y g0x0
theorem JoinG73p1024x366B:Rules53 .g 1024 ⟨2094931868703832064,2094931868703832064,-5898343508365637632,1294326688974542644,1654845065208276172,-2949171754182818816,-800605179729289420,0,54420533233798232,1353196581775112192,0,0,-874603765263881276,0,83740001551829165,0,59960417672951624⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k11 0 ζ z0x0 erz ezr h.q.hc un z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k11 1 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k11 2 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k11 3 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k11 4 ζ ez kwz h.q.hc h.q.hi kz uk h.q.hL z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 9 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.b0 h.q.hv.2 uv h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 15 ζ z0x0 d0x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av un h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 10 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d0x0 uv h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 16 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d0x0 un h.q.hL z0x1 hg
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 0 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 11 ζ h.so ie h.q.he.2 her gr h.b0 cm h.q.hi uv d0x1 z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 12 ζ hw ie h.q.he.2 her gr cm h.q.hi uv h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 13 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 14 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hL z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 7 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un wax0 wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 17 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 uv wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 8 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un wax3 wax0 hg wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 18 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 uv wax3 wax0 hg wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 9 ζ hk h.q.hv.2 h.so wax0 h.q.hc h.b0 h.q.he.2 av un hg d0x0 lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 19 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 h.q.he.2 uv hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 10 ζ hk h.q.hv.2 h.so rv d0x0 g0x0 h.b0 h.q.he.2 av un cm lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 20 ζ h.so hk h.q.he.2 d1x0 d0x0 g0x0 h.b0 h.q.hv.2 d2x0 cm wax0 d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k7 0 h.q.hv.2 re h.q.hv.1 ie h.b0 h.so hk d4x0)
        ·rcases step53 i (0) with d5x0|d5x0
         ·rcases step53 k (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 15 ζ re d1x0 d5x0 hk g0x0 h.b0 h.so d2x0 d6x0 cm wax0 wax2
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 16 ζ hk d1x0 h.q.he.2 g0x0 h.q.hi ue cm wax0 d6x0 wax2
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 17 ζ re d4x0 d2x0 ie g0x0 h.q.he.2 hk cm wax0 d5x0 wax2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 18 ζ uk hk h.q.he.2 g0x0 uv h.q.hv.2 cm wax0 ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 21 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.b0 h.q.hi h.q.he.2 uv cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d3x0)
       ·rcases step53 k (2) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k6 4 d1x3 d3x0 d4x0 h.q.hi d1x0 ie hk)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 19 ζ d3x0 h.q.he.2 g0x0 hk d1x0 uv h.q.hi cm wax0 d4x0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 11 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm un y hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 22 ζ h.so hk h.q.hv.2 d0x0 h.q.he.2 h.b0 cm uv y rv lmu re g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k8 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 1 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 23 ζ av h.so la h.q.he.2 h.q.hc h.b0 h.q.hv.2 hg high.eq wax1 wax2 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 24 ζ h.q.he.2 high.eq av h.so h.q.hv.2 h.q.hc h.b0 hg un h.q.hL wax1 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 25 ζ h.b0 high.eq h.so h.q.hv.2 h.q.hc h.q.he.2 hg av un wax1 wax3 wax0
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (357) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k10 1 h.q.hv.2 h.q.hv.1 h.so h.q.he.2 h.q.ha high.eq h.b0 hg d2x0 wax0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (665) with d4x0|d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 1 d6x0 d3x0 d5x0)
          ·rcases step53 k (664) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f7 fg73k7 1 h.so d2x0 h.b0 d7x0 h.q.hv.2 ie h.q.hv.1 wax0)
           ·rcases step53 i (0) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f9 fg73k10 2 h.q.hv.1 d8x0 h.b0 d0x0 high.eq hg la d4x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 20 ζ d2x0 d8x0 cm ie g0x0 d7x0 d3x0 h.q.he.2 h.q.hL wax2 wax0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f9 fg73k10 3 high.eq h.q.hv.1 d6x0 d4x0 h.b0 hg d0x0 la)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 26 ζ h.q.he.2 d2x0 ie g0x0 high.eq cm d6x0 d3x0 h.q.hL wax2 d5x0 wax0
         ·exact False.elim (WidePrice73.f9 fg73k10 4 h.so high.eq h.q.hv.2 h.b0 hg d0x0 h.q.he.2 d5x1 h.q.hv.1 wax0)
         ·exact False.elim (WidePrice73.f9 fg73k10 5 h.q.he.2 high.eq h.so d0x0 h.b0 d5x2 hg h.q.hv.1 wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 27 ζ la high.eq h.q.hi h.q.he.2 d2x0 h.q.hc h.b0 d4x0 av d1x0 h.q.hL wax2 wax0
       ·exact False.elim (WidePrice73.f9 fg73k10 6 high.eq h.so hg d3x2 h.q.hv.1 d0x0 h.q.hv.2 h.q.he.2 h.b0 wax0)
     ·exact False.elim (WidePrice73.f6 fg73k6 5 d1x3 d1x1 high.eq h.q.he.2 hg d0x0 wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 21 ζ um g0x0 d0x0 h.b0 h.q.he.2 cm d1x0 h.q.hL wax2 h.so wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 28 ζ high.eq ie g0x0 d0x0 d1x0 uv h.q.hi cm h.q.hL wax2 d1x1 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f8 fg73k8 6 hg h.q.hv.2 d0x0 d4x0 h.q.hv.1 lm av d3x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 12 ζ cm d0x0 high.eq g0x0 d4x0 high.w5 uv d3x0 wax1 wax2 lm wax0
       ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k6 6 hg h.q.ha h.q.hv.2 h.q.hv.1 d4x0 lm h.q.he.2)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (853) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f7 fg73k7 2 d6x0 d7x0 high.eq g0x0 h.q.he.1 lm wax0)
           ·rcases step53 k (852) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f8 fg73k8 7 lm d8x0 high.eq g0x0 h.q.hv.1 ie h.q.hv.2 wax0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 22 ζ d8x0 d7x0 g0x0 d4x0 wax0 h.q.he.2 d5x0 wax1 wax2 d2x0 cm
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 29 ζ d6x0 wax0 h.q.ha high.eq h.q.hc d2x0 h.q.he.2 d5x0 wax1 wax2 h.q.hi cm
         ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f6 fg73k6 7 hg d5x2 d6x0 h.q.hv.2 lm h.q.he.2 h.q.hv.1)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 30 ζ cm d2x0 high.eq g0x0 d6x0 lm um high.w5 wax1 wax2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d2x4)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k6 1 h.q.hv.1 h.q.hv.2 h.q.ha lm hg h.q.he.2 d2x0)
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 k (853) with d4x0|d4x0
        ·rcases step53 r (682) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f5 fg73k5 0 h.q.ha d5x0 high.eq d0x1 hg d2x0)
         ·exact False.elim (WidePrice73.f5 fg73k5 1 d5x0 d3x0 high.eq g0x0 d4x0 wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 31 ζ high.eq h.q.hi av d3x0 cm h.q.hc h.q.he.2 d4x0 un wax1 wax2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 13 ζ d3x0 d1x0 d0x2 h.q.he.2 high.eq g0x0 d0x1 cm d0x0 ut wax1 wax2 wax0
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k7 3 d1x0 h.q.hv.2 d1x1 high.eq hg high.w2 d2x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 0 ζ ie h.q.he.2 high.eq g0x0 h.q.hi cm d2x0 uv wax1 wax2 d1x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (853) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k8 8 d2x0 d3x0 g0x0 d1x0 d0x1 high.eq lm wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 14 ζ h.q.hi h.q.ha wax0 h.q.hc d1x0 h.q.he.2 high.eq d0x0 ut wax1 wax2 d3x0 cm
      ·exact False.elim (WidePrice73.f3 fg73k2 1 d2x0 h.q.he.2 d0x1 d1x0)
     ·exact False.elim (WidePrice73.f6 fg73k6 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 2 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
      ·rcases step53 k (852) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k8 3 h.q.hv.1 high.eq d3x0 lm g0x0 h.q.hv.2 ie wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 15 ζ d0x2 cm d0x1 lm g0x0 high.eq d3x0 d0x0 ut wax1 wax2 d1x0 wax0
     ·exact False.elim (WidePrice73.f6 fg73k6 8 d1x0 d0x1 high.w2 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 4 d0x1 ay high.eq h.q.hv.1 lm ie d2x0)
      ·rcases step53 k (852) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k8 5 lm h.q.hv.2 d3x0 high.eq g0x0 h.q.hv.1 ie wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 16 ζ high.eq d0x2 lm wax0 g0x0 d0x1 d1x0 d0x0 ut wax1 wax2 d3x0 cm
     ·exact False.elim (WidePrice73.f6 fg73k6 9 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
         ·exact False.elim (WidePrice73.f8 fg73k8 6 hg h.q.hv.2 d0x0 d4x0 h.q.hv.1 lm av d3x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 17 ζ cm d0x0 high.eq g0x0 d4x0 high.w5 uv d3x0 h.q.hL y7 lm wax0
        ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
         ·exact False.elim (WidePrice73.f6 fg73k6 6 hg h.q.ha h.q.hv.2 h.q.hv.1 d4x0 lm h.q.he.2)
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (1109) with d6x0|d6x0
           ·rcases step53 i (0) with d7x0|d7x0
            ·exact False.elim (WidePrice73.f7 fg73k7 4 d6x0 d7x0 high.eq g0x0 h.q.he.1 lm wax0)
            ·rcases step53 k (1108) with d8x0|d8x0
             ·exact False.elim (WidePrice73.f8 fg73k8 9 lm d8x0 high.eq g0x0 h.q.hv.1 ie h.q.hv.2 wax0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 23 ζ d8x0 d7x0 g0x0 d4x0 eq7 h.q.he.2 d5x0 h.q.hL y7 d2x0 cm
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 1 ζ d6x0 eq7 h.q.ha high.eq h.q.hc d2x0 h.q.he.2 d5x0 h.q.hL y7 h.q.hi cm
          ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f6 fg73k6 7 hg d5x2 d6x0 h.q.hv.2 lm h.q.he.2 h.q.hv.1)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 2 ζ cm d2x0 high.eq g0x0 d6x0 lm um high.w5 h.q.hL y7 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d2x4)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f6 fg73k6 10 lm h.q.hv.2 h.q.ha h.q.hv.1 hg h.q.he.2 d2x0)
       ·rcases step53 a (0) with d3x0|d3x0
        ·rcases step53 k (1109) with d4x0|d4x0
         ·rcases step53 r (682) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f5 fg73k5 2 d0x1 h.q.ha hg d5x0 high.eq d2x0)
          ·exact False.elim (WidePrice73.f5 fg73k5 3 d4x0 d5x0 d3x0 g0x0 high.eq wax0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 3 ζ h.q.he.2 h.q.hi cm d3x0 av h.q.hc d4x0 high.eq un h.q.hL y7 eq7
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 18 ζ d0x1 d1x0 cm h.q.he.2 d0x2 g0x0 d3x0 high.eq d0x0 ut h.q.hL y7 wax0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f7 fg73k7 5 high.eq h.q.hv.2 d1x1 d1x0 hg high.w2 d2x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 4 ζ h.q.hi cm h.q.he.2 g0x0 ie high.eq d2x0 uv h.q.hL y7 d1x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 i (0) with d2x0|d2x0
       ·rcases step53 k (1109) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f8 fg73k8 10 d2x0 d3x0 g0x0 d1x0 d0x1 high.eq lm wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 19 ζ h.q.hi h.q.ha eq7 h.q.hc d1x0 h.q.he.2 high.eq d0x0 ut h.q.hL y7 d3x0 cm
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d2x0 h.q.he.2 d0x1 d1x0)
      ·exact False.elim (WidePrice73.f6 fg73k6 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k8 11 h.q.hv.1 high.eq ay lm d0x1 ie d2x0)
       ·rcases step53 k (1108) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f8 fg73k8 12 h.q.hv.1 high.eq d3x0 lm g0x0 h.q.hv.2 ie wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 20 ζ d0x2 cm d0x1 lm g0x0 high.eq d3x0 d0x0 ut h.q.hL y7 d1x0 eq7
      ·exact False.elim (WidePrice73.f6 fg73k6 8 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k8 13 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
       ·rcases step53 k (1108) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f8 fg73k8 14 h.q.hv.1 h.q.hv.2 d3x0 lm g0x0 high.eq ie wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 21 ζ high.eq d0x1 d0x2 lm g0x0 eq7 d1x0 d0x0 ut h.q.hL y7 d3x0 cm
      ·exact False.elim (WidePrice73.f6 fg73k6 8 d1x0 d0x1 high.w2 ie d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 24 ζ ge8 h.q.hv.2 h.q.hi g0x0 h.q.he.2 cm high.w2 high.w5 h.q.hL wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 5 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 h.q.he.2 h.so un h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 6 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 h.q.he.2 un d0x1 y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 7 ζ h.q.hv.2 g0x1 av d3x0 high.eq g0x0 h.q.he.2 lm un h.q.hL y d0x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d3x4)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 22 ζ h.q.hv.2 d2x0 g0x1 lm high.eq h.q.ha g0x0 h.q.he.2 d1x0 ut h.q.hL y d0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 8 ζ d2x0 high.w2 g0x1 high.eq h.q.hi g0x0 h.q.he.2 uv h.q.hL y d2x1 d0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 23 ζ g0x1 g0x0 h.q.ha lm h.q.he.2 d1x1 d2x0 d1x0 ut h.q.hL y high.eq d0x0
     ·exact False.elim (WidePrice73.f6 fg73k6 3 d1x2 h.q.hi high.w2 h.q.he.2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 24 ζ h.q.hi d1x2 high.eq lm d1x1 g0x1 g0x0 d1x0 ut h.q.hL y ie d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 25 ζ g0x1 g0x0 d1x1 high.eq d1x2 h.q.hi lm d1x0 ut h.q.hL y ie d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 9 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 h.q.he.2 h.so un h.q.hL y g0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f6 fg73k6 11 h.q.he.2 h.q.hv.2 d2x0 h.q.ha lm g0x0 h.q.hv.1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 10 ζ g0x0 h.so d1x0 h.q.hv.2 high.eq d2x0 h.b0 cm av d0x1 y h.q.he.2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (1024) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f7 fg73k7 6 d2x0 h.q.hv.2 d1x1 high.eq d1x0 h.q.he.2 g0x0 high.w2)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 11 ζ d2x0 g0x1 h.q.hv.2 high.eq g0x0 ie h.q.hi uv d0x1 y d1x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 25 ζ d0x0 g0x0 h.q.hi h.q.hv.2 h.q.he.2 high.w5 cm high.w2 h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 12 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so un h.q.hL y g0x0
theorem JoinG73p128x412skip:MixRules62 .skip 128 ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 26 ζ erz h.so h.q.hc h.bi h.q.hv.1 ezr d1x0 z0x0 z0x2 z0x3 ez d0x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 27 ζ h.q.hs h.q.hv.2 re h.q.hc h.so h.q.hv.1 z0x0 d2x0 z0x2 z0x3 d1x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 28 ζ d2x0 z0x0 d3x0 erz h.q.hc h.bi ez re z0x2 z0x3 d1x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (WidePrice73.f1 fg73k0 1 d3x4 d0x0)
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 29 ζ h.q.hs h.q.hv.2 re h.q.hc h.so h.q.hv.1 z0x0 ut z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 30 ζ z0x0 d2x0 erz ezr h.q.hc h.bi d3x0 d1x0 h.pay.pole.1 re z0x2 z0x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 26 ζ d0x1 z0x0 d4x0 d2x0 h.q.hc h.bi ay ez ut z0x2 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 31 ζ d1x0 d5x0 h.so z0x0 h.q.hc h.bi d2x0 d3x0 ut z0x2 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 27 ζ z0x0 erz d5x0 h.q.hc h.bi ez h.q.hv.1 ut z0x2 z0x3 h.oddLimit d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 13 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi ut z0x2 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 14 ζ h.so d0x1 ez z0x0 h.q.hc h.bi erz d0x2 h.pay.pole.1 ut z0x2 z0x3 ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 15 ζ d0x2 ez z0x0 ut h.q.hc h.bi erz h.q.hi h.so z0x2 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 15 ζ d0x2 ez z0x0 ut h.q.hc h.bi erz h.q.hi h.so z0x2 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 16 ζ d0x2 ez z0x0 h.q.hc h.bi erz h.q.he.1 ut z0x2 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 17 ζ d0x2 ez z0x0 h.q.hc h.q.he.1 h.so h.bi erz ut z0x2 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 0 ζ ez h.q.hv.1 h.q.hc h.bi erz h.q.hv.2 h.q.hr ut h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 1 ζ ez h.q.hv.1 h.q.hc h.bi erz h.q.hv.2 h.q.hr ut h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 2 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ut h.q.hX z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 3 ζ h.q.he.2 ez kwz h.q.hc h.bi h.q.hv.1 kz ut h.q.hX z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 18 ζ h.q.hK d0x0 h.q.he.2 h.q.hi h.so h.q.hc h.bi h.q.hv.2 ut h.q.hX z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 28 ζ z0x0 d0x0 h.q.he.2 h.so h.q.ha h.q.hc h.bi h.q.hv.2 h.q.hv.1 ut h.q.hX z0x1 hg
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 19 ζ h.so z0x0 h.q.hv.2 h.q.hi her gr h.bi h.q.he.2 ut h.q.hX z0x1 cm
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 20 ζ h.so ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hX z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 21 ζ hw ie h.q.he.2 her gr h.bi ut cm h.q.hi h.q.hX z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 22 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hX z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 5 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut wax0 hX wax1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 29 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 ut wax0 hX wax1 hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 6 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut wax3 wax0 hg xmu
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 30 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 ut wax3 wax0 hg xmu
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 7 ζ hk h.q.hv.2 h.so h.q.ha wax0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut hg d0x0 xmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 31 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.bi h.q.he.2 ut hg d0x0 xmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 8 ζ hk h.q.hv.2 h.so rv d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un re hg xmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 0 ζ h.so hk h.q.he.2 d1x0 d0x0 g0x0 h.bi h.q.hv.2 ut wax1 cm d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k7 0 h.q.hv.2 re h.q.hv.1 ie h.b0 h.so hk d4x0)
        ·rcases step53 b (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 23 ζ re d1x0 d5x0 hk g0x0 h.bi h.so d4x0 ut wax1 cm wax2
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 24 ζ re d4x0 ie g0x0 h.bi h.q.he.2 hk ut wax1 cm d5x0 wax2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 25 ζ uk hk h.q.he.2 d2x1 g0x0 h.bi uv h.q.hv.2 wax1 cm ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 1 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.bi h.q.hi h.q.he.2 ut wax1 cm d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 26 ζ d3x0 ie h.q.hi h.q.he.2 g0x0 h.bi h.so ut wax1 cm hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 9 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hv.1 h.bi h.q.he.2 cm ut y re xmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 2 ζ h.so hk h.q.hv.2 d0x0 h.q.he.2 h.bi cm re ut y rv xmu g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k8 15 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 16 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 3 ζ hw h.so h.q.hv.1 la h.q.he.2 h.q.hc ut h.q.hv.2 hg high.eq h.q.hX wax2 wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (115) with d1x0|d1x0
     ·rcases step53 k (69) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 17 d2x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 4 ζ h.q.he.2 high.eq av d2x0 h.q.hc la d1x0 hg ie h.pay.pole.1 h.q.hv.1 h.q.hX wax1 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 27 ζ d1x0 h.q.hv.2 h.q.he.2 g0x0 h.bi d2x0 wax0 ut h.q.hX wax1 h.so cm
      ·rcases step53 r (116) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f5 fg73k5 4 d2x3 d3x0 wax0 d2x1 hg high.eq)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 5 ζ cm d3x0 h.q.hi h.q.he.2 g0x0 h.bi wax0 high.eq ut h.q.hX wax1 d2x1 ie
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 6 ζ h.q.he.2 high.eq h.so d0x2 h.q.hv.2 h.q.hc hg uv d0x1 h.q.hv.1 h.q.hX wax1 h.bi wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (102) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k10 7 h.b0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so d2x0 hg h.q.he.2 wax0)
      ·exact False.elim (WidePrice73.f9 fg73k10 8 d1x0 d2x0 high.eq h.b0 h.q.ha h.q.hv.1 h.so hg ie wax0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 28 ζ h.q.he.2 d1x0 h.so g0x0 h.bi d2x0 cm ut wax2 wax3 h.q.hv.2 wax0
      ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f6 fg73k6 12 h.q.he.2 d2x1 d3x0 d2x3 hg high.eq wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 7 ζ high.eq d3x0 h.q.hv.2 g0x0 h.bi h.q.hi ie cm ut wax2 wax3 d2x1 wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 8 ζ h.q.he.2 high.eq uv h.so d0x2 h.q.hc hg h.q.hv.2 d0x1 h.q.hv.1 wax2 wax3 h.bi wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 9 ζ la h.q.hv.2 h.q.he.2 h.q.hv.1 high.eq h.q.hc h.b0 hg d1x0 ut wax1 wax2 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 10 ζ hg high.eq h.so h.q.he.2 d1x0 h.q.hv.2 h.q.hc la h.bi ut wax1 wax2 wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 11 ζ uv h.so h.q.hv.2 d0x2 high.eq h.q.hc hg h.q.he.2 d0x1 h.q.hv.1 wax1 wax2 h.bi wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 12 ζ av h.q.hv.2 high.w2 h.q.he.2 g0x0 h.bi lm cm high.eq d0x0 d1x0 h.q.hX y7 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x4)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 13 ζ high.eq h.q.he.2 h.q.hv.1 d0x2 g0x0 h.bi cm ie ut h.q.hX y7 high.w2 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 14 ζ cm h.q.ha lm g0x0 h.bi h.q.he.2 d0x1 d1x0 ut h.q.hX y7 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k6 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 15 ζ h.q.he.2 d0x2 high.eq lm g0x0 h.bi d0x1 cm ut h.q.hX y7 ie wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 16 ζ h.q.he.2 cm d0x1 d0x2 g0x0 h.bi high.eq lm ut h.q.hX y7 ie wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 29 ζ ge8 h.q.he.2 h.q.hi g0x0 h.bi high.w5 cm high.w2 h.q.hv.2 ut h.q.hX wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 17 ζ h.q.hv.1 high.eq h.q.hv.2 g0x1 h.bi d0x0 la h.q.he.2 h.so ut h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 18 ζ h.so la g0x1 high.eq h.q.hv.2 h.bi g0x0 h.q.he.2 h.q.hv.1 ut h.q.hX y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 30 ζ d0x0 h.q.hi g0x1 h.q.he.2 h.bi high.w5 g0x0 high.w2 h.q.hv.2 ut h.q.hX y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 19 ζ h.q.hv.1 g0x1 h.q.hv.2 d0x0 h.bi high.eq la h.q.he.2 h.so ut h.q.hX y g0x0
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f2 fg73k1 2 d2x0 d1x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f6 fg73k6 13 h.q.hv.1 h.q.ha lm h.q.he.2 g0x0 d4x0 h.q.hv.2)
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 31 ζ d3x0 cm d4x0 g0x0 h.bi ie d5x0 h.q.he.2 d0x2 y h.so d0x0
        ·exact False.elim (WidePrice73.f1 fg73k0 1 d5x4 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f6 fg73k6 14 h.q.hv.2 d4x0 h.q.ha h.q.hv.1 g0x0 h.q.he.2 lm)
       ·rcases step53 r (256) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 20 ζ ie cm av h.q.ha d4x0 high.eq h.bi h.so d5x0 h.pay.pole.1 d3x0 d0x2 y d0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 21 ζ ie g0x0 h.q.hv.2 ut high.eq h.bi cm d5x0 d3x0 d0x2 y d2x2 d0x0
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f7 fg73k7 7 d3x0 h.q.hv.2 d3x1 d4x0 high.eq g0x0 h.q.he.2 high.w2)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 22 ζ g0x1 h.q.hv.2 h.q.hi g0x0 d4x0 high.eq h.bi ie ut d0x2 y d3x1 d0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (512) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f7 fg73k7 8 d2x1 d5x0 high.eq lm h.q.ha g0x0 high.w2 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 23 ζ g0x1 g0x0 d4x0 d5x0 high.eq d2x2 h.bi h.q.hi d0x0 ut d0x2 y d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f8 fg73k8 18 d2x1 d4x0 ay h.q.he.2 high.eq lm d3x0 d5x0 g0x0)
        ·rcases step53 b (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 10 ζ d6x0 g0x0 lm high.eq d0x0 d2x1 h.q.he.2 ya cm ut d0x2 y d3x0 d5x0
         ·exact False.elim (WidePrice73.f4 fg73k4 1 h.q.he.2 d3x0 h.bi d2x1 d6x0)
      ·exact False.elim (WidePrice73.f6 fg73k6 15 d3x0 h.q.he.2 h.q.hi high.w2 d2x2 d3x1)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k8 19 ie lm high.eq d3x0 d2x1 ay h.q.hv.1)
      ·rcases step53 k (255) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f8 fg73k8 20 lm high.eq h.q.hv.1 ie h.q.hv.2 g0x0 d4x0 d0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 24 ζ h.q.he.2 ie h.q.hv.1 d4x0 g0x1 h.so d2x1 high.eq g0x0 ut d0x2 y d0x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k8 21 ie d2x1 high.eq ay lm d3x0 h.q.hv.1)
      ·rcases step53 k (255) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f8 fg73k8 22 high.eq g0x0 ie lm h.q.hv.1 h.q.hv.2 d4x0 d0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 25 ζ h.q.he.2 h.so g0x0 high.eq d2x1 g0x1 d4x0 h.q.hv.1 ie ut d0x2 y d0x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x1 d2x0)
     ·rcases step53 r (257) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k6 16 lm d3x0 h.q.hv.2 d1x2 h.q.hv.1 g0x0 ie)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 0 ζ g0x0 cm d1x1 d3x0 h.q.hv.2 uv h.q.he.2 h.bi h.so d0x2 y d1x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 1 ζ d0x0 g0x0 h.q.hi h.q.he.2 h.bi high.w5 cm high.w2 h.q.hv.2 ut h.q.hX y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 26 ζ high.eq h.q.hv.2 high.w2 g0x1 lm la h.q.he.2 h.so h.bi ut h.q.hX y cm
private theorem geFarJoinG73p128x338jskipz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem JoinG73p128x338jskipz:JRules72 .z .skip 128 ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 4 ζ ez z0x0 re erz ezr h.q.hc h.bi h.so un z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 5 ζ h.q.hv.1 re h.q.hc h.so h.q.hv.2 z0x0 uk ut z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 6 ζ z0x0 erz ezr h.q.hc h.bi d3x0 d1x0 h.pay.pole.1 un z0x1 z0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 7 ζ z0x0 ezr d2x0 h.q.hc h.bi ez ue ut z0x1 z0x3 erz d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 2 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi uv ut z0x1 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 3 ζ h.so d0x1 ez z0x0 h.q.hc h.bi erz d0x2 h.pay.pole.1 un z0x1 z0x3 ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 4 ζ d0x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 4 ζ d0x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 5 ζ d0x2 ez z0x0 h.q.hc h.bi h.q.hv.2 h.q.hi d0x0 ut z0x1 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 6 ζ d0x2 ez z0x0 h.q.hc h.bi h.q.hi h.q.he.1 erz d0x0 ut z0x1 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 8 ζ ez h.pay.pole.1 ezr h.q.hc h.bi erz h.q.hv.2 h.q.hr un h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 9 ζ ez h.pay.pole.1 ezr h.q.hc h.bi erz h.q.hv.2 h.q.hr un h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 10 ζ ez h.q.hr h.pay.pole.1 ezr h.q.hc h.bi erz h.q.hv.2 un h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 11 ζ ez kwz h.q.hc h.bi h.q.hi kz uk ut h.q.hL z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFarJoinG73p128x338jskipz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 7 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.bi d1x0 uv ut h.q.hL z0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 27 ζ h.so d0x0 h.q.he.2 h.q.hv.2 h.q.hv.1 h.q.hc h.bi av d1x0 h.pay.pole.1 un h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 28 ζ z0x0 d0x0 h.q.he.2 h.so h.q.hv.1 h.q.hc h.bi h.q.hv.2 av h.pay.pole.1 un h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 8 ζ h.so d0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 z0x0 uv ut h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 9 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 d0x0 uv ut h.q.hL z0x1 hg
   ·rcases step53 r (140) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f8 fg73k8 23 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d1x0 hg)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 10 ζ cm z0x0 d2x0 h.q.hv.2 h.q.he.2 d1x0 d3x0 h.bi h.so d4x0 ut h.q.hL z0x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 29 ζ hg z0x0 h.q.he.2 d4x2 d4x1 h.so h.q.hc h.bi d2x0 d0x0 h.q.hv.2 h.q.hL z0x1 um
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 30 ζ av z0x0 d3x1 h.q.hv.1 d0x0 h.q.he.2 h.bi h.so h.q.hv.2 h.pay.pole.1 un h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 31 ζ d3x1 h.q.hv.2 h.so h.q.hv.1 d0x0 z0x0 h.bi h.q.he.2 av h.pay.pole.1 un h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 0 ζ z0x0 h.q.hv.2 h.so h.q.hv.1 d3x1 d0x0 h.bi h.q.he.2 av h.pay.pole.1 un h.q.hL z0x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k6 17 hg z0x0 h.q.he.2 d3x0 d2x3 d2x1 d0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 1 ζ h.q.hi z0x0 h.q.hv.2 d2x1 cm h.so h.bi ie d0x0 uv ut h.q.hL z0x1 d3x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 11 ζ h.so ie h.q.he.2 her gr h.bi cm h.q.hi uv ut d0x1 z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 12 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi uv ut h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 13 ζ hw ie h.q.he.2 her gr h.bi ut cm uv h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 14 ζ hw ie h.q.he.2 her gr h.bi uv cm h.q.hi ut h.q.hL z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 0 ζ hk h.q.hv.2 h.so h.q.hv.1 d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un wax0 wax1 lmu3 d1x0 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 2 ζ hk h.q.hv.2 d1x0 h.q.hc h.bi h.q.hi h.q.he.2 uv ut wax0 wax1 lmu h.so hg
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 1 ζ h.so hk h.q.hv.2 d0x0 d2x0 h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un wax1 wax0 av lmu3 hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 11 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 uv ut wax0 wax1 lmu3 d2x0 hg
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 12 ζ d1x0 h.q.hv.2 h.so h.q.hv.1 d2x0 h.q.hc h.bi av h.pay.pole.1 un h.q.he.2 wax1 wax0 hk hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 3 ζ h.so d1x0 h.q.hv.2 h.q.hi hk h.q.hc h.bi uv ut h.q.he.2 wax1 wax0 d2x0 hg
   ·rcases nu3 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 13 ζ hk h.q.hv.2 h.so rv d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un wax3 lmu3 hg re
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 14 ζ h.so hk h.q.hv.2 h.q.hv.1 d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un wax3 wax0 hg av wax1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 4 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 uv ut wax3 wax0 hg d2x0 wax1
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 15 ζ h.q.hv.2 d1x0 h.q.hv.1 d2x0 h.q.hc h.bi av h.pay.pole.1 un wax3 h.q.he.2 hg wax0 hk h.so
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 5 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.bi h.q.he.2 uv ut wax3 wax0 hg d1x0 d2x0
   ·rcases nu3 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 16 ζ hk h.q.hv.2 h.so rv re h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un hg d0x0 lmu3 wax3
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 17 ζ h.so hk h.q.hv.2 h.q.hv.1 wax0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un hg d2x0 lmu av wax3
      ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·rcases step53 k (20) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 6 ζ hk d5x0 h.q.he.2 g0x0 lmu3 h.q.hv.1 d1x0 d4x0 ut cm d0x0 h.so h.q.hv.2 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 18 ζ d5x0 hk h.q.he.2 lmu3 wax0 h.q.hc h.bi d3x0 d4x0 ut hg d0x0 h.q.hv.2 d2x0 wax3
        ·rcases step53 k (20) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 7 ζ hk h.q.he.2 d1x0 g0x0 lmu3 h.q.hv.1 h.so h.q.hv.2 d5x0 cm d0x0 um ut wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 8 ζ hk h.q.he.2 d3x0 h.q.hv.2 g0x0 lmu3 h.bi d5x0 d1x0 d4x0 cm d0x0 um wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 15 ζ h.so hk h.q.hv.2 h.q.hi g0x0 h.bi ie uv ut cm wax1 d3x0 wax3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 19 ζ h.q.hv.2 d1x0 h.q.hv.1 av h.q.hc h.bi h.q.he.2 h.pay.pole.1 un hg d2x0 h.so wax0 hk wax3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 9 ζ h.so h.q.hv.2 h.q.hi wax0 h.q.hc h.bi h.q.he.2 uv ut hg hk d1x0 d2x0 wax3
   ·rcases nu3 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 20 ζ hk h.q.hv.2 h.so rv d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un re hg lmu3 wax2
    ·rcases nu with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 21 ζ h.so hk h.q.hv.2 rv d1x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un re hg lmu av wax2
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
       ·exact False.elim (WidePrice73.f1 fg73k0 2 d3x0 wax0)
       ·exact False.elim (WidePrice73.f1 fg73k0 3 d3x1 wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 16 ζ uk hk h.q.he.1 d2x0 g0x0 h.bi h.so ie ut cm d3x0 re wax2
      ·have vr:=hv d2x0
       rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 10 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.bi h.q.hi h.q.he.2 uv ut cm wax0 d3x0 wax2
       ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 11 ζ h.so h.q.hv.2 hk g0x0 h.bi h.q.hi h.q.he.2 uv ut cm wax0 d4x0 d1x0 wax2
        ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
         ·exact False.elim (WidePrice73.f1 fg73k0 2 d5x0 wax0)
         ·exact False.elim (WidePrice73.f1 fg73k0 3 d5x1 wax0)
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 17 ζ d6x0 ie h.q.hi g0x0 h.bi h.so uv ut cm d5x0 hk h.q.he.2 wax2
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 2 ζ hk h.q.hv.2 h.so h.q.hv.1 d0x0 av h.bi h.q.he.2 cm h.pay.pole.1 un y hL lmu3 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 3 ζ cm hk h.q.hv.2 d1x0 rv d0x0 h.so h.bi h.q.he.2 h.pay.pole.1 un y re av lmu3 g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 4 ζ cm hk h.q.hv.2 d0x0 h.q.hv.1 d1x0 h.so h.bi h.q.he.2 h.pay.pole.1 un lmu y av lmu3 g0x0
    ·rcases nearDiv53 nuq3 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 22 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.bi cm uv ut y d2x0 lmu3 d1x0 g0x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 4 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 12 ζ h.so d2x0 h.q.hv.2 hk h.bi h.q.he.2 re ut d3x1 rv y uv d1x0 g0x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 13 ζ h.so d2x0 h.q.he.2 d4x0 d3x1 h.bi h.q.hv.2 d5x0 ut hk d6x0 y d1x0 d3x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 14 ζ d2x0 re h.q.he.1 d4x0 d6x1 h.bi h.so hk uk ut d3x1 y ie d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 15 ζ uk d2x0 h.q.he.2 d5x1 d3x1 h.bi uv h.q.hv.2 hk ur y d5x0 d1x0 d3x0
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 16 ζ h.so d2x0 h.q.hv.2 d3x1 h.bi h.q.hi h.q.he.2 uv ut hk d5x0 y d1x0 d3x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 17 ζ d2x0 d6x0 ie h.q.hi d5x1 h.bi h.so uv ut hk d3x1 y h.q.he.2 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 18 ζ h.so d2x0 h.q.hv.2 d3x1 h.bi h.q.he.2 re ut hk rv y uv d1x0 cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k8 15 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 16 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 19 ζ hw av h.so h.pay.pole.1 la h.q.he.2 h.q.hc h.b0 h.q.hv.2 hg high.eq wax1 wax2 wax0
   ·rcases step53 r (116) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (114) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 24 d2x0 high.eq h.b0 h.q.hv.1 h.q.ha h.q.hv.2 h.so hg wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 20 ζ la av h.q.hv.2 wax0 h.q.hc d2x0 d1x0 h.so cm high.eq ut h.q.hL wax1 h.q.he.2
     ·exact False.elim (WidePrice73.f5 fg73k5 5 high.eq d1x1 d1x3 d0x0 hg wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 18 ζ d0x0 uv h.q.hv.2 g0x0 h.bi wax0 h.q.hi cm ut h.q.hL wax1 h.so h.q.he.2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 21 ζ h.bi high.eq h.so h.q.hv.2 la h.q.hc h.q.he.2 hg av h.pay.pole.1 un wax1 wax3 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 22 ζ h.so la av h.q.hv.2 high.eq h.q.hc h.bi hg h.q.he.2 h.pay.pole.1 un h.q.hL wax2 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 23 ζ h.q.hv.1 lm h.q.hv.2 high.eq g0x0 h.bi h.q.he.2 cm high.w2 av ut h.q.hL y7 wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 24 ζ ge8 h.q.he.2 lm h.q.hv.1 high.eq g0x0 h.bi av cm high.w2 h.q.hv.2 ut h.q.hL wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 25 ζ av high.eq h.q.hv.2 g0x1 high.w2 h.q.hi la h.q.he.2 h.pay.pole.1 h.bi ut h.q.hL y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 26 ζ av g0x1 h.q.hv.2 high.w2 h.q.hi high.eq la h.q.he.2 h.pay.pole.1 h.bi ut h.q.hL y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 27 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.q.hi la h.q.he.2 h.pay.pole.1 h.bi ut h.q.hL y g0x0
private theorem geFarJoinG73p128x338jpsiz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem JoinG73p128x338jpsiz:JRules72 .z .psi 128 ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 12 ζ ez z0x0 re erz ezr h.q.hc h.bi h.so un z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 13 ζ h.q.hs h.q.hv.1 re h.q.hc h.so h.q.hv.2 z0x0 ut z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 14 ζ z0x0 erz ezr h.q.hc h.bi d3x0 d1x0 h.pay.pole.1 un z0x1 z0x3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 15 ζ z0x0 h.q.he.2 d2x0 h.q.hc h.bi ez ut z0x1 z0x3 erz d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 19 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi ut z0x1 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 20 ζ h.so d0x1 ez z0x0 h.q.hc h.bi erz d0x2 h.pay.pole.1 un z0x1 z0x3 ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 21 ζ d0x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 21 ζ d0x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.pay.pole.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 22 ζ d0x2 ez z0x0 h.q.hc h.bi h.q.hv.2 h.q.hi ut z0x1 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 23 ζ d0x2 ez z0x0 h.q.hc h.bi h.q.hi h.q.he.1 erz ut z0x1 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 16 ζ ez h.pay.pole.1 ezr h.q.hc h.bi erz h.q.hv.2 h.q.hr un h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 17 ζ ez h.pay.pole.1 ezr h.q.hc h.bi erz h.q.hv.2 h.q.hr un h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 18 ζ ez h.q.hr h.pay.pole.1 ezr h.q.hc h.bi erz h.q.hv.2 un h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 19 ζ h.q.he.2 ez kwz h.q.hc h.bi h.q.hi kz ut h.q.hL z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFarJoinG73p128x338jpsiz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 24 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.bi d1x0 ut h.q.hL z0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 28 ζ h.so d0x0 h.q.he.2 h.q.hv.2 h.q.hv.1 h.q.hc h.bi av d1x0 h.pay.pole.1 un h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 29 ζ z0x0 d0x0 h.q.he.2 h.so h.q.ha h.q.hc h.bi h.q.hv.2 av h.pay.pole.1 un h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 25 ζ h.so d0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 z0x0 ut h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 26 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 d0x0 ut h.q.hL z0x1 hg
   ·rcases step53 r (140) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f8 fg73k8 23 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d1x0 hg)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 27 ζ cm z0x0 d2x0 h.q.hv.2 h.q.he.2 d1x0 d3x0 h.bi h.so ut h.q.hL z0x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 30 ζ av z0x0 d3x1 h.q.ha d0x0 h.q.he.2 h.bi h.so h.q.hv.2 h.pay.pole.1 un h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 31 ζ d3x1 h.q.hv.2 h.so h.q.ha d0x0 z0x0 h.bi h.q.he.2 av h.pay.pole.1 un h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 0 ζ z0x0 h.q.hv.2 h.so h.q.ha d3x1 d0x0 h.bi h.q.he.2 av h.pay.pole.1 un h.q.hL z0x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k6 17 hg z0x0 h.q.he.2 d3x0 d2x3 d2x1 d0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 1 ζ h.q.hi z0x0 h.q.hv.2 d2x1 cm h.so h.bi ie d0x0 ut h.q.hL z0x1 d3x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 28 ζ h.so ie h.q.he.2 her gr h.bi cm h.q.hi ut d0x1 z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 29 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 30 ζ hw ie h.q.he.2 her gr h.bi ut cm h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 31 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hL z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 5 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un wax0 wax1 lmu3 d2x0 hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 2 ζ hk h.q.hv.2 d2x0 h.q.hc h.bi h.q.hi h.q.he.2 ut wax0 wax1 lmu h.so hg
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 6 ζ h.so hk h.q.hv.2 d1x0 h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un wax1 wax0 lmu2 av d2x0 hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 23 ζ hk h.q.hv.2 d1x0 h.q.hc h.bi h.q.hi h.q.he.2 ut wax0 wax1 lmu2 d2x0 h.so hg
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 7 ζ h.so hk h.q.hv.2 d0x0 h.q.hv.1 d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un lmu2 wax1 d1x0 av hg
      ·rcases nu with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 8 ζ h.so hk h.q.hv.2 d0x0 d3x0 h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un wax1 wax0 lmu3 av hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 24 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 ut wax0 wax1 lmu3 d3x0 hg
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 25 ζ d1x0 h.q.hv.2 h.so h.q.ha h.q.hc h.bi av h.pay.pole.1 un h.q.he.2 wax1 wax0 d3x0 hk hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 3 ζ d1x0 h.q.hv.2 d3x0 h.q.hc h.bi h.q.he.2 ut h.q.hi wax1 wax0 h.so hk hg
      ·rcases nu with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 26 ζ h.so d1x0 h.q.hv.2 h.q.hv.1 d3x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un wax1 wax0 av hk hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 4 ζ h.so d1x0 h.q.hv.2 h.q.hi hk h.q.hc h.bi ut h.q.he.2 wax1 wax0 d3x0 hg
   ·rcases nu3 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 27 ζ hk h.q.hv.2 h.so rv d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un wax3 lmu3 hg re
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 9 ζ h.so hk h.q.hv.2 d0x0 h.q.hv.1 d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un wax3 hg lmu2 av d1x0
      ·rcases nu with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 28 ζ h.so hk h.q.hv.2 h.q.hv.1 d3x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un wax3 wax0 hg av wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 5 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 ut wax3 wax0 hg d3x0 wax1
     ·rcases nu2 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 29 ζ h.q.hv.2 re rv d2x0 h.q.hc h.bi lmu2 av h.pay.pole.1 un wax3 h.q.he.2 hg hk h.so
      ·rcases nu with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 30 ζ h.so h.q.hv.2 h.q.hv.1 d3x0 h.q.hc h.bi d1x0 h.pay.pole.1 un wax3 hg wax0 av hk h.q.he.2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 6 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.bi h.q.he.2 ut wax3 wax0 hg d1x0 d3x0
   ·rcases nu3 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k29 31 ζ hk h.q.hv.2 h.so rv re h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un hg d0x0 lmu3 wax3
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 10 ζ h.so hk h.q.hv.2 d0x0 h.q.hv.1 d1x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un hg d2x0 lmu2 av wax3
      ·rcases nu with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 0 ζ h.so hk h.q.hv.2 h.q.hv.1 wax0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un hg d3x0 lmu av wax3
       ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·rcases step53 k (20) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 7 ζ hk d6x0 h.q.he.2 g0x0 lmu3 h.q.hv.1 d1x0 ut cm d0x0 h.so h.q.hv.2 wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 1 ζ d6x0 hk h.q.he.2 lmu3 wax0 h.q.hc h.bi d4x0 ut hg d0x0 h.q.hv.2 d3x0 wax3
         ·rcases step53 k (20) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 8 ζ hk h.q.he.2 d1x0 g0x0 lmu3 h.q.hv.1 h.so h.q.hv.2 d6x0 cm d0x0 ut wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 9 ζ hk h.q.he.2 d4x0 h.q.hv.2 g0x0 lmu3 h.bi d6x0 d1x0 d5x0 cm d0x0 um wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 0 ζ h.so hk h.q.hv.2 h.q.hi g0x0 h.bi ie ut cm wax1 d4x0 wax3
     ·rcases nu2 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 2 ζ h.q.hv.2 re rv av h.q.hc h.bi h.q.he.2 lmu2 h.pay.pole.1 un hg d2x0 h.so hk wax3
      ·rcases nu with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 3 ζ h.q.hv.2 h.q.hv.1 h.so h.q.hc h.bi d1x0 h.pay.pole.1 un hg d3x0 h.q.he.2 wax0 av hk wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 10 ζ h.so h.q.hv.2 h.q.hi wax0 h.q.hc h.bi h.q.he.2 ut hg hk d1x0 d3x0 wax3
   ·rcases nu3 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 4 ζ hk h.q.hv.2 h.so rv d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 un re hg lmu3 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 5 ζ h.so hk h.q.hv.2 rv d1x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un re hg lmu2 av wax2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 5 ζ h.so hk h.q.hv.2 rv d2x0 h.q.hc h.bi h.q.he.2 h.pay.pole.1 un re hg lmu av wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 11 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 ut hg wax0 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 12 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 ut hg wax0 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 13 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 ut hg wax0 d3x0 d1x0 wax2
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
         ·exact False.elim (WidePrice73.f1 fg73k0 2 d5x0 wax0)
         ·exact False.elim (WidePrice73.f1 fg73k0 3 d5x1 wax0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 1 ζ hk h.q.he.1 d4x0 g0x0 h.bi h.so ie ut cm d5x0 re wax2
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq3 with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 14 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.bi h.q.hi h.q.he.2 ut cm wax0 d5x0 wax2
         ·rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 15 ζ h.so h.q.hv.2 hk g0x0 h.bi h.q.hi h.q.he.2 ut cm wax0 d6x0 d1x0 wax2
          ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 16 ζ h.so h.q.hv.2 g0x0 h.bi h.q.hi h.q.he.2 ut cm wax0 d7x0 d2x0 hk wax2
           ·rcases jlz with d8x0|⟨d8x0,d8x1⟩|d8x0
            ·exact False.elim (WidePrice73.f1 fg73k0 2 d8x0 wax0)
            ·exact False.elim (WidePrice73.f1 fg73k0 3 d8x1 wax0)
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d9x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 2 ζ d9x0 ie h.q.hi g0x0 h.bi h.so ut cm d8x0 hk h.q.he.2 wax2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 11 ζ hk h.q.hv.2 h.so h.q.ha d0x0 av h.bi h.q.he.2 cm h.pay.pole.1 un y hL lmu3 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 12 ζ cm hk h.q.hv.2 d1x0 rv d0x0 h.so h.bi h.q.he.2 h.pay.pole.1 un y re av lmu3 g0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k36 0 ζ cm hk h.q.hv.2 d0x0 h.q.hv.1 d1x0 h.so h.bi h.q.he.2 h.pay.pole.1 un lmu2 y d2x0 av lmu3 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 13 ζ cm hk h.q.hv.2 rv d1x0 h.so h.bi h.q.he.2 h.pay.pole.1 un y re lmu2 av d2x0 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 14 ζ cm hk h.q.hv.2 d0x0 h.q.hv.1 d2x0 h.so h.bi h.q.he.2 h.pay.pole.1 un lmu y lmu3 av g0x0
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 6 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.bi cm ut d3x0 y lmu3 d2x0 g0x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 4 d4x0 g0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 17 ζ h.so d3x0 h.q.hv.2 hk h.bi h.q.he.2 re ut d4x1 rv y d2x0 g0x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 7 ζ h.so d3x0 h.q.he.2 d5x0 d4x1 h.bi h.q.hv.2 ut hk d7x0 y d2x0 d1x0 d4x0
          ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 18 ζ h.so d3x0 h.q.he.2 d5x0 h.bi h.q.hv.2 ut hk d8x0 d4x1 y d2x0 d4x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 19 ζ d3x0 re d5x0 ie h.bi h.so hk ut d4x1 y h.q.hK d8x1 d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 20 ζ uk d3x0 h.q.he.2 d6x1 d4x1 h.bi uv h.q.hv.2 hk ur y d2x0 d6x0 d4x0
        ·have vr:=hv d5x0
         rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 8 ζ h.so d3x0 h.q.hv.2 d4x1 h.bi h.q.hi h.q.he.2 ut hk d6x0 y d2x0 d1x0 d4x0
         ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 21 ζ h.so d3x0 h.q.hv.2 h.bi h.q.hi h.q.he.2 ut hk d7x0 d4x1 y d2x0 d4x0
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d8x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 22 ζ d3x0 d8x0 ie h.q.hi h.bi h.so ut hk d4x1 y h.q.he.2 d7x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 23 ζ h.so d3x0 h.q.hv.2 d4x1 h.bi h.q.he.2 re ut hk rv y d2x0 cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k8 15 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 16 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 24 ζ av h.so h.pay.pole.1 la h.q.he.2 h.q.hc h.b0 h.q.hv.2 hg high.eq wax1 wax2 wax0
   ·rcases step53 r (116) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (114) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 24 d2x0 high.eq h.b0 h.q.hv.1 h.q.ha h.q.hv.2 h.so hg wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 25 ζ la h.q.hv.2 wax0 h.q.hc d2x0 d1x0 h.so cm high.eq ut h.q.hL wax1 h.q.he.2
     ·exact False.elim (WidePrice73.f5 fg73k5 5 high.eq d1x1 d1x3 d0x0 hg wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 3 ζ d0x0 h.q.hv.2 g0x0 h.bi wax0 h.q.hi cm ut h.q.hL wax1 h.so h.q.he.2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 26 ζ high.eq h.so h.q.hv.2 la h.q.hc h.q.he.2 hg av h.pay.pole.1 un wax1 wax3 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 27 ζ h.so la av h.q.hv.2 high.eq h.q.hc hg h.q.he.2 h.pay.pole.1 un h.q.hL wax2 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 28 ζ h.q.hv.1 lm h.q.hv.2 high.eq g0x0 h.bi h.q.he.2 cm high.w2 ut wax1 wax2 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 29 ζ h.q.hv.1 lm h.q.hv.2 high.eq g0x0 h.bi h.q.he.2 cm high.w2 ut h.q.hL y7 wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 30 ζ ge8 h.q.he.2 lm h.q.hv.1 high.eq g0x0 h.bi cm high.w2 h.q.hv.2 ut h.q.hL wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 31 ζ av high.eq h.q.hv.2 g0x1 high.w2 la h.q.he.2 h.so h.pay.pole.1 ut h.q.hL y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 0 ζ av g0x1 h.q.hv.2 high.w2 high.eq la h.q.he.2 h.so h.pay.pole.1 ut h.q.hL y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 1 ζ av high.eq h.q.hv.2 high.w2 g0x1 la h.q.he.2 h.so h.pay.pole.1 ut h.q.hL y g0x0
theorem JoinG73p128x351jskipd:JRules72 .d .skip 128 ⟨30080,30080,-73216,17248,19360,-36608,-12832,0,2537,43136,0,0,-8055,0,0,958,557⟩ 0 84:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 20 ζ z0x0 erz ezr h.q.hc un z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 21 ζ z0x0 erz ezr h.q.hc un z0x2 z0x3 d0x4
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 22 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 23 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 24 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 25 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 26 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz uk d0x1 z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 27 ζ ez kwz h.q.hc h.q.hi kz uk h.q.he.2 h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 28 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz uk h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 4 ζ h.q.hi d0x0 ie h.q.hK h.so h.q.hc h.b0 h.q.hv.2 uv h.q.hX z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 2 ζ z0x0 d0x0 ie h.so h.q.hc h.b0 h.q.hv.2 av un h.q.hX z0x1 jetCost hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 5 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 uv h.q.hX z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 3 ζ h.so z0x0 ie h.q.hv.2 h.q.hc h.b0 av d0x0 un h.q.hX z0x1 jetCost hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 6 ζ h.so d0x0 ie h.q.hi h.q.hc h.b0 hg h.q.hv.2 uv h.q.hX z0x2 jetCost z0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 z0x0)
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 4 ζ d0x0 d3x0 ie ef h.q.hc h.b0 h.q.ha hg h.so av h.q.hX z0x2 jetCost d1x0
      ·exact False.elim (WidePrice73.f5 fg73k5 6 d0x0 d3x3 d3x1 hg d2x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 5 ζ cm d0x0 ie d2x0 h.so h.b0 av h.q.he.2 h.q.hi un h.q.hX z0x2 jetCost z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 6 ζ d0x0 av ie h.q.hi hw her cm h.q.he.2 un h.q.hX z0x2 jetCost d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 7 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hX z0x2 jetCost z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 8 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hX z0x1 jetCost z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 9 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 ie av un d0x0 hX wax1 hg d0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 7 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie uv d0x0 hX wax1 hg d0x1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 10 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 ie av un d0x3 d0x0 wax1 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie uv d0x3 d0x0 wax1 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 11 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 ie av un d0x3 d1x0 wax1 hg xmu3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 12 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 ie un d0x3 d2x0 wax1 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 9 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 ie uv d0x3 wax1 wax0 hg d2x0
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 13 ζ hk h.q.hv.2 h.so h.q.hc h.b0 ie av un d0x1 d0x2 wax1 wax0 hg d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 10 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie uv d0x1 d0x2 wax1 wax0 h.so hg
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 14 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 ie un d0x1 d0x2 wax1 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 11 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie uv d0x1 d0x2 wax1 wax0 hg d2x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 15 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 ie av un wax3 wax2 d0x1 hg d0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 12 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie uv wax3 wax2 d0x1 hg d0x0
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 16 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 ie av un wax3 d0x0 d0x3 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 13 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie uv wax3 d0x0 d0x3 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 17 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 ie av un wax3 d1x0 d0x3 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 14 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie uv wax3 d1x0 d0x3 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 18 ζ hk h.q.hv.2 h.so h.q.hc h.b0 ie av un d0x1 wax3 d0x2 wax0 hg d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 15 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie uv d0x1 wax3 d0x2 hg wax0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 19 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 ie un d0x1 wax3 d0x2 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 16 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie uv d0x1 wax3 d0x2 wax0 hg d2x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 20 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 ie av un d0x1 d1x0 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 17 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 ie uv d0x1 d1x0 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 21 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 ie av un d0x3 d1x0 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 18 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 ie uv d0x3 d1x0 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 22 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 ie av un d0x3 d1x0 xmu3 hg wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 19 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie uv d0x3 d1x0 xmu3 hg wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 9 ζ ur hk h.b0 rv ie g0x0 h.q.hi h.so d0x1 d0x2 cm wax3
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 9 ζ ur hk h.b0 rv ie g0x0 h.q.hi h.so wax1 d0x1 cm wax2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 9 ζ ur hk h.b0 rv ie g0x0 h.q.hi h.so wax1 d0x3 cm wax2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 9 ζ ur hk h.b0 rv ie g0x0 h.q.hi h.so wax1 d0x3 cm wax2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 9 ζ ur hk h.b0 rv ie g0x0 h.q.hi h.so wax1 d0x2 cm wax2
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 15 ζ hk h.q.hv.2 h.so d0x0 av h.b0 ie cm un y hX xmu3 y3 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 16 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi ie un y rv xmu3 av y3 g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 17 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi ie un xmu3 y av y3 xmu g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 23 ζ h.so hk h.q.hi d0x0 ie h.b0 cm uv y rv xmu3 ur y3 d1x0 g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k8 15 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 16 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 25 h.so h.q.hv.1 h.q.hv.2 h.b0 h.q.ha hg d2x0 high.eq wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 20 ζ h.b0 h.so cm d2x0 g0x0 ie h.q.hv.2 av hw h.q.hX wax2 high.eq d0x2 wax0
     ·exact False.elim (WidePrice73.f5 fg73k5 7 d1x3 d1x1 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases step53 r (116) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (114) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k8 24 d3x0 high.eq h.b0 h.q.hv.1 h.q.ha h.q.hv.2 h.so hg wax0)
       ·rcases splitGap53 h.q.hp (by decide) (57) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (69) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f6 fg73k6 18 h.b0 h.so d6x0 d3x0 h.q.hv.1 h.q.hv.2 wax0)
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f9 fg73k10 9 hg la d4x0 h.q.hv.1 wax0 h.b0 h.q.ha h.q.he.2 high.eq d7x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 21 ζ d7x0 av wax0 g0x0 d3x0 d2x0 d6x0 cm high.eq h.q.hX wax1 ie d0x1
         ·exact False.elim (WidePrice73.f9 fg73k10 10 d4x0 h.q.hv.1 h.so h.q.hv.2 wax0 h.b0 d5x2 hg high.eq h.q.he.2)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f2 fg73k1 2 d6x0 d5x0 d7x0)
           ·rcases step53 k (70) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f7 fg73k7 9 d1x0 ie d4x0 h.so h.q.hv.1 h.b0 d8x0 wax0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 10 ζ h.q.he.1 d4x0 g0x0 d5x0 d8x0 cm d2x0 h.q.hX wax1 h.q.hi wax0 d0x1
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 22 ζ h.q.he.1 wax0 d5x0 h.q.hi d4x0 g0x0 d2x0 high.eq h.q.hX wax1 d6x0 cm d0x1
          ·exact False.elim (WidePrice73.f9 fg73k10 11 wax0 d1x0 h.so ie h.b0 high.eq hg d4x0 h.q.hv.1 d6x1)
          ·exact False.elim (WidePrice73.f9 fg73k10 12 h.q.he.2 h.q.hv.1 h.so high.eq h.b0 d6x2 hg d1x0 wax0)
         ·exact False.elim (WidePrice73.f9 fg73k10 13 ie h.so wax0 h.q.hv.1 hg h.b0 d5x2 high.eq d1x0 d4x0)
      ·exact False.elim (WidePrice73.f5 fg73k5 5 high.eq d2x1 d2x3 d1x0 hg wax0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 23 ζ cm h.q.hi d1x0 g0x0 h.b0 av d2x0 wax0 high.eq h.q.hX wax1 h.so ie d0x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 24 ζ cm d1x0 h.q.hi uv h.q.he.2 g0x0 wax0 high.eq h.q.hX wax1 d2x1 ie d0x1
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.q.hp (by decide) (51) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f9 fg73k10 14 h.b0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so d3x0 h.q.he.2 hg wax0)
       ·rcases step53 k (76) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 25 ζ d3x0 h.q.hv.1 high.eq h.b0 h.so g0x0 cm d0x3 d4x0 ie wax2 wax3 av wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 26 ζ d1x0 high.eq h.b0 h.q.ha hg h.q.hc d2x0 la d0x3 d4x0 wax2 wax3 av wax0
      ·exact False.elim (WidePrice73.f6 fg73k6 19 d2x3 high.eq d2x1 h.q.he.2 d1x0 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 11 ζ d1x0 h.so h.q.hv.2 g0x0 h.b0 cm d0x3 h.q.hi ie wax2 wax3 uv wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 27 ζ h.so av h.q.hv.2 high.eq h.q.hc h.b0 hg ie un wax1 wax2 d0x2 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k3 11 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 12 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k2 27 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 1 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 6 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 10 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 13 d0x0 wax0)
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
         ·rcases splitGap53 h.q.hp (by decide) (43) with d5x0|d5x0
          ·rcases step53 r (86) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f8 fg73k8 26 hg h.q.hv.2 ie d1x0 av d6x0 lm h.q.hv.1 d4x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 12 ζ cm d5x0 high.w5 d6x0 g0x0 um h.q.hX y7 d3x0 d0x1 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 28 ζ cm uv high.w5 g0x0 h.q.he.1 d5x0 d1x0 d4x0 h.q.hX y7 d0x1 wax0
         ·rcases splitGap53 h.q.hp (by decide) (42) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 29 ζ h.q.hc h.q.hv.2 h.q.ha h.q.hv.1 high.w2 d5x0 lm h.q.he.2 av h.q.hX y7 d0x1 wax0
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 k (138) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 30 ζ d7x0 cm high.eq ie d5x0 g0x0 lm h.q.he.2 d6x0 h.q.hX y7 d0x1 wax0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 13 ζ d7x0 h.q.he.1 eq7 cm g0x0 d3x0 d5x0 d6x0 h.q.hX y7 h.q.hi d0x1
           ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
            ·rcases step53 r (86) with d8x0|d8x0
             ·exact False.elim (WidePrice73.f6 fg73k6 20 hg d6x2 d5x0 h.q.hv.1 ie lm d8x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k25 31 ζ d3x0 cm d8x0 d7x0 g0x0 high.eq lm um h.q.hX y7 d0x1 wax0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 14 ζ d7x0 cm high.w5 h.q.hi g0x0 ie d3x0 um h.q.hX y7 d0x1 wax0
        ·exact False.elim (WidePrice73.f1 fg73k0 1 d3x4 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 0 ζ lm h.q.hv.2 d1x1 av h.q.hc hg h.q.he.2 un h.q.hX y7 d3x0 d0x1 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 24 ζ d1x1 d2x0 cm h.q.he.1 g0x0 h.q.hi high.eq d1x0 ut h.q.hX y7 d3x0 d0x1 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 1 ζ high.eq high.w2 h.q.hi d2x0 g0x0 cm ie uv h.q.hX y7 d2x1 d0x1 wax0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f6 fg73k6 21 hg lm d2x0 h.q.he.2 d1x1 h.q.ha d3x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 25 ζ high.eq d3x0 cm g0x0 h.q.hi d1x1 d2x0 d1x0 ut h.q.hX y7 lm d0x1 wax0
       ·exact False.elim (WidePrice73.f6 fg73k6 2 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f8 fg73k8 2 h.q.hv.1 high.eq lm ie d1x1 ay d3x0)
        ·rcases step53 k (138) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 18 ζ h.q.he.2 ya high.eq lm g0x0 d4x0 cm d3x0 d1x0 ut h.q.hX y7 ie d0x1 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 26 ζ h.q.he.1 hg d1x1 h.q.hi h.q.hc high.eq d4x0 d1x0 ut h.q.hX y7 d2x0 d0x1 eq7
       ·exact False.elim (WidePrice73.f6 fg73k6 8 d2x0 d1x1 high.w2 ie d2x1)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f8 fg73k8 13 h.q.hv.1 d1x1 ay high.eq lm ie d3x0)
        ·rcases step53 k (138) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 19 ζ h.q.he.2 cm d4x0 lm g0x0 high.eq ya d3x0 d1x0 ut h.q.hX y7 ie d0x1 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 27 ζ high.eq ie d1x1 d4x0 h.q.hc eq7 d2x0 d1x0 ut h.q.hX y7 h.q.hi d0x1 hg
       ·exact False.elim (WidePrice73.f6 fg73k6 8 d2x0 d1x1 high.w2 ie d2x1)
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 15 ζ ge8 h.q.he.2 h.q.hi ie g0x0 cm high.w2 uv h.q.hX wax1 high.w5 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 2 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 ie h.so un h.q.hX y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 3 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 ie un h.q.hX y y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 16 ζ d0x0 h.q.hi h.q.he.2 g0x1 ie g0x0 high.w2 uv h.q.hX y high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 4 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 ie h.so un h.q.hX y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 5 ζ h.q.ha h.q.hi av h.q.he.1 high.eq high.w2 h.b0 ie cm h.so d0x2 y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 17 ζ d0x0 g0x0 h.q.hi h.q.he.2 ie cm high.w2 uv h.q.hX y high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 6 ζ av high.eq h.q.he.1 high.w2 g0x1 h.b0 ie h.so un h.q.hX y y3 cm
theorem JoinG73p128x352jskipd:JRules72 .d .skip 128 ⟨177263177,177263177,-432076910,102297408,113741047,-216038455,-74965769,0,13854308,158082542,0,0,-47745035,0,0,5566088,3320919⟩ 0 579250:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 29 ζ z0x0 erz ezr h.q.hc un z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 30 ζ z0x0 erz ezr h.q.hc un z0x2 z0x3 d0x4
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 31 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k14 0 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k14 1 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k14 2 ζ un h.q.hc erz ezr h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k14 3 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz uk d0x1 z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k14 4 ζ ez kwz h.q.hc h.q.hi kz uk h.q.he.2 h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k14 5 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz uk h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 18 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.b0 h.q.hv.2 uv h.q.hX z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 7 ζ z0x0 d0x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av un h.q.hX z0x1 jetCost hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 19 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d0x0 uv h.q.hX z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 8 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d0x0 un h.q.hX z0x1 jetCost hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 20 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hc h.b0 hg h.q.hv.2 uv h.q.hX z0x2 jetCost z0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 z0x0)
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 9 ζ d0x0 d3x0 ie z0x0 ef h.b0 cm her h.so av h.q.hX z0x2 jetCost h.q.ha
      ·exact False.elim (WidePrice73.f5 fg73k5 6 d0x0 d3x3 d3x1 hg d2x0 d1x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 21 ζ cm h.q.he.2 d4x0 d3x0 h.b0 ef d2x0 h.q.hX z0x2 um jetCost z0x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 d5x0 h.q.he.2 d2x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 22 ζ h.q.he.2 cm ie h.so d3x0 h.b0 d5x0 h.q.hi uv h.q.hX z0x2 jetCost z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 10 ζ d3x0 h.so av d3x1 h.q.hv.2 h.b0 h.q.he.2 d0x0 un h.q.hX z0x2 jetCost d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 11 ζ d0x0 d3x1 h.q.hv.2 d1x0 h.so h.b0 av h.q.he.2 un h.q.hX z0x2 jetCost d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 12 ζ av d1x0 h.q.he.2 d3x1 d0x0 h.b0 h.so h.q.hv.2 un h.q.hX z0x2 jetCost d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 13 ζ d0x0 av ie h.q.hi hw her cm h.q.he.2 un h.q.hX z0x2 jetCost d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 23 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hX z0x2 jetCost z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 24 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hX z0x1 jetCost z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 28 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un d0x0 hX wax1 hg d0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 14 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv d0x0 hX wax1 hg d0x1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 29 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un d0x3 d0x0 wax1 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 15 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv d0x3 d0x0 wax1 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 30 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un d0x3 d1x0 wax1 hg xmu3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k30 31 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 h.q.he.2 un d0x3 d2x0 wax1 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 16 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 uv d0x3 wax1 wax0 hg d2x0
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 0 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av un d0x1 d0x2 wax1 wax0 hg d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 17 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi h.q.he.2 uv d0x1 d0x2 wax1 wax0 h.so hg
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 1 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 un d0x1 d0x2 wax1 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 18 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 uv d0x1 d0x2 wax1 wax0 hg d2x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 2 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un wax3 wax2 d0x1 hg d0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 19 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv wax3 wax2 d0x1 hg d0x0
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 3 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un wax3 d0x0 d0x3 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 20 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv wax3 d0x0 d0x3 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 4 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un wax3 d1x0 d0x3 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 21 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 uv wax3 d1x0 d0x3 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 5 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av un d0x1 wax3 d0x2 wax0 hg d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 22 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi h.q.he.2 uv d0x1 wax3 d0x2 hg wax0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 6 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 un d0x1 wax3 d0x2 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 23 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 uv d0x1 wax3 d0x2 wax0 hg d2x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 7 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av un d0x1 d1x0 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 24 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 uv d0x1 d1x0 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 8 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av un d0x3 d1x0 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 25 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 uv d0x3 d1x0 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 9 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un d0x3 d1x0 xmu3 hg wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 26 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 uv d0x3 d1x0 xmu3 hg wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 10 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av un d0x2 xmu3 cm wax3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 11 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 un d0x1 d0x2 wax0 av hg wax3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 27 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 uv d0x1 d0x2 wax0 hg d2x0 wax3
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 12 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un wax1 d0x1 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 28 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv wax1 d0x1 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 13 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un wax1 d0x3 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 29 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv wax1 d0x3 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 14 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un wax1 d0x3 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 30 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv wax1 d0x3 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 10 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av un d0x2 xmu3 cm wax2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 15 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 un rv d0x2 xmu av cm wax2
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 25 ζ h.q.hK hk h.q.hs d3x0 g0x0 uk wax1 d0x2 re cm wax2
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k26 31 ζ h.so hk h.q.hv.2 d1x0 g0x0 h.b0 h.q.hi h.q.he.2 uv wax1 d0x2 d4x0 cm wax2
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 0 ζ h.so h.q.hv.2 hk g0x0 h.b0 h.q.hi h.q.he.2 uv wax1 d0x2 d5x0 cm d2x0 wax2
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 26 ζ d6x0 ie h.q.hi g0x0 h.b0 h.so uv wax1 d0x2 hk cm h.q.he.2 wax2
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 20 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm un y hX xmu3 y3 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 21 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 un y rv xmu3 av y3 g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 22 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi h.q.he.2 un xmu3 y av y3 xmu g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 16 ζ h.so hk h.q.hv.2 d0x0 h.q.he.2 h.b0 cm uv y rv xmu3 re y3 d1x0 g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k8 15 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 16 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 25 h.so h.q.hv.1 h.q.hv.2 h.b0 h.q.ha hg d2x0 high.eq wax0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d4x0 h.q.he.2 d2x0)
        ·exact False.elim (WidePrice73.f7 fg73k7 10 h.q.hv.1 h.so ie h.b0 d4x0 hw h.q.hv.2 wax0)
       ·exact False.elim (WidePrice73.f8 fg73k8 27 h.so h.b0 h.q.hv.2 d3x2 high.eq hg h.q.hv.1 hw wax0)
     ·exact False.elim (WidePrice73.f5 fg73k5 7 d1x3 d1x1 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases step53 r (116) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (114) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k8 24 d3x0 high.eq h.b0 h.q.hv.1 h.q.ha h.q.hv.2 h.so hg wax0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (69) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f6 fg73k6 18 h.b0 h.so d5x0 d3x0 h.q.hv.1 h.q.hv.2 wax0)
         ·rcases step53 a (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·rcases splitGap53 h.q.hp (by decide) (57) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f9 fg73k10 9 hg la d8x0 h.q.hv.1 wax0 h.b0 h.q.ha h.q.he.2 high.eq d7x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 1 ζ h.q.he.1 wax0 av h.q.hi d8x0 g0x0 d2x0 d6x0 high.eq h.q.hX wax1 cm d0x1
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 2 ζ d7x0 av d2x0 wax0 g0x0 d3x0 d5x0 cm high.eq h.q.hX wax1 h.q.he.2 d0x1
          ·rcases step53 r (115) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f5 fg73k5 8 d7x0 wax0 d6x0 hg high.eq d5x0)
           ·rcases splitGap53 h.q.hp (by decide) (57) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f2 fg73k1 5 d8x0 d7x0 h.q.he.2)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 27 ζ d8x0 d4x0 d7x0 wax0 g0x0 h.b0 d2x0 cm h.q.hX wax1 h.so d0x1
        ·exact False.elim (WidePrice73.f8 fg73k8 28 h.q.hv.2 h.so d1x0 h.q.hv.1 wax0 h.b0 d4x2 hg high.eq)
      ·exact False.elim (WidePrice73.f5 fg73k5 5 high.eq d2x1 d2x3 d1x0 hg wax0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 28 ζ cm um d1x0 g0x0 h.b0 d2x0 wax0 h.q.hX wax1 h.so h.q.he.2 d0x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 3 ζ cm d1x0 h.q.hi uv h.q.he.2 g0x0 wax0 high.eq h.q.hX wax1 d2x1 ie d0x1
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.q.hp (by decide) (51) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f9 fg73k10 14 h.b0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so d3x0 h.q.he.2 hg wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 4 ζ d3x0 high.eq h.b0 h.q.ha cm g0x0 d2x0 ie d0x3 h.so wax2 wax3 av wax0
      ·exact False.elim (WidePrice73.f6 fg73k6 19 d2x3 high.eq d2x1 h.q.he.2 d1x0 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 29 ζ d1x0 h.so h.q.hv.2 g0x0 h.b0 cm d0x3 h.q.hi ie wax2 wax3 uv wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 5 ζ h.so av h.q.hv.2 high.eq h.q.hc h.b0 hg h.q.he.2 un wax1 wax2 d0x2 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k3 11 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 12 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k2 27 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 1 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 6 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 10 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 13 d0x0 wax0)
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 6 ζ ie cm high.eq d3x0 g0x0 lm high.w2 av h.q.he.2 h.q.hX y7 d0x1 wax0
        ·exact False.elim (WidePrice73.f1 fg73k0 1 d3x4 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 7 ζ high.eq d2x0 d1x1 lm h.q.hv.2 g0x0 cm h.q.ha av h.q.hX y7 d0x1 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 8 ζ high.eq high.w2 h.q.hi d2x0 g0x0 cm h.q.he.2 uv h.q.hX y7 d2x1 d0x1 wax0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 17 ζ cm h.q.ha lm g0x0 h.q.he.2 d1x1 d2x0 d1x0 ut h.q.hX y7 high.eq d0x1 wax0
       ·exact False.elim (WidePrice73.f6 fg73k6 2 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 18 ζ h.q.he.2 d2x0 high.eq lm g0x0 d1x1 cm d1x0 ut h.q.hX y7 ie d0x1 wax0
       ·exact False.elim (WidePrice73.f6 fg73k6 8 d2x0 d1x1 high.w2 ie d2x1)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 19 ζ h.q.he.2 cm d1x1 d2x0 g0x0 high.eq lm d1x0 ut h.q.hX y7 ie d0x1 wax0
       ·exact False.elim (WidePrice73.f6 fg73k6 8 d2x0 d1x1 high.w2 ie d2x1)
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 30 ζ ge8 h.q.he.2 h.q.hv.2 h.q.hi g0x0 high.w5 cm high.w2 h.q.hX wax1 uv d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 9 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 h.q.he.2 h.so un h.q.hX y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 10 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 h.q.he.2 un h.q.hX y y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 31 ζ d0x0 h.q.hi h.q.hv.2 g0x1 h.q.he.2 high.w5 g0x0 high.w2 h.q.hX y uv y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 11 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 h.q.he.2 h.so un h.q.hX y y3 g0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f6 fg73k6 22 h.q.he.2 h.q.hv.2 d2x0 h.q.ha lm g0x0 h.q.hv.1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 12 ζ g0x0 h.so d1x0 ie high.eq d2x0 h.b0 cm h.q.he.1 av d0x2 y y3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (128) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f7 fg73k7 11 d2x0 h.q.hv.2 d1x1 high.eq d1x0 h.q.he.2 g0x0 high.w2)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 13 ζ d2x0 g0x1 h.q.hv.2 high.eq g0x0 ie h.q.hi uv d0x2 y d1x1 y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 0 ζ d0x0 g0x0 h.q.hi h.q.hv.2 h.q.he.2 high.w5 cm high.w2 h.q.hX y uv y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 14 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so un h.q.hX y y3 cm
theorem JoinG73p128x353jskipd:JRules72 .d .skip 128 ⟨463296,463296,-1131904,270176,295776,-565952,-193120,0,31497,0,0,51328,-125975,0,0,14206,8845⟩ 0 1876:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 1 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 2 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x2 z0x3 d0x4
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 3 ζ h.pay.pole.1 ezr h.q.hc erz un h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 4 ζ h.pay.pole.1 ezr h.q.hc erz un h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 5 ζ h.pay.pole.1 ezr h.q.hc erz un h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 6 ζ h.pay.pole.1 ezr h.q.hc erz un h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 7 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz ut d0x1 z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 8 ζ ez kwz h.q.hc h.q.hi kz ut h.q.he.2 h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k19 9 ζ h.q.he.2 ez kwz h.q.hc h.q.hi kz ut h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 15 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.b0 h.q.hv.2 ut h.q.hX z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 20 ζ z0x0 d0x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av h.pay.pole.1 un h.q.hX z0x1 jetCost hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 16 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d0x0 ut h.q.hX z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 21 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d0x0 h.pay.pole.1 un h.q.hX z0x1 jetCost hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 17 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hc h.b0 hg h.q.hv.2 ut h.q.hX z0x2 jetCost z0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 z0x0)
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 k (64) with d5x0|d5x0
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 18 ζ her h.b0 ef d8x0 d4x0 cm d3x0 d5x0 ut h.q.hX z0x2 jetCost z0x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 19 ζ h.q.he.2 d3x0 hw her d8x0 d4x0 cm ut h.q.hX z0x2 jetCost z0x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f9 fg73k10 15 d7x0 h.q.hv.1 d0x0 d8x0 d5x0 h.b0 hg h.so ya z0x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 20 ζ cm d3x0 her d8x0 d4x0 hw ut h.q.hX z0x2 h.q.he.2 jetCost z0x0
         ·exact False.elim (WidePrice73.f4 fg73k4 2 d0x0 d6x2 hw hg d2x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 21 ζ d3x0 her h.q.hi d4x0 h.q.he.2 cm d5x0 ut h.q.hX z0x2 jetCost d1x0
       ·exact False.elim (WidePrice73.f2 fg73k1 6 d4x0 gr d2x0)
       ·exact False.elim (WidePrice73.f2 fg73k1 7 gr d2x0 d4x0)
       ·exact False.elim (WidePrice73.f2 fg73k1 8 gr d2x0 d4x0)
      ·exact False.elim (WidePrice73.f5 fg73k5 6 d0x0 d3x3 d3x1 hg d2x0 d1x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 3 d6x0 h.q.he.2 d2x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 22 ζ cm d6x0 d4x0 h.so d3x0 h.b0 ut h.q.hX z0x2 h.q.he.2 jetCost z0x0
        ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 9 h.q.he.2 d2x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 23 ζ cm d4x0 h.q.he.2 d6x0 d5x0 d3x0 h.b0 h.so h.q.hX z0x2 um jetCost z0x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 d5x0 h.q.he.2 d2x0)
        ·rcases step53 k (66) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f6 fg73k6 23 ie h.q.hi d6x0 d4x3 d5x0 d4x0 z0x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 24 ζ h.q.he.2 cm ie d6x0 d3x0 d5x0 h.q.hi ut h.q.hX z0x2 jetCost d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 22 ζ d3x0 h.so av d3x1 h.q.hv.2 h.b0 h.q.he.2 d0x0 h.pay.pole.1 un h.q.hX z0x2 jetCost d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 23 ζ d0x0 d3x1 h.q.hv.2 d1x0 h.so h.b0 av h.q.he.2 h.pay.pole.1 un h.q.hX z0x2 jetCost d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 24 ζ av d1x0 h.q.he.2 d3x1 d0x0 h.b0 h.so h.q.hv.2 h.pay.pole.1 un h.q.hX z0x2 jetCost d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 25 ζ d0x0 av ie h.q.hi hw her cm h.q.he.2 h.pay.pole.1 un h.q.hX z0x2 jetCost d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 25 ζ hw ie h.q.he.2 her gr ut cm h.q.hi h.q.hX z0x2 jetCost z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 26 ζ hw ie h.q.he.2 her gr cm h.q.hi ut h.q.hX z0x1 jetCost z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 23 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x0 hX wax1 hg d0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 26 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut d0x0 hX wax1 hg d0x1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 24 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d0x0 wax1 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 27 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut d0x3 d0x0 wax1 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 25 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d1x0 wax1 hg xmu3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 26 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un d0x3 d2x0 wax1 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 28 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 ut d0x3 wax1 wax0 hg d2x0
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 27 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x1 d0x2 wax1 wax0 hg d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 29 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi h.q.he.2 ut d0x1 d0x2 wax1 wax0 h.so hg
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 28 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un d0x1 d0x2 wax1 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 30 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut d0x1 d0x2 wax1 wax0 hg d2x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 29 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 wax2 d0x1 hg d0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k31 31 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut wax3 wax2 d0x1 hg d0x0
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 30 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d0x0 d0x3 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 0 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut wax3 d0x0 d0x3 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k34 31 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d1x0 d0x3 hg xmu3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 1 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 ut wax3 d1x0 d0x3 hg xmu3
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 0 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x1 wax3 d0x2 wax0 hg d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 2 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi h.q.he.2 ut d0x1 wax3 d0x2 hg wax0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 1 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un d0x1 wax3 d0x2 wax0 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 3 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut d0x1 wax3 d0x2 wax0 hg d2x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 2 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x1 d1x0 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 4 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 ut d0x1 d1x0 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 3 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d1x0 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 5 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 ut d0x3 d1x0 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 4 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d1x0 xmu3 hg wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 6 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 ut d0x3 d1x0 xmu3 hg wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 5 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x2 xmu3 cm wax3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 6 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un d0x1 d0x2 wax0 av hg wax3
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 7 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 ut d0x1 d0x2 wax0 hg d2x0 wax3
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 7 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax1 d0x1 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut wax1 d0x1 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 8 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax1 d0x3 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 9 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut wax1 d0x3 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 9 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax1 d0x3 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 10 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 ut wax1 d0x3 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 5 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x2 xmu3 cm wax2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 10 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 un rv d0x2 xmu av cm wax2
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 11 ζ h.so hk h.q.hv.2 h.q.hi d1x0 g0x0 h.b0 h.q.he.2 ut wax1 d0x2 d3x0 cm wax2
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 12 ζ h.so h.q.he.2 d4x0 hk g0x0 h.b0 h.q.hv.2 ut wax1 d0x2 d5x0 cm d2x0 wax2
         ·rcases step53 k (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 27 ζ re h.q.hv.1 d7x0 hk g0x0 h.b0 h.so ut wax1 d0x2 cm d6x0 wax2
           ·rcases step53 k (-1) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f7 fg73k7 12 hk re h.q.hv.2 ie h.b0 d8x0 h.so h.q.hv.1)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 28 ζ d8x0 re ie g0x0 hk ut wax1 d0x2 d7x0 cm h.q.he.2 wax2
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 29 ζ hk re d4x0 g0x0 h.q.hi ut wax1 d0x2 d6x0 cm h.q.he.2 wax2
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 13 ζ h.so h.q.hv.2 hk g0x0 h.b0 h.q.hi h.q.he.2 ut wax1 d0x2 d5x0 cm d2x0 wax2
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 0 vr h.q.he.2 d6x0)
          ·rcases step53 k (2) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f6 fg73k6 24 d4x3 d6x0 d7x0 h.q.hi ie hk d4x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 30 ζ d6x0 h.q.he.2 g0x0 hk d4x0 h.q.hi wax1 d0x2 d7x0 cm ut wax2
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k36 1 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm h.pay.pole.1 un y hX xmu3 y3 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k36 2 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un y rv xmu3 av y3 g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k36 3 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un xmu3 y av y3 xmu g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 11 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.b0 cm ut y rv xmu3 y3 d1x0 g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k8 15 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k8 16 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k8 25 h.so h.q.hv.1 h.q.hv.2 h.b0 h.q.ha hg d2x0 high.eq wax0)
      ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x0 h.q.he.2 d2x0)
       ·exact False.elim (WidePrice73.f7 fg73k7 10 h.q.hv.1 h.so ie h.b0 d3x0 hw h.q.hv.2 wax0)
     ·exact False.elim (WidePrice73.f5 fg73k5 7 d1x3 d1x1 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases step53 r (116) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (114) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k8 24 d3x0 high.eq h.b0 h.q.hv.1 h.q.ha h.q.hv.2 h.so hg wax0)
       ·rcases step53 k (69) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k6 18 h.b0 h.so d4x0 d3x0 h.q.hv.1 h.q.hv.2 wax0)
        ·rcases step53 a (0) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·rcases step53 r (115) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f8 fg73k8 29 d7x0 d6x0 wax0 h.b0 h.q.hv.1 h.q.ha hg high.eq h.so)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 14 ζ h.q.hi d7x0 h.q.he.2 g0x0 d2x0 d5x0 wax0 high.eq ut h.q.hX wax1 cm d0x1
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k27 31 ζ d6x0 d2x0 wax0 g0x0 d3x0 d4x0 cm ut h.q.hX wax1 h.q.he.2 d0x1
         ·rcases step53 r (115) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f5 fg73k5 8 d6x0 wax0 d5x0 hg high.eq d4x0)
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 0 ζ d8x0 d6x0 h.b0 d2x0 g0x0 d7x0 h.q.he.2 cm h.q.hX wax1 h.so wax0 d0x1
            ·exact False.elim (WidePrice73.f5 fg73k5 9 d8x2 d4x0 d1x0 hg high.eq wax0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 15 ζ h.q.hi d6x0 wax0 g0x0 d2x0 cm high.eq ut h.q.hX wax1 d7x0 h.q.he.2 d0x1
           ·rcases splitGap53 h.q.hp (by decide) (57) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f2 fg73k1 10 h.q.he.2 d8x0 d6x0)
            ·exact False.elim (WidePrice73.f9 fg73k10 16 wax0 ie h.so d1x0 h.b0 high.eq hg d8x0 h.q.hv.1 d7x1)
           ·exact False.elim (WidePrice73.f9 fg73k10 17 h.so high.eq h.q.he.2 h.b0 d7x2 hg h.q.hv.1 d1x0 wax0)
      ·exact False.elim (WidePrice73.f5 fg73k5 5 high.eq d2x1 d2x3 d1x0 hg wax0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 1 ζ cm d1x0 g0x0 h.b0 d2x0 wax0 ut h.q.hX wax1 h.so h.q.he.2 d0x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 16 ζ cm d1x0 h.q.hi h.q.he.2 g0x0 wax0 high.eq ut h.q.hX wax1 d2x1 ie d0x1
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.q.hp (by decide) (51) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f9 fg73k10 14 h.b0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so d3x0 h.q.he.2 hg wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 2 ζ d3x0 h.b0 h.q.he.2 cm g0x0 d2x0 d0x3 h.so ut wax2 wax3 wax0
      ·exact False.elim (WidePrice73.f6 fg73k6 19 d2x3 high.eq d2x1 h.q.he.2 d1x0 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 3 ζ d1x0 h.so h.q.hv.2 g0x0 h.b0 cm d0x3 h.q.hi h.q.he.2 ut wax2 wax3 wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 17 ζ h.so av h.q.hv.2 high.eq h.q.hc h.b0 hg h.q.he.2 h.pay.pole.1 un wax1 wax2 d0x2 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k3 11 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 12 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k2 27 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 1 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 6 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 10 d0x0 wax0)
     ·exact False.elim (WidePrice73.f3 fg73k3 13 d0x0 wax0)
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 18 ζ av h.q.hv.2 high.w2 h.q.he.2 g0x0 lm cm high.eq d1x0 d2x0 h.q.hX y7 d0x1 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x4)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 19 ζ high.eq d2x0 h.q.ha lm h.q.hv.2 g0x0 cm h.q.he.2 ut h.q.hX y7 d0x1 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 20 ζ high.eq high.w2 h.q.hi d2x0 g0x0 cm h.q.he.2 ut h.q.hX y7 d2x1 d0x1 wax0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 21 ζ cm h.q.ha lm g0x0 h.q.he.2 d1x1 d2x0 ut h.q.hX y7 high.eq d0x1 wax0
       ·exact False.elim (WidePrice73.f6 fg73k6 2 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 22 ζ h.q.he.2 d1x2 high.eq lm g0x0 d1x1 cm ut h.q.hX y7 ie d0x1 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 23 ζ h.q.he.2 cm d1x1 d1x2 g0x0 high.eq lm ut h.q.hX y7 ie d0x1 wax0
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 4 ζ ge8 h.q.he.2 h.q.hv.2 h.q.hi g0x0 high.w5 cm high.w2 ut h.q.hX wax1 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 24 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hX y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 25 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 h.q.he.2 h.pay.pole.1 un h.q.hX y y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 5 ζ d0x0 h.q.hi h.q.hv.2 g0x1 h.q.he.2 high.w5 g0x0 high.w2 ut h.q.hX y y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 26 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hX y y3 g0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f6 fg73k6 22 h.q.he.2 h.q.hv.2 d2x0 h.q.ha lm g0x0 h.q.hv.1)
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 11 d3x0 d5x0 d4x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 12 ζ ay d5x0 d6x0 high.eq d2x0 g0x0 h.b0 h.q.hi d1x0 h.so d0x2 y cm y3 d0x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (256) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f9 fg73k10 18 d7x0 ya h.so d8x0 h.q.hv.1 h.b0 high.eq g0x0 d6x0 d0x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k35 13 ζ d8x0 d5x0 h.q.he.2 high.eq h.q.hi g0x1 d1x0 cm d6x0 ya d0x2 y y3 d0x0
          ·rcases step53 k (255) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f8 fg73k8 30 h.q.hv.1 high.eq h.q.hv.2 d8x0 g0x0 lm ie d0x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 6 ζ d2x0 d5x0 h.q.he.2 g0x0 h.q.hv.2 cm d8x0 d0x2 y d7x0 y3 d0x0
       ·rcases step53 k (255) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f9 fg73k10 19 ie d4x2 h.q.hv.2 lm h.so h.b0 high.eq h.q.hv.1 d5x0 d0x0)
        ·rcases step53 r (257) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f5 fg73k5 10 d5x0 d4x2 high.eq d6x0 g0x0 d0x0)
         ·rcases splitGap53 h.q.hp (by decide) (128) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f2 fg73k1 12 h.q.he.2 d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 7 ζ g0x0 d7x0 h.b0 d3x0 uv h.q.he.2 cm h.so d0x2 y d4x0 y3 d0x0
      ·rcases h.mains60 high with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 11 d4x0 d6x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 27 ζ d6x0 high.eq d1x0 d2x0 g0x0 h.b0 h.q.hi cm h.so d0x2 y d3x0 y3 d0x0
        ·exact False.elim (WidePrice73.f1 fg73k0 5 d5x2 d3x0)
       ·rcases step53 r (256) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 28 ζ ie cm av h.q.ha d2x0 high.eq h.b0 h.so d5x0 h.pay.pole.1 d1x0 d0x2 y y3 d0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 29 ζ d2x0 g0x0 h.q.hi ut high.eq cm d5x0 d1x0 d0x2 y d3x0 y3 d0x0
       ·rcases step53 k (256) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f9 fg73k10 20 h.so high.eq d5x0 d2x0 d4x1 lm g0x0 h.b0 d3x0 d0x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 8 ζ g0x0 h.q.he.2 d5x0 d0x0 d1x0 cm h.q.hi ut d0x2 y y3 d2x0
       ·exact False.elim (WidePrice73.f7 fg73k7 13 h.q.hv.1 lm ie high.eq d4x1 d3x0)
       ·exact False.elim (WidePrice73.f7 fg73k7 14 h.q.hv.1 high.eq ie d4x1 lm d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 30 ζ d3x2 g0x0 d3x1 h.q.hv.2 high.eq cm d1x0 ut d0x2 y ie y3 d0x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 13 d4x0 d3x1 ay)
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (256) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f8 fg73k8 31 h.so d5x0 h.q.hv.1 d3x1 h.b0 d0x0 g0x0 high.eq d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k32 31 ζ h.q.he.2 high.eq d6x0 g0x1 d3x1 d1x0 cm ut d0x2 y h.q.hi y3 d0x0
        ·rcases step53 k (255) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f8 fg73k9 0 lm high.eq ie h.q.hv.2 d0x0 h.q.hv.1 g0x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 9 ζ d1x0 d2x0 g0x0 h.q.he.2 d6x0 cm ut d0x2 y d5x0 y3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (128) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f7 fg73k7 11 d2x0 h.q.hv.2 d1x1 high.eq d1x0 h.q.he.2 g0x0 high.w2)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k33 0 ζ d2x0 g0x1 h.q.hv.2 high.eq g0x0 ie h.q.hi ut d0x2 y d1x1 y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k28 10 ζ d0x0 g0x0 h.q.hi h.q.hv.2 h.q.he.2 high.w5 cm high.w2 ut h.q.hX y y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k33 1 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hX y y3 cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
