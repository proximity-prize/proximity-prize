import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r2:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r4:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r5:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r6:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r7:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 70))
private noncomputable def fg73r9:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fg73r10:FQ.R:=.eq (.v 0) (.mul (2) (.k 128))
private noncomputable def fg73r11:FQ.R:=.eq (.v 0) (.mul (3) (.k 128))
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.k 128)) (.v 0)
private noncomputable def fg73r13:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r14:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r15:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 128)
private noncomputable def fg73r17:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r18:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul (2) (.k 70))
private noncomputable def fg73r19:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r20:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r21:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 5)) (.add (.v 3) (.v 2))
private noncomputable def fg73r22:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def fg73r23:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r24:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r25:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 3)
private noncomputable def fg73r26:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 3))
private noncomputable def fg73r27:FQ.R:=.le (.v 2) (.k 86)
private noncomputable def fg73r28:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r29:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r30:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r31:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r32:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r33:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r34:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.mul (4) (.v 0)))
private noncomputable def fg73r35:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 2)) (.v 1)) (.k 1)) (.v 4)) (.v 5)) (.k 0)
private noncomputable def fg73r36:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r37:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r38:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r39:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 2)
private noncomputable def fg73r40:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r41:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r42:FQ.R:=.le (.sub (.v 3) (.v 2)) (.mul (2) (.k 84))
private noncomputable def fg73r43:FQ.R:=.eq (.v 4) (.mul (2) (.k 128))
private noncomputable def fg73r44:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r45:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r46:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.k 0)
private noncomputable def fg73r47:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 0)))
private noncomputable def fg73r48:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 3)
private noncomputable def fg73r49:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r50:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 0)
private noncomputable def fg73r51:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r52:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r53:FQ.R:=.le (.v 5) (.k 83)
private noncomputable def fg73r54:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 6))) (.mul (5) (.k 128))
private noncomputable def fg73r56:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r57:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def fg73r58:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r59:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r60:FQ.R:=.le (.v 5) (.neg (.k 1))
private noncomputable def fg73r61:FQ.R:=.eq (.v 5) (.sub (.v 3) (.v 6))
private noncomputable def fg73r62:FQ.R:=.le (.v 1) (.k 171)
private noncomputable def fg73r63:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r64:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def fg73r65:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 4))) (.v 5))
private noncomputable def fg73r66:FQ.R:=.eq (.v 6) (.mul (2) (.k 128))
private noncomputable def fg73r67:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def fg73r68:FQ.R:=.le (.sub (.v 2) (.v 3)) (.v 2)
private noncomputable def fg73r69:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 0))) (.v 5))
private noncomputable def fg73r70:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r71:FQ.R:=.le (.sub (.v 4) (.v 6)) (.v 4)
private noncomputable def fg73r72:FQ.R:=.le (.v 2) (.k 171)
private noncomputable def fg73r73:FQ.R:=.eq (.v 3) (.mul (2) (.k 128))
private noncomputable def fg73r74:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fg73r75:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r76:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r77:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r78:FQ.R:=.le (.v 2) (.k 140)
private noncomputable def fg73r79:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r80:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r81:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r82:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r83:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r85:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r86:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r88:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r89:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r90:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r91:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r92:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r93:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r94:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r96:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def fg73r97:FQ.R:=.le (.add (.v 1) (.v 2)) (.v 3)
private noncomputable def fg73r98:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r99:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 6)
private noncomputable def fg73r100:FQ.R:=.le (.v 7) (.k 86)
private noncomputable def fg73r101:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 7)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 6) (.v 1))) (.v 3))
private noncomputable def fg73r102:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r103:FQ.R:=.le (.sub (.v 4) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r104:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 6))
private noncomputable def fg73r105:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.k 0)
private noncomputable def fg73r106:FQ.R:=.le (.sub (.v 3) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r107:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 7)))
private noncomputable def fg73r108:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 6)
private noncomputable def fg73r109:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fg73r110:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 1))
private noncomputable def fg73r111:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 7))) (.v 3))
private noncomputable def fg73r112:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 3)
private noncomputable def fg73r113:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 0))
private noncomputable def fg73r114:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def fg73r115:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 85))
private noncomputable def fg73r116:FQ.R:=.eq (.v 5) (.mul (2) (.k 128))
private noncomputable def fg73r117:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fg73r118:FQ.R:=.le (.add (.v 1) (.mul (3) (.v 7))) (.v 6)
private noncomputable def fg73r119:FQ.R:=.le (.sub (.v 2) (.mul (2) (.v 7))) (.mul (4) (.k 0))
private noncomputable def fg73r120:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r121:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r122:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 7)))
private noncomputable def fg73r123:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 6)) (.k 1)) (.v 4)) (.v 2)) (.k 0)
private noncomputable def fg73r124:FQ.R:=.le (.add (.v 3) (.v 5)) (.v 4)
private noncomputable def fg73r125:FQ.R:=.le (.sub (.v 2) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r126:FQ.R:=.le (.v 6) (.k 180)
private noncomputable def fg73r127:FQ.R:=.le (.add (.v 3) (.v 5)) (.k 1)
private noncomputable def fg73r128:FQ.R:=.eq (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r129:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r130:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 7)))
private noncomputable def fg73r131:FQ.R:=.le (.add (.v 4) (.v 5)) (.v 2)
private noncomputable def fg73r132:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 0))
private noncomputable def fg73r133:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 2))
private noncomputable def fg73r134:FQ.R:=.le (.v 7) (.k 180)
private noncomputable def fg73r135:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 6)))
private noncomputable def fg73r136:FQ.R:=.le (.add (.v 4) (.v 5)) (.k 1)
private noncomputable def fg73r137:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fg73r138:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 4))) (.v 7)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r139:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r140:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r141:FQ.R:=.le (.sub (.v 2) (.v 8)) (.mul (2) (.k 70))
private noncomputable def fg73r142:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r143:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r144:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fg73r145:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 7)
private noncomputable def fg73r146:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 8)) (.v 6)) (.v 5))
private noncomputable def fg73r147:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fg73r148:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 5) (.v 7))
private noncomputable def fg73r149:FQ.R:=.le (.v 5) (.k 116)
private noncomputable def fg73r150:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r151:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 2))
private noncomputable def fg73r152:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 2)
private noncomputable def fg73r153:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 8)) (.v 4)) (.sub (.add (.mul (3) (.v 8)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r154:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r155:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r156:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul (96128) (.sub (.v 0) (.v 1))) (.mul (-261760) (.v 2))) (.mul (59208) (.v 3))) (.mul (71672) (.sub (.v 4) (.v 5)))) (.mul (-130880) (.v 6))) (.mul (-36920) (.sub (.v 7) (.v 5)))) (.mul (3632) (.v 8))) (.mul (3547) (.v 9))) (.mul (2626) (.v 10))) (.k 0)
private noncomputable def fg73r157:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r158:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r159:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r160:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r161:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r162:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r163:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r164:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r165:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r166:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r167:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r168:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r169:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r170:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r171:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r172:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r173:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r174:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r175:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r176:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r177:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r178:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r179:FQ.R:=.le (.neg (.k 128)) (.v 9)
private noncomputable def fg73r180:FQ.R:=.le (.mul (-4) (.k 128)) (.v 10)
private noncomputable def fg73r181:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r182:FQ.R:=.le (.mul (-8) (.k 128)) (.v 10)
private noncomputable def fg73r183:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r184:FQ.R:=.le (.mul (-12) (.k 128)) (.v 10)
private noncomputable def fg73r185:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r186:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r187:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r188:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 10)
private noncomputable def fg73r189:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r190:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r191:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul (192256) (.sub (.v 0) (.v 1))) (.mul (-520704) (.v 2))) (.mul (116764) (.v 3))) (.mul (143588) (.sub (.v 4) (.v 5)))) (.mul (-260352) (.v 6))) (.mul (-75492) (.sub (.v 7) (.v 5)))) (.mul (8688) (.v 8))) (.mul (6321) (.v 9))) (.mul (5342) (.v 10))) (.k 0)
private noncomputable def fg73r192:FQ.R:=.le (.sub (.v 11) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r193:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r194:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r195:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r196:FQ.R:=.le (.v 3) (.sub (.v 11) (.mul (2) (.v 7)))
private noncomputable def fg73r197:FQ.R:=.eq (.v 11) (.k 1)
private noncomputable def fg73r198:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (96128) (.sub (.v 0) (.v 1))) (.mul (-261760) (.v 2))) (.mul (59208) (.v 3))) (.mul (71672) (.sub (.v 4) (.v 5)))) (.mul (-130880) (.v 6))) (.mul (-36920) (.sub (.v 7) (.v 5)))) (.mul (3632) (.v 8))) (.mul (261760) (.v 6))) (.mul (-37822) (.v 9))) (.mul (3547) (.v 10))) (.mul (2626) (.v 11))) (.k 0)
private noncomputable def fg73r199:FQ.R:=.le (.sub (.mul (2) (.v 9)) (.v 0)) (.v 4)
private noncomputable def fg73r200:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r201:FQ.R:=.le (.neg (.k 128)) (.v 10)
private noncomputable def fg73r202:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 11)
private noncomputable def fg73r203:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r204:FQ.R:=.le (.k 128) (.v 9)
private noncomputable def fg73r205:FQ.R:=.le (.mul (-12) (.k 128)) (.v 11)
private noncomputable def fg73r206:FQ.R:=.le (.sub (.v 9) (.k 128)) (.v 8)
private noncomputable def fg73r207:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 4)
private noncomputable def fg73r208:FQ.R:=.eq (.v 9) (.k 128)
private noncomputable def fg73r209:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 70))
private noncomputable def fg73r210:FQ.R:=.le (.mul (2) (.add (.k 70) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r211:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r212:FQ.R:=.le (.v 9) (.v 4)
private noncomputable def fg73r213:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 11)
private noncomputable def fg73r214:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r215:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r216:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r217:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r218:FQ.R:=.le (.mul (-4) (.k 128)) (.v 11)
private noncomputable def fg73r219:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r220:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r221:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r222:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r223:FQ.R:=.le (.mul (4) (.v 9)) (.v 10)
private noncomputable def fg73r224:FQ.R:=.le (.mul (9) (.k 128)) (.v 11)
private noncomputable def fg73r225:FQ.R:=.le (.mul (4) (.k 128)) (.v 10)
private noncomputable def fg73r226:FQ.R:=.le (.v 3) (.k 70)
private noncomputable def fg73r227:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r228:FQ.R:=.le (.mul (-6) (.k 128)) (.v 11)
private noncomputable def fg73r229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r230:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def fg73r231:FQ.R:=.le (.mul (0) (.k 128)) (.v 11)
private noncomputable def fg73r232:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r233:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r234:FQ.R:=.le (.add (.k 91) (.k 1)) (.v 4)
private noncomputable def fg73r235:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def fg73r236:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 9)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r237:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def fg73r238:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r239:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r240:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r241:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r242:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (253144992255232) (.sub (.v 0) (.v 1))) (.mul (-697608520041216) (.v 2))) (.mul (156991971536848) (.v 3))) (.mul (191812288483760) (.sub (.v 4) (.v 5)))) (.mul (-348804260020608) (.v 6))) (.mul (-96153020718384) (.sub (.v 7) (.v 5)))) (.mul (3956261350983) (.v 8))) (.mul (47829633882688) (.v 9))) (.mul (9405457066810) (.v 10))) (.mul (6966210141352) (.v 11))) (.k 0)
private noncomputable def fg73r243:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r244:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r245:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r246:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def fg73r247:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r248:FQ.R:=.le (.mul (-8) (.k 128)) (.v 11)
private noncomputable def fg73r249:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def fg73r250:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (192256) (.sub (.v 0) (.v 1))) (.mul (-520704) (.v 2))) (.mul (116764) (.v 3))) (.mul (143588) (.sub (.v 4) (.v 5)))) (.mul (-260352) (.v 6))) (.mul (-75492) (.sub (.v 7) (.v 5)))) (.mul (8688) (.v 8))) (.mul (520704) (.v 6))) (.mul (-73362) (.v 9))) (.mul (6321) (.v 10))) (.mul (5342) (.v 11))) (.k 0)
private noncomputable def fg73r251:FQ.R:=.le (.add (.k 138) (.k 1)) (.v 3)
private noncomputable def fg73r252:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 128))
private noncomputable def fg73r253:FQ.R:=.le (.add (.sub (.v 11) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r254:FQ.R:=.le (.v 12) (.k 0)
private noncomputable def fg73r255:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 11))
private noncomputable def fg73r256:FQ.R:=.le (.mul (2) (.v 5)) (.v 12)
private noncomputable def fg73r257:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r258:FQ.R:=.le (.add (.mul (2) (.v 9)) (.v 12)) (.add (.v 7) (.v 4))
private noncomputable def fg73r259:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r260:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 12)
private noncomputable def fg73r261:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def fg73r262:FQ.R:=.eq (.v 8) (.v 9)
private noncomputable def fg73r263:FQ.R:=.eq (.v 9) (.mul (2) (.k 128))
private noncomputable def fg73r264:FQ.R:=.le (.mul (2) (.v 9)) (.mul (3) (.v 8))
private noncomputable def fg73r265:FQ.R:=.eq (.v 9) (.mul (3) (.k 128))
private noncomputable def fg73r266:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r267:FQ.R:=.le (.mul (4) (.k 128)) (.v 9)
private noncomputable def fg73r268:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 12)
private noncomputable def fg73r269:FQ.R:=.le (.v 12) (.k 128)
private noncomputable def fg73r270:FQ.R:=.le (.mul (-5) (.k 128)) (.v 11)
private noncomputable def fg73r271:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 10)
private noncomputable def fg73r272:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r273:FQ.R:=.le (.v 12) (.mul (2) (.k 128))
private noncomputable def fg73r274:FQ.R:=.le (.mul (2) (.k 128)) (.v 10)
private noncomputable def fg73r275:FQ.R:=.le (.v 12) (.sub (.mul (4) (.v 9)) (.k 128))
private noncomputable def fg73r276:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r277:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def fg73r278:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 12)) (.v 4))
private noncomputable def fg73r279:FQ.R:=.le (.mul (-9) (.k 128)) (.v 11)
private noncomputable def fg73r280:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r281:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def fg73r282:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def fg73r283:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fg73r284:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def fg73r285:FQ.R:=.le (.mul (-3) (.k 128)) (.v 11)
private noncomputable def fg73r286:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r287:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r288:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def fg73r289:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r290:FQ.R:=.le (.v 4) (.k 91)
private noncomputable def fg73r291:FQ.R:=.le (.sub (.v 12) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r292:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r293:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def fg73r294:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r295:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r296:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def fg73r297:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r298:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r299:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r300:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r301:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r302:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r303:FQ.R:=.le (.v 3) (.sub (.v 12) (.mul (2) (.v 7)))
private noncomputable def fg73r304:FQ.R:=.le (.add (.sub (.v 12) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r305:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 12))
private noncomputable def fg73r306:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (253144992255232) (.sub (.v 0) (.v 1))) (.mul (-697608520041216) (.v 2))) (.mul (156991971536848) (.v 3))) (.mul (191812288483760) (.sub (.v 4) (.v 5)))) (.mul (-348804260020608) (.v 6))) (.mul (-96153020718384) (.sub (.v 7) (.v 5)))) (.mul (3956261350983) (.v 8))) (.mul (-58855677372672) (.v 6))) (.mul (47829633882688) (.v 9))) (.mul (-97880214307940) (.v 10))) (.mul (9405457066810) (.v 11))) (.mul (6966210141352) (.v 12))) (.k 0)
private noncomputable def fg73r307:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r308:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fg73r309:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r310:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def fg73r311:FQ.R:=.le (.mul (-12) (.k 128)) (.v 12)
private noncomputable def fg73r312:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 8)
private noncomputable def fg73r313:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def fg73r314:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r315:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 12)
private noncomputable def fg73r316:FQ.R:=.le (.mul (-4) (.k 128)) (.v 12)
private noncomputable def fg73r317:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r318:FQ.R:=.le (.mul (9) (.k 128)) (.v 12)
private noncomputable def fg73r319:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r320:FQ.R:=.eq (.v 10) (.mul (2) (.k 128))
private noncomputable def fg73r321:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r322:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r323:FQ.R:=.le (.mul (-3) (.k 128)) (.v 12)
private noncomputable def fg73r324:FQ.R:=.le (.v 12) (.mul (3) (.k 128))
private noncomputable def fg73r325:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 12))) (.v 11)
private noncomputable def fg73r326:FQ.R:=.le (.mul (2) (.k 128)) (.v 9)
private noncomputable def fg73r327:FQ.R:=.le (.v 3) (.k 138)
private noncomputable def fg73r328:FQ.R:=.le (.sub (.v 11) (.v 12)) (.mul (2) (.k 0))
private noncomputable def fg73r329:FQ.R:=.le (.v 11) (.add (.k 1) (.sub (.v 11) (.v 12)))
private noncomputable def fg73r330:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def fg73r331:FQ.R:=.le (.mul (2) (.v 5)) (.v 13)
private noncomputable def fg73r332:FQ.R:=.le (.v 13) (.k 128)
private noncomputable def fg73r333:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 13)
private noncomputable def fg73r334:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 12) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 13)
private noncomputable def fg73r335:FQ.R:=.le (.v 13) (.mul (2) (.k 128))
private noncomputable def fg73r336:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 10)
private noncomputable def fg73r337:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 13))) (.v 11)
private noncomputable def fg73r338:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r339:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.k 0)
private noncomputable def fg73r340:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 0))
private noncomputable def fg73r341:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def fg73r342:FQ.R:=.le (.sub (.v 12) (.v 13)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r343:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def fg73r344:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fg73r345:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r346:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r347:FQ.R:=.eq (.v 10) (.mul (3) (.k 128))
private noncomputable def fg73r348:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r349:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 13)
private noncomputable def fg73r350:FQ.R:=.le (.mul (-5) (.k 128)) (.v 12)
private noncomputable def fg73r351:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 11)
private noncomputable def fg73r352:FQ.R:=.le (.mul (4) (.v 10)) (.v 11)
private noncomputable def fg73r353:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r354:FQ.R:=.le (.v 13) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def fg73r355:FQ.R:=.le (.v 13) (.mul (3) (.k 128))
private noncomputable def fg73r356:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fg73r357:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 13)) (.v 4))
private noncomputable def fg73r358:FQ.R:=.le (.mul (-9) (.k 128)) (.v 12)
private noncomputable def fg73r359:FQ.R:=.le (.v 4) (.k 115)
private noncomputable def fg73r360:FQ.R:=.le (.mul (-6) (.k 128)) (.v 12)
private noncomputable def fg73r361:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 4)
private noncomputable def fg73r362:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fg73r363:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def fg73r364:FQ.R:=.le (.mul (0) (.k 128)) (.v 12)
private noncomputable def fg73r365:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r366:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 13)
private noncomputable def fg73r367:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fg73r368:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fg73r369:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fg73r370:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r371:FQ.R:=.le (.mul (-8) (.k 128)) (.v 12)
private noncomputable def fg73r372:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r373:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fg73r374:FQ.R:=.le (.add (.k 171) (.k 1)) (.v 4)
private noncomputable def fg73r375:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 3)
private noncomputable def fg73r376:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 128))
private noncomputable def fg73r377:FQ.R:=.le (.v 14) (.k 128)
private noncomputable def fg73r378:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 12) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r379:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r380:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 14))) (.v 11)
private noncomputable def fg73r381:FQ.R:=.le (.sub (.v 14) (.k 128)) (.v 10)
private noncomputable def fg73r382:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def fg73r383:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fg73r384:FQ.R:=.le (.mul (2) (.v 5)) (.v 14)
private noncomputable def fg73r385:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r386:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r387:FQ.R:=.le (.v 14) (.mul (2) (.k 128))
private noncomputable def fg73r388:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r389:FQ.R:=.le (.sub (.v 14) (.k 128)) (.v 11)
private noncomputable def fg73r390:FQ.R:=.le (.v 14) (.mul (3) (.k 128))
private noncomputable def fg73r391:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 14))) (.v 12)
private noncomputable def fg73r392:FQ.R:=.le (.v 15) (.k 128)
private noncomputable def fg73r393:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r394:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r395:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r396:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r397:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 15))) (.v 12)
private noncomputable def fg73r398:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 13))) (.v 12)
private noncomputable def fg73r399:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 11)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r1,fg73r2,fg73r3],[1,2,1]⟩,⟨[fg73r4,fg73r1,fg73r5],[1,1,1]⟩,⟨[fg73r1,fg73r6,fg73r5],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r7,fg73r8,fg73r9,fg73r10],[1,1,1,-1]⟩,⟨[fg73r7,fg73r9,fg73r8,fg73r11],[1,1,1,-1]⟩,⟨[fg73r7,fg73r9,fg73r8,fg73r12],[1,1,1,1]⟩,⟨[fg73r13,fg73r14],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r15,fg73r16,fg73r17,fg73r18,fg73r19,fg73r20,fg73r21],[12,1,10,10,2,-6,6]⟩,⟨[fg73r15,fg73r22,fg73r23,fg73r24,fg73r25,fg73r26,fg73r27],[4,3,2,3,3,1,8]⟩,⟨[fg73r28,fg73r29,fg73r30,fg73r31,fg73r20,fg73r32],[1,1,1,2,-3,1]⟩,⟨[fg73r33,fg73r34,fg73r35,fg73r36,fg73r20],[-5,1,1,1,1]⟩,⟨[fg73r37,fg73r32,fg73r38,fg73r39,fg73r40],[1,-5,1,1,1]⟩,⟨[fg73r28,fg73r41,fg73r9,fg73r42,fg73r43,fg73r44,fg73r45],[3,3,5,6,-4,1,3]⟩,⟨[fg73r33,fg73r46,fg73r47,fg73r48,fg73r32],[-5,1,1,1,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 6 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r0,fg73r49,fg73r50,fg73r51,fg73r52,fg73r53,fg73r54,fg73r55],[12,4,12,4,28,12,4,-1]⟩,⟨[fg73r56,fg73r57,fg73r49,fg73r58,fg73r24,fg73r59,fg73r60,fg73r61],[2,1,7,1,1,1,3,-1]⟩,⟨[fg73r28,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66,fg73r67,fg73r68],[3,6,3,1,1,-4,2,3]⟩,⟨[fg73r56,fg73r69,fg73r70,fg73r71,fg73r49,fg73r72,fg73r73,fg73r74],[2,1,3,3,3,6,-4,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 7 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r28,fg73r16,fg73r75,fg73r76,fg73r67,fg73r45,fg73r77,fg73r78,fg73r79],[14,1,2,6,6,2,6,10,12]⟩,⟨[fg73r80,fg73r81,fg73r24,fg73r82,fg73r76,fg73r83,fg73r52,fg73r84,fg73r85],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r28,fg73r49,fg73r86,fg73r87,fg73r76,fg73r88,fg73r89,fg73r90,fg73r79],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r91,fg73r92,fg73r82,fg73r76,fg73r52,fg73r93,fg73r94,fg73r85,fg73r95],[20,-4,24,56,4,8,8,8,-1]⟩,⟨[fg73r15,fg73r96,fg73r97,fg73r98,fg73r99,fg73r100,fg73r101,fg73r102,fg73r103],[8,4,2,9,6,12,2,12,9]⟩,⟨[fg73r28,fg73r92,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108],[3,2,1,2,1,1,3]⟩,⟨[fg73r28,fg73r46,fg73r109,fg73r110,fg73r111,fg73r112,fg73r113],[3,2,1,2,1,3,1]⟩,⟨[fg73r56,fg73r114,fg73r115,fg73r49,fg73r116,fg73r117,fg73r118,fg73r119,fg73r17],[6,9,12,12,-8,2,6,9,10]⟩,⟨[fg73r120,fg73r45,fg73r121,fg73r122,fg73r123,fg73r124,fg73r125],[1,3,2,1,2,3,1]⟩,⟨[fg73r120,fg73r45,fg73r126,fg73r127,fg73r128,fg73r129,fg73r124,fg73r130],[4,12,12,8,8,12,4,3]⟩,⟨[fg73r37,fg73r131,fg73r132,fg73r45,fg73r133,fg73r107,fg73r106],[2,3,2,3,1,1,1]⟩,⟨[fg73r120,fg73r127,fg73r124,fg73r121,fg73r128,fg73r134,fg73r45,fg73r135],[4,8,4,12,8,12,12,3]⟩,⟨[fg73r28,fg73r92,fg73r104,fg73r108,fg73r105,fg73r107,fg73r106],[3,2,1,3,2,1,1]⟩]
private theorem fg73k5:WidePrice73.allOkay73 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r15,fg73r16,fg73r136,fg73r137,fg73r138,fg73r94,fg73r45,fg73r139,fg73r140,fg73r141],[12,1,6,6,2,2,14,6,10,10]⟩,⟨[fg73r142,fg73r143,fg73r144,fg73r28,fg73r145,fg73r102,fg73r146,fg73r147,fg73r148,fg73r149],[2,1,6,14,6,2,-6,12,6,16]⟩,⟨[fg73r56,fg73r150,fg73r151,fg73r140,fg73r152,fg73r76,fg73r153,fg73r154,fg73r49,fg73r155],[2,-2,2,4,2,2,2,4,8,1]⟩]
private theorem fg73k6:WidePrice73.allOkay73 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r156,fg73r157,fg73r158,fg73r159,fg73r160,fg73r161,fg73r102,fg73r162,fg73r163,fg73r164,fg73r165],[1,227008,130880,34752,3632,96128,349760,-59208,227008,3547,2626]⟩,⟨[fg73r156,fg73r162,fg73r166,fg73r167,fg73r168,fg73r160,fg73r169,fg73r170,fg73r158,fg73r164,fg73r165],[1,36920,227008,96128,17376,3632,96128,96128,113504,3547,2626]⟩,⟨[fg73r156,fg73r162,fg73r171,fg73r166,fg73r160,fg73r169,fg73r167,fg73r172,fg73r173,fg73r164,fg73r165],[1,36920,130880,261760,3632,96128,96128,34752,34752,3547,2626]⟩,⟨[fg73r156,fg73r174,fg73r162,fg73r175,fg73r176,fg73r160,fg73r169,fg73r102,fg73r177,fg73r164,fg73r165],[1,130880,-59208,96128,130880,3632,96128,61376,34752,3547,2626]⟩,⟨[fg73r156,fg73r162,fg73r168,fg73r176,fg73r160,fg73r169,fg73r102,fg73r161,fg73r178,fg73r164,fg73r165],[3,14632,200384,192256,10896,192256,192256,96128,296512,10641,7878]⟩,⟨[fg73r156,fg73r157,fg73r158,fg73r160,fg73r161,fg73r102,fg73r162,fg73r159,fg73r164,fg73r165,fg73r163],[1,227008,130880,3632,96128,349760,-59208,34752,3547,2626,227008]⟩,⟨[fg73r156,fg73r162,fg73r166,fg73r168,fg73r160,fg73r169,fg73r170,fg73r167,fg73r158,fg73r164,fg73r165],[1,36920,227008,17376,3632,96128,96128,96128,113504,3547,2626]⟩,⟨[fg73r156,fg73r162,fg73r175,fg73r174,fg73r160,fg73r169,fg73r176,fg73r102,fg73r177,fg73r164,fg73r165],[1,-59208,96128,130880,3632,96128,130880,61376,34752,3547,2626]⟩,⟨[fg73r156,fg73r176,fg73r102,fg73r160,fg73r169,fg73r175,fg73r157,fg73r24,fg73r168,fg73r179,fg73r180,fg73r181],[1,17376,61376,3632,96128,96128,78752,17376,17376,3547,2626,-14802]⟩,⟨[fg73r156,fg73r176,fg73r102,fg73r160,fg73r169,fg73r175,fg73r157,fg73r24,fg73r168,fg73r179,fg73r182,fg73r183],[1,17376,61376,3632,96128,96128,78752,17376,17376,3547,2626,-14802]⟩,⟨[fg73r156,fg73r176,fg73r24,fg73r160,fg73r169,fg73r175,fg73r157,fg73r168,fg73r179,fg73r184,fg73r102,fg73r185],[1,17376,17376,3632,96128,96128,78752,17376,3547,2626,61376,14802]⟩,⟨[fg73r156,fg73r176,fg73r186,fg73r160,fg73r169,fg73r187,fg73r159,fg73r179,fg73r188,fg73r189,fg73r190],[3,392640,104256,10896,288384,192256,96128,10641,7878,8128,30120]⟩,⟨[fg73r191,fg73r157,fg73r158,fg73r159,fg73r160,fg73r161,fg73r102,fg73r162,fg73r163,fg73r164,fg73r165],[1,452608,260352,68096,8688,192256,700928,-116764,452608,6321,5342]⟩,⟨[fg73r191,fg73r162,fg73r166,fg73r167,fg73r168,fg73r160,fg73r169,fg73r170,fg73r158,fg73r164,fg73r165],[1,75492,452608,192256,34048,8688,192256,192256,226304,6321,5342]⟩,⟨[fg73r191,fg73r162,fg73r171,fg73r166,fg73r160,fg73r169,fg73r167,fg73r172,fg73r173,fg73r164,fg73r165],[1,75492,260352,520704,8688,192256,192256,68096,68096,6321,5342]⟩,⟨[fg73r191,fg73r174,fg73r162,fg73r175,fg73r176,fg73r160,fg73r169,fg73r102,fg73r177,fg73r164,fg73r165],[1,260352,-116764,192256,260352,8688,192256,124160,68096,6321,5342]⟩,⟨[fg73r191,fg73r162,fg73r168,fg73r176,fg73r160,fg73r169,fg73r102,fg73r161,fg73r178,fg73r164,fg73r165],[3,34220,396544,384512,26064,384512,384512,192256,588800,18963,16026]⟩,⟨[fg73r191,fg73r157,fg73r158,fg73r160,fg73r161,fg73r102,fg73r162,fg73r159,fg73r164,fg73r165,fg73r163],[1,452608,260352,8688,192256,700928,-116764,68096,6321,5342,452608]⟩,⟨[fg73r191,fg73r162,fg73r166,fg73r168,fg73r160,fg73r169,fg73r170,fg73r167,fg73r158,fg73r164,fg73r165],[1,75492,452608,34048,8688,192256,192256,192256,226304,6321,5342]⟩,⟨[fg73r191,fg73r162,fg73r175,fg73r174,fg73r160,fg73r169,fg73r176,fg73r102,fg73r177,fg73r164,fg73r165],[1,-116764,192256,260352,8688,192256,260352,124160,68096,6321,5342]⟩,⟨[fg73r191,fg73r176,fg73r102,fg73r160,fg73r169,fg73r175,fg73r157,fg73r24,fg73r168,fg73r179,fg73r180,fg73r181],[1,34048,124160,8688,192256,192256,158208,34048,34048,6321,5342,-29191]⟩,⟨[fg73r191,fg73r176,fg73r102,fg73r160,fg73r169,fg73r175,fg73r157,fg73r24,fg73r168,fg73r179,fg73r182,fg73r183],[1,34048,124160,8688,192256,192256,158208,34048,34048,6321,5342,-29191]⟩,⟨[fg73r191,fg73r176,fg73r24,fg73r160,fg73r169,fg73r175,fg73r157,fg73r168,fg73r179,fg73r184,fg73r102,fg73r185],[1,34048,34048,8688,192256,192256,158208,34048,6321,5342,124160,29191]⟩,⟨[fg73r191,fg73r176,fg73r186,fg73r160,fg73r169,fg73r187,fg73r159,fg73r179,fg73r188,fg73r189,fg73r190],[3,781056,204288,26064,576768,384512,192256,18963,16026,12032,59613]⟩]
private theorem fg73k7:WidePrice73.allOkay73 11 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r156,fg73r161,fg73r160,fg73r169,fg73r102,fg73r168,fg73r192,fg73r162,fg73r164,fg73r165,fg73r176,fg73r193],[3,96128,10896,192256,192256,200384,148256,14632,10641,7878,192256,148256]⟩,⟨[fg73r156,fg73r167,fg73r171,fg73r162,fg73r160,fg73r169,fg73r166,fg73r173,fg73r194,fg73r195,fg73r164,fg73r165],[1,96128,130880,36920,3632,96128,261760,34752,17376,17376,3547,2626]⟩,⟨[fg73r156,fg73r162,fg73r196,fg73r176,fg73r98,fg73r157,fg73r160,fg73r169,fg73r28,fg73r189,fg73r164,fg73r165,fg73r197],[1,-155336,96128,130880,227008,96128,3632,96128,227008,34752,3547,2626,96128]⟩,⟨[fg73r198,fg73r159,fg73r199,fg73r200,fg73r28,fg73r161,fg73r160,fg73r169,fg73r157,fg73r201,fg73r202,fg73r203,fg73r204],[1,34752,40160,130880,109248,5408,3632,90720,109248,3547,2626,45152,42498]⟩,⟨[fg73r198,fg73r161,fg73r181,fg73r160,fg73r169,fg73r200,fg73r199,fg73r189,fg73r201,fg73r205,fg73r102,fg73r204],[3,96128,3658,10896,192256,392640,200384,104256,10641,7878,96128,287302]⟩,⟨[fg73r198,fg73r206,fg73r181,fg73r207,fg73r157,fg73r166,fg73r208,fg73r169,fg73r161,fg73r172,fg73r201,fg73r205,fg73r209],[3,10896,3658,593024,192256,208512,102570,192256,96128,104256,10641,7878,392640]⟩,⟨[fg73r198,fg73r206,fg73r181,fg73r161,fg73r200,fg73r210,fg73r208,fg73r169,fg73r28,fg73r76,fg73r201,fg73r205,fg73r172],[3,10896,3658,96128,400768,200384,102570,192256,208512,192256,10641,7878,104256]⟩,⟨[fg73r198,fg73r161,fg73r200,fg73r211,fg73r212,fg73r169,fg73r76,fg73r28,fg73r160,fg73r165,fg73r213,fg73r214,fg73r215],[3,96128,400768,86918,113466,192256,78790,208512,10896,10641,7878,104256,19976]⟩,⟨[fg73r198,fg73r216,fg73r200,fg73r217,fg73r211,fg73r212,fg73r169,fg73r206,fg73r28,fg73r189,fg73r201,fg73r213,fg73r185],[1,96128,227008,95566,562,34190,96128,3632,227008,34752,3547,2626,22680]⟩,⟨[fg73r198,fg73r216,fg73r200,fg73r217,fg73r211,fg73r212,fg73r169,fg73r206,fg73r189,fg73r28,fg73r201,fg73r218,fg73r219],[1,96128,227008,95566,562,34190,96128,3632,34752,227008,3547,2626,14802]⟩,⟨[fg73r198,fg73r216,fg73r200,fg73r217,fg73r211,fg73r212,fg73r169,fg73r189,fg73r206,fg73r28,fg73r201,fg73r205,fg73r220],[1,96128,227008,95566,562,34190,96128,34752,3632,227008,3547,2626,14802]⟩,⟨[fg73r198,fg73r24,fg73r158,fg73r221,fg73r200,fg73r208,fg73r169,fg73r161,fg73r28,fg73r222,fg73r206,fg73r223,fg73r224],[3,140128,8128,52128,400768,60006,192256,96128,156384,14632,10896,10641,7878]⟩,⟨[fg73r198,fg73r169,fg73r24,fg73r158,fg73r221,fg73r200,fg73r208,fg73r28,fg73r161,fg73r222,fg73r206,fg73r225,fg73r224],[3,192256,140128,8128,52128,400768,102570,156384,96128,14632,10896,10641,7878]⟩,⟨[fg73r198,fg73r172,fg73r226,fg73r227,fg73r208,fg73r206,fg73r161,fg73r102,fg73r49,fg73r201,fg73r228,fg73r200,fg73r229],[1,34752,296512,165632,34190,3632,130880,558272,34752,3547,2626,296512,-23490]⟩,⟨[fg73r198,fg73r227,fg73r166,fg73r169,fg73r208,fg73r206,fg73r230,fg73r172,fg73r201,fg73r228,fg73r76,fg73r229],[1,34752,261760,96128,34190,3632,96128,34752,3547,2626,165632,9230]⟩,⟨[fg73r198,fg73r174,fg73r166,fg73r208,fg73r169,fg73r206,fg73r51,fg73r161,fg73r172,fg73r201,fg73r231,fg73r157,fg73r232],[3,392640,208512,102570,192256,10896,200384,96128,104256,10641,7878,192256,3658]⟩,⟨[fg73r198,fg73r76,fg73r51,fg73r172,fg73r208,fg73r169,fg73r166,fg73r206,fg73r233,fg73r201,fg73r231,fg73r232],[1,130880,34752,34752,34190,96128,261760,3632,96128,3547,2626,9230]⟩,⟨[fg73r198,fg73r234,fg73r161,fg73r189,fg73r208,fg73r206,fg73r200,fg73r76,fg73r169,fg73r178,fg73r201,fg73r231,fg73r232],[3,200384,96128,208512,102570,10896,192256,200384,192256,104256,10641,7878,3658]⟩,⟨[fg73r198,fg73r157,fg73r206,fg73r235,fg73r236,fg73r237,fg73r208,fg73r169,fg73r214,fg73r165,fg73r218,fg73r166,fg73r238],[5,480640,18160,846656,96128,1116544,555462,480640,173760,17735,13130,828160,-74010]⟩,⟨[fg73r198,fg73r239,fg73r76,fg73r238,fg73r206,fg73r208,fg73r169,fg73r166,fg73r240,fg73r172,fg73r165,fg73r218],[1,34752,165632,9230,3632,34190,96128,261760,96128,34752,3547,2626]⟩,⟨[fg73r198,fg73r241,fg73r206,fg73r236,fg73r28,fg73r208,fg73r169,fg73r200,fg73r166,fg73r214,fg73r165,fg73r218,fg73r238],[5,269888,18160,96128,635904,555462,480640,1116544,192256,173760,17735,13130,-74010]⟩,⟨[fg73r242,fg73r161,fg73r160,fg73r169,fg73r102,fg73r168,fg73r243,fg73r162,fg73r165,fg73r244,fg73r176,fg73r245],[3,253144992255232,11868784052949,506289984510464,506289984510464,540122795551360,396633893903296,35314069899920,28216371200430,20898630424056,506289984510464,540122795551360]⟩,⟨[fg73r242,fg73r162,fg73r176,fg73r158,fg73r168,fg73r160,fg73r169,fg73r161,fg73r45,fg73r165,fg73r244,fg73r246],[3,35314069899920,506289984510464,253144992255232,286977803296128,11868784052949,506289984510464,253144992255232,573955606592256,28216371200430,20898630424056,143488901648064]⟩,⟨[fg73r242,fg73r157,fg73r158,fg73r160,fg73r161,fg73r102,fg73r162,fg73r247,fg73r165,fg73r244,fg73r163],[1,506289984510464,348804260020608,3956261350983,253144992255232,821261433490176,-156991971536848,47829633882688,9405457066810,6966210141352,506289984510464]⟩,⟨[fg73r242,fg73r162,fg73r166,fg73r168,fg73r160,fg73r169,fg73r170,fg73r167,fg73r164,fg73r158,fg73r165,fg73r244],[1,96153020718384,601949252275840,47829633882688,3956261350983,253144992255232,253144992255232,253144992255232,47829633882688,300974626137920,9405457066810,6966210141352]⟩,⟨[fg73r242,fg73r167,fg73r171,fg73r162,fg73r160,fg73r169,fg73r166,fg73r173,fg73r247,fg73r165,fg73r244],[1,253144992255232,348804260020608,96153020718384,3956261350983,253144992255232,697608520041216,95659267765376,47829633882688,9405457066810,6966210141352]⟩,⟨[fg73r242,fg73r176,fg73r102,fg73r160,fg73r169,fg73r175,fg73r157,fg73r24,fg73r247,fg73r201,fg73r218,fg73r181],[1,95659267765376,61826456724480,3956261350983,253144992255232,253144992255232,157485724489856,95659267765376,47829633882688,9405457066810,6966210141352,-39247992884212]⟩,⟨[fg73r242,fg73r176,fg73r102,fg73r160,fg73r169,fg73r175,fg73r157,fg73r24,fg73r247,fg73r201,fg73r248,fg73r183],[1,95659267765376,61826456724480,3956261350983,253144992255232,253144992255232,157485724489856,95659267765376,47829633882688,9405457066810,6966210141352,-39247992884212]⟩,⟨[fg73r242,fg73r176,fg73r24,fg73r160,fg73r169,fg73r175,fg73r157,fg73r247,fg73r201,fg73r205,fg73r102,fg73r185],[1,95659267765376,95659267765376,3956261350983,253144992255232,253144992255232,157485724489856,47829633882688,9405457066810,6966210141352,61826456724480,39247992884212]⟩,⟨[fg73r242,fg73r102,fg73r176,fg73r186,fg73r160,fg73r169,fg73r187,fg73r247,fg73r201,fg73r249,fg73r190],[1,157485724489856,348804260020608,95659267765376,3956261350983,253144992255232,253144992255232,47829633882688,9405457066810,6966210141352,27054441696884]⟩,⟨[fg73r191,fg73r161,fg73r160,fg73r169,fg73r102,fg73r168,fg73r192,fg73r162,fg73r164,fg73r165,fg73r176,fg73r193],[3,192256,26064,384512,384512,396544,294400,34220,18963,16026,384512,294400]⟩,⟨[fg73r191,fg73r167,fg73r171,fg73r162,fg73r160,fg73r169,fg73r166,fg73r173,fg73r194,fg73r195,fg73r164,fg73r165],[1,192256,260352,75492,8688,192256,520704,68096,34048,34048,6321,5342]⟩]
private theorem fg73k8:WidePrice73.allOkay73 12 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r191,fg73r162,fg73r196,fg73r176,fg73r98,fg73r157,fg73r160,fg73r169,fg73r28,fg73r189,fg73r164,fg73r165,fg73r197],[1,-309020,192256,260352,452608,192256,8688,192256,452608,68096,6321,5342,192256]⟩,⟨[fg73r250,fg73r159,fg73r199,fg73r200,fg73r28,fg73r161,fg73r160,fg73r169,fg73r157,fg73r201,fg73r202,fg73r203,fg73r204],[1,68096,79484,260352,214800,11388,8688,180868,214800,6321,5342,89996,85606]⟩,⟨[fg73r250,fg73r161,fg73r181,fg73r160,fg73r169,fg73r200,fg73r199,fg73r189,fg73r201,fg73r205,fg73r102,fg73r204],[3,192256,8555,26064,384512,781056,396544,204288,18963,16026,192256,573002]⟩,⟨[fg73r250,fg73r206,fg73r181,fg73r207,fg73r157,fg73r166,fg73r208,fg73r169,fg73r161,fg73r172,fg73r201,fg73r205,fg73r209],[3,26064,8555,1177600,384512,408576,194022,384512,192256,204288,18963,16026,781056]⟩,⟨[fg73r250,fg73r206,fg73r181,fg73r161,fg73r200,fg73r210,fg73r208,fg73r169,fg73r28,fg73r76,fg73r201,fg73r205,fg73r172],[3,26064,8555,192256,793088,396544,194022,384512,408576,384512,18963,16026,204288]⟩,⟨[fg73r250,fg73r161,fg73r200,fg73r211,fg73r212,fg73r169,fg73r76,fg73r28,fg73r160,fg73r165,fg73r213,fg73r214,fg73r215],[3,192256,793088,176458,220086,384512,164426,408576,26064,18963,16026,204288,39523]⟩,⟨[fg73r250,fg73r216,fg73r200,fg73r217,fg73r211,fg73r212,fg73r169,fg73r206,fg73r28,fg73r189,fg73r201,fg73r213,fg73r185],[1,192256,452608,188834,3422,64674,192256,8688,452608,68096,6321,5342,45217]⟩,⟨[fg73r250,fg73r216,fg73r200,fg73r217,fg73r211,fg73r212,fg73r169,fg73r206,fg73r189,fg73r28,fg73r201,fg73r218,fg73r219],[1,192256,452608,188834,3422,64674,192256,8688,68096,452608,6321,5342,29191]⟩,⟨[fg73r250,fg73r216,fg73r200,fg73r217,fg73r211,fg73r212,fg73r169,fg73r189,fg73r206,fg73r28,fg73r201,fg73r205,fg73r220],[1,192256,452608,188834,3422,64674,192256,68096,8688,452608,6321,5342,29191]⟩,⟨[fg73r250,fg73r169,fg73r24,fg73r158,fg73r221,fg73r200,fg73r208,fg73r28,fg73r161,fg73r222,fg73r206,fg73r225,fg73r224],[3,384512,282368,12032,102144,793088,194022,306432,192256,34220,26064,18963,16026]⟩,⟨[fg73r250,fg73r172,fg73r226,fg73r227,fg73r208,fg73r206,fg73r161,fg73r102,fg73r49,fg73r201,fg73r228,fg73r200,fg73r229],[1,68096,588800,328448,64674,8688,260352,1109504,68096,6321,5342,588800,-46215]⟩,⟨[fg73r250,fg73r227,fg73r166,fg73r169,fg73r208,fg73r206,fg73r230,fg73r172,fg73r201,fg73r228,fg73r76,fg73r229],[1,68096,520704,192256,64674,8688,192256,68096,6321,5342,328448,18873]⟩,⟨[fg73r250,fg73r174,fg73r166,fg73r208,fg73r169,fg73r206,fg73r51,fg73r161,fg73r172,fg73r201,fg73r231,fg73r157,fg73r232],[3,781056,408576,194022,384512,26064,396544,192256,204288,18963,16026,384512,8555]⟩,⟨[fg73r250,fg73r76,fg73r51,fg73r172,fg73r208,fg73r169,fg73r166,fg73r206,fg73r233,fg73r201,fg73r231,fg73r232],[1,260352,68096,68096,64674,192256,520704,8688,192256,6321,5342,18873]⟩,⟨[fg73r250,fg73r234,fg73r161,fg73r189,fg73r208,fg73r206,fg73r200,fg73r76,fg73r169,fg73r178,fg73r201,fg73r231,fg73r232],[3,396544,192256,408576,194022,26064,384512,396544,384512,204288,18963,16026,8555]⟩,⟨[fg73r250,fg73r157,fg73r206,fg73r235,fg73r236,fg73r237,fg73r208,fg73r169,fg73r214,fg73r201,fg73r248,fg73r166,fg73r220],[5,961280,43440,1686272,192256,2219008,1092394,961280,340480,31605,26710,1642240,145955]⟩,⟨[fg73r250,fg73r251,fg73r76,fg73r252,fg73r206,fg73r208,fg73r169,fg73r166,fg73r239,fg73r172,fg73r201,fg73r248],[1,192256,328448,18873,8688,64674,192256,520704,68096,68096,6321,5342]⟩,⟨[fg73r250,fg73r241,fg73r206,fg73r236,fg73r28,fg73r208,fg73r169,fg73r200,fg73r166,fg73r214,fg73r201,fg73r248,fg73r220],[5,532736,43440,192256,1257728,1092394,961280,2219008,384512,340480,31605,26710,145955]⟩]
private theorem fg73k9:WidePrice73.allOkay73 12 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r156,fg73r161,fg73r253,fg73r176,fg73r162,fg73r160,fg73r169,fg73r254,fg73r255,fg73r256,fg73r164,fg73r165,fg73r175,fg73r168],[5,96128,384512,384512,280728,18160,384512,9248,192256,9248,17735,13130,192256,77632]⟩,⟨[fg73r156,fg73r255,fg73r176,fg73r162,fg73r256,fg73r160,fg73r169,fg73r175,fg73r254,fg73r161,fg73r164,fg73r165,fg73r168,fg73r253],[5,192256,384512,280728,9248,18160,384512,192256,9248,96128,17735,13130,77632,384512]⟩,⟨[fg73r156,fg73r255,fg73r176,fg73r162,fg73r160,fg73r169,fg73r175,fg73r76,fg73r254,fg73r256,fg73r164,fg73r165,fg73r161,fg73r253],[3,130880,261760,137384,10896,261760,208512,77632,52128,52128,10641,7878,26624,261760]⟩,⟨[fg73r156,fg73r255,fg73r176,fg73r162,fg73r160,fg73r169,fg73r161,fg73r76,fg73r175,fg73r254,fg73r256,fg73r164,fg73r165,fg73r253],[3,130880,261760,137384,10896,261760,26624,77632,208512,52128,52128,10641,7878,261760]⟩,⟨[fg73r198,fg73r257,fg73r258,fg73r200,fg73r161,fg73r259,fg73r160,fg73r169,fg73r76,fg73r102,fg73r260,fg73r201,fg73r202,fg73r204],[5,104,200384,454016,227008,142464,18160,253632,200384,111168,57920,17735,13130,211658]⟩,⟨[fg73r198,fg73r204,fg73r181,fg73r200,fg73r261,fg73r161,fg73r160,fg73r169,fg73r76,fg73r258,fg73r189,fg73r201,fg73r205,fg73r102],[5,211658,39494,454016,200384,227008,18160,253632,200384,200384,173760,17735,13130,227008]⟩,⟨[fg73r198,fg73r102,fg73r181,fg73r262,fg73r259,fg73r258,fg73r200,fg73r169,fg73r161,fg73r76,fg73r260,fg73r201,fg73r205,fg73r263],[5,111168,39494,-18160,142464,200384,454016,253632,227008,200384,57920,17735,13130,-229818]⟩,⟨[fg73r198,fg73r264,fg73r76,fg73r161,fg73r259,fg73r258,fg73r181,fg73r169,fg73r200,fg73r102,fg73r260,fg73r201,fg73r205,fg73r265],[15,18160,601152,681024,427392,601152,118482,760896,1362048,333504,173760,53205,39390,-671294]⟩,⟨[fg73r198,fg73r181,fg73r76,fg73r161,fg73r259,fg73r266,fg73r258,fg73r169,fg73r200,fg73r102,fg73r260,fg73r201,fg73r205,fg73r267],[5,39494,200384,227008,142464,18160,200384,253632,454016,111168,57920,17735,13130,211658]⟩,⟨[fg73r198,fg73r222,fg73r102,fg73r268,fg73r160,fg73r169,fg73r200,fg73r189,fg73r269,fg73r270,fg73r271,fg73r161,fg73r204],[3,14632,96128,100192,10896,192256,392640,104256,89551,7878,10641,96128,287302]⟩,⟨[fg73r198,fg73r161,fg73r223,fg73r222,fg73r160,fg73r169,fg73r189,fg73r200,fg73r270,fg73r269,fg73r268,fg73r102,fg73r204],[3,96128,10641,14632,10896,192256,104256,392640,7878,100192,100192,96128,329866]⟩,⟨[fg73r198,fg73r161,fg73r222,fg73r214,fg73r268,fg73r160,fg73r169,fg73r200,fg73r189,fg73r272,fg73r273,fg73r204,fg73r274],[3,96128,14632,96128,100192,10896,192256,392640,8128,7878,100192,287302,10641]⟩,⟨[fg73r198,fg73r161,fg73r222,fg73r268,fg73r208,fg73r169,fg73r200,fg73r189,fg73r272,fg73r271,fg73r206,fg73r102,fg73r275],[3,96128,14632,100192,60006,192256,392640,104256,7878,10641,10896,96128,89551]⟩,⟨[fg73r198,fg73r161,fg73r222,fg73r160,fg73r169,fg73r200,fg73r189,fg73r272,fg73r273,fg73r204,fg73r223,fg73r268,fg73r102],[3,96128,14632,10896,192256,392640,104256,7878,100192,329866,10641,100192,96128]⟩,⟨[fg73r198,fg73r161,fg73r222,fg73r275,fg73r208,fg73r169,fg73r200,fg73r189,fg73r206,fg73r268,fg73r271,fg73r102,fg73r224],[3,96128,14632,89551,60006,192256,392640,104256,10896,100192,10641,96128,7878]⟩,⟨[fg73r198,fg73r276,fg73r260,fg73r45,fg73r277,fg73r161,fg73r160,fg73r200,fg73r102,fg73r204,fg73r278,fg73r165,fg73r279,fg73r183],[3,227008,104256,208512,61376,165632,10896,454016,681024,217798,-165632,10641,7878,69098]⟩,⟨[fg73r198,fg73r278,fg73r277,fg73r260,fg73r102,fg73r160,fg73r157,fg73r280,fg73r204,fg73r281,fg73r45,fg73r201,fg73r228,fg73r229],[1,-130880,48064,82816,109440,3632,96128,82816,223938,178944,213696,3547,2626,29934]⟩,⟨[fg73r198,fg73r227,fg73r278,fg73r28,fg73r282,fg73r208,fg73r169,fg73r229,fg73r200,fg73r76,fg73r201,fg73r228,fg73r172,fg73r206],[1,227008,96128,261760,96128,226446,96128,-14802,261760,96128,3547,2626,34752,3632]⟩,⟨[fg73r198,fg73r283,fg73r200,fg73r172,fg73r161,fg73r229,fg73r208,fg73r169,fg73r278,fg73r206,fg73r201,fg73r228,fg73r28,fg73r284],[1,63408,130880,34752,32720,1558,30126,63408,-2032,3632,3547,2626,65440,2032]⟩,⟨[fg73r198,fg73r204,fg73r161,fg73r278,fg73r261,fg73r189,fg73r160,fg73r169,fg73r229,fg73r76,fg73r200,fg73r102,fg73r201,fg73r228],[5,211658,227008,-200384,200384,173760,18160,253632,39494,200384,454016,227008,17735,13130]⟩,⟨[fg73r198,fg73r169,fg73r278,fg73r161,fg73r76,fg73r102,fg73r160,fg73r200,fg73r204,fg73r260,fg73r45,fg73r165,fg73r285,fg73r286],[5,253632,-200384,227008,200384,253632,18160,454016,211658,200384,427392,17735,13130,39494]⟩,⟨[fg73r198,fg73r102,fg73r161,fg73r287,fg73r259,fg73r278,fg73r160,fg73r217,fg73r204,fg73r200,fg73r260,fg73r201,fg73r231,fg73r232],[1,326592,96128,253632,180672,-192256,3632,61376,346690,192256,11584,3547,2626,33262]⟩,⟨[fg73r198,fg73r200,fg73r278,fg73r28,fg73r161,fg73r288,fg73r160,fg73r289,fg73r169,fg73r204,fg73r172,fg73r201,fg73r231,fg73r232],[5,654400,-200384,200384,227008,-200384,18160,-253632,253632,211658,173760,17735,13130,39494]⟩,⟨[fg73r198,fg73r278,fg73r161,fg73r261,fg73r102,fg73r160,fg73r290,fg73r200,fg73r204,fg73r169,fg73r214,fg73r201,fg73r231,fg73r232],[1,-100192,65440,100192,130880,3632,100192,130880,162562,30688,34752,3547,2626,17918]⟩,⟨[fg73r198,fg73r206,fg73r189,fg73r236,fg73r208,fg73r169,fg73r200,fg73r284,fg73r241,fg73r28,fg73r291,fg73r165,fg73r218,fg73r238],[5,18160,192256,96128,555462,480640,1116544,9248,269888,635904,9248,17735,13130,-74010]⟩,⟨[fg73r198,fg73r160,fg73r157,fg73r259,fg73r204,fg73r292,fg73r293,fg73r169,fg73r102,fg73r294,fg73r260,fg73r165,fg73r218,fg73r238],[5,18160,689152,150592,88906,480640,69504,480640,1360832,723904,57920,17735,13130,-74010]⟩,⟨[fg73r198,fg73r295,fg73r206,fg73r278,fg73r200,fg73r239,fg73r208,fg73r169,fg73r293,fg73r217,fg73r172,fg73r165,fg73r218,fg73r238],[3,496896,10896,785280,785280,104256,626090,288384,261760,26624,104256,10641,7878,-168630]⟩,⟨[fg73r198,fg73r166,fg73r206,fg73r157,fg73r237,fg73r235,fg73r208,fg73r169,fg73r278,fg73r293,fg73r214,fg73r165,fg73r218,fg73r238],[3,496896,10896,288384,593024,488768,294826,288384,288384,96128,104256,10641,7878,-44406]⟩,⟨[fg73r198,fg73r260,fg73r157,fg73r296,fg73r293,fg73r160,fg73r169,fg73r204,fg73r217,fg73r45,fg73r165,fg73r218,fg73r294,fg73r238],[3,536832,248448,288384,82816,10896,288384,217798,493952,1506240,10641,7878,681024,-44406]⟩,⟨[fg73r198,fg73r278,fg73r292,fg73r289,fg73r28,fg73r208,fg73r169,fg73r200,fg73r206,fg73r189,fg73r165,fg73r218,fg73r288,fg73r238],[3,61376,227008,-619648,165632,225322,288384,392640,10896,104256,10641,7878,61376,-44406]⟩,⟨[fg73r198,fg73r28,fg73r293,fg73r200,fg73r278,fg73r208,fg73r169,fg73r206,fg73r292,fg73r260,fg73r201,fg73r248,fg73r189,fg73r220],[27,1490688,742400,4276160,2037184,2027898,2595456,98064,558272,190016,95769,70902,368256,399654]⟩,⟨[fg73r198,fg73r297,fg73r200,fg73r293,fg73r28,fg73r278,fg73r208,fg73r169,fg73r206,fg73r292,fg73r260,fg73r201,fg73r205,fg73r189],[27,399654,4276160,742400,1490688,2037184,2027898,2595456,98064,558272,190016,95769,70902,368256]⟩]
private theorem fg73k10:WidePrice73.allOkay73 13 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r198,fg73r102,fg73r278,fg73r76,fg73r262,fg73r259,fg73r298,fg73r169,fg73r200,fg73r161,fg73r260,fg73r201,fg73r285,fg73r263],[5,111168,-200384,200384,-18160,142464,39494,253632,454016,227008,57920,17735,13130,-229818]⟩,⟨[fg73r198,fg73r161,fg73r102,fg73r260,fg73r262,fg73r278,fg73r76,fg73r169,fg73r263,fg73r200,fg73r45,fg73r165,fg73r285,fg73r299],[5,227008,253632,200384,-18160,-200384,200384,253632,-229818,454016,427392,17735,13130,39494]⟩,⟨[fg73r198,fg73r300,fg73r28,fg73r293,fg73r262,fg73r278,fg73r200,fg73r169,fg73r263,fg73r292,fg73r260,fg73r201,fg73r285,fg73r189],[27,399654,1490688,742400,-98064,2037184,4276160,2595456,2027898,558272,190016,95769,70902,368256]⟩,⟨[fg73r198,fg73r102,fg73r264,fg73r76,fg73r301,fg73r259,fg73r278,fg73r169,fg73r200,fg73r161,fg73r260,fg73r201,fg73r285,fg73r265],[15,333504,18160,601152,118482,427392,-601152,760896,1362048,681024,173760,53205,39390,-671294]⟩,⟨[fg73r198,fg73r264,fg73r102,fg73r260,fg73r76,fg73r278,fg73r292,fg73r169,fg73r200,fg73r259,fg73r161,fg73r165,fg73r285,fg73r265],[3,3632,177284,34752,136028,-57040,78988,199572,256612,22288,88812,10641,7878,-7878]⟩,⟨[fg73r198,fg73r302,fg73r265,fg73r28,fg73r293,fg73r200,fg73r278,fg73r169,fg73r206,fg73r292,fg73r260,fg73r201,fg73r285,fg73r189],[27,399654,2027898,1490688,742400,4276160,2037184,2595456,98064,558272,190016,95769,70902,368256]⟩,⟨[fg73r198,fg73r28,fg73r278,fg73r76,fg73r259,fg73r266,fg73r293,fg73r169,fg73r200,fg73r161,fg73r260,fg73r201,fg73r285,fg73r267],[3,99174,21948,36854,61782,10896,39494,199572,395280,88812,34752,10641,7878,614]⟩,⟨[fg73r242,fg73r162,fg73r303,fg73r176,fg73r98,fg73r157,fg73r160,fg73r169,fg73r28,fg73r247,fg73r165,fg73r244,fg73r288],[1,-410136963792080,253144992255232,348804260020608,601949252275840,348804260020608,3956261350983,253144992255232,697608520041216,47829633882688,9405457066810,6966210141352,253144992255232]⟩,⟨[fg73r242,fg73r161,fg73r304,fg73r176,fg73r162,fg73r160,fg73r169,fg73r28,fg73r305,fg73r164,fg73r247,fg73r165,fg73r244,fg73r168],[3,253144992255232,1012579969020928,1012579969020928,1047894038920848,11868784052949,506289984510464,506289984510464,506289984510464,33832811040896,109656090607168,28216371200430,20898630424056,33832811040896]⟩,⟨[fg73r242,fg73r305,fg73r176,fg73r162,fg73r247,fg73r160,fg73r169,fg73r28,fg73r76,fg73r161,fg73r165,fg73r244,fg73r304],[3,540122795551360,1080245591102720,1115559661002640,143488901648064,11868784052949,506289984510464,573955606592256,33832811040896,253144992255232,28216371200430,20898630424056,1080245591102720]⟩,⟨[fg73r242,fg73r305,fg73r176,fg73r162,fg73r160,fg73r169,fg73r175,fg73r76,fg73r247,fg73r165,fg73r244,fg73r161,fg73r304],[1,116268086673536,232536173347072,116761839626544,3956261350983,232536173347072,191318535530752,75050448857216,47829633882688,9405457066810,6966210141352,20608818908160,232536173347072]⟩,⟨[fg73r242,fg73r305,fg73r176,fg73r162,fg73r160,fg73r169,fg73r161,fg73r76,fg73r175,fg73r247,fg73r165,fg73r244,fg73r304],[1,116268086673536,232536173347072,116761839626544,3956261350983,232536173347072,20608818908160,75050448857216,191318535530752,47829633882688,9405457066810,6966210141352,232536173347072]⟩,⟨[fg73r306,fg73r203,fg73r307,fg73r217,fg73r28,fg73r161,fg73r160,fg73r169,fg73r157,fg73r247,fg73r308,fg73r309,fg73r310],[1,215469495188752,108217766787536,407659937393280,298570263931968,12558499022160,3956261350983,240586493233072,647374523952576,47829633882688,9405457066810,6966210141352,118555319267132]⟩,⟨[fg73r306,fg73r161,fg73r181,fg73r157,fg73r28,fg73r160,fg73r169,fg73r217,fg73r307,fg73r247,fg73r308,fg73r311,fg73r310],[3,253144992255232,8828517474980,1080245591102720,33832811040896,11868784052949,506289984510464,1222979812179840,540122795551360,143488901648064,28216371200430,20898630424056,786604948178900]⟩,⟨[fg73r306,fg73r312,fg73r166,fg73r157,fg73r217,fg73r207,fg73r313,fg73r169,fg73r161,fg73r247,fg73r308,fg73r311,fg73r181],[3,11868784052949,573955606592256,506289984510464,1222979812179840,540122795551360,281771858870871,506289984510464,253144992255232,143488901648064,28216371200430,20898630424056,8828517474980]⟩,⟨[fg73r306,fg73r161,fg73r200,fg73r217,fg73r211,fg73r314,fg73r169,fg73r312,fg73r28,fg73r247,fg73r244,fg73r315,fg73r215],[3,253144992255232,1080245591102720,2044874466602071,258350936680489,281771858870871,506289984510464,11868784052949,573955606592256,143488901648064,28216371200430,20898630424056,53867373797188]⟩,⟨[fg73r306,fg73r216,fg73r200,fg73r217,fg73r211,fg73r314,fg73r169,fg73r312,fg73r28,fg73r247,fg73r308,fg73r315,fg73r185],[1,253144992255232,697608520041216,1103533142626077,1735314808419,93923952956957,253144992255232,3956261350983,697608520041216,47829633882688,9405457066810,6966210141352,60146623308268]⟩,⟨[fg73r306,fg73r216,fg73r200,fg73r217,fg73r211,fg73r314,fg73r169,fg73r247,fg73r312,fg73r28,fg73r308,fg73r316,fg73r219],[1,253144992255232,697608520041216,1103533142626077,1735314808419,93923952956957,253144992255232,47829633882688,3956261350983,697608520041216,9405457066810,6966210141352,39247992884212]⟩,⟨[fg73r306,fg73r216,fg73r200,fg73r217,fg73r211,fg73r314,fg73r169,fg73r312,fg73r28,fg73r247,fg73r308,fg73r311,fg73r220],[1,253144992255232,697608520041216,1103533142626077,1735314808419,93923952956957,253144992255232,3956261350983,697608520041216,47829633882688,9405457066810,6966210141352,39247992884212]⟩,⟨[fg73r306,fg73r158,fg73r166,fg73r217,fg73r222,fg73r313,fg73r169,fg73r247,fg73r312,fg73r317,fg73r167,fg73r318],[1,95659267765376,697608520041216,312000669627904,96153020718384,93923952956957,253144992255232,47829633882688,3956261350983,9405457066810,253144992255232,6966210141352]⟩,⟨[fg73r306,fg73r159,fg73r222,fg73r157,fg73r245,fg73r313,fg73r169,fg73r189,fg73r217,fg73r312,fg73r317,fg73r221,fg73r178,fg73r318],[1,253144992255232,96153020718384,348804260020608,47829633882688,93923952956957,253144992255232,348804260020608,407659937393280,3956261350983,9405457066810,95659267765376,697608520041216,6966210141352]⟩,⟨[fg73r306,fg73r70,fg73r200,fg73r28,fg73r313,fg73r169,fg73r161,fg73r247,fg73r312,fg73r317,fg73r222,fg73r217,fg73r318],[3,540122795551360,1080245591102720,573955606592256,281771858870871,506289984510464,253144992255232,143488901648064,11868784052949,28216371200430,35314069899920,1763102607731200,20898630424056]⟩,⟨[fg73r306,fg73r157,fg73r319,fg73r166,fg73r320,fg73r169,fg73r321,fg73r322,fg73r245,fg73r214,fg73r308,fg73r323,fg73r217,fg73r300],[5,1265724961276160,-19781306754915,2222317638929920,1482199733805713,1265724961276160,731441331082112,253144992255232,239148169413440,478296338826880,47027285334050,34831050706760,800568371373824,196239964421060]⟩,⟨[fg73r191,fg73r161,fg73r253,fg73r176,fg73r162,fg73r160,fg73r169,fg73r254,fg73r255,fg73r256,fg73r164,fg73r165,fg73r175,fg73r168],[5,192256,769024,769024,569716,43440,769024,22016,384512,22016,31605,26710,384512,148224]⟩,⟨[fg73r191,fg73r255,fg73r176,fg73r162,fg73r256,fg73r160,fg73r169,fg73r175,fg73r254,fg73r161,fg73r164,fg73r165,fg73r168,fg73r253],[5,384512,769024,569716,22016,43440,769024,384512,22016,192256,31605,26710,148224,769024]⟩,⟨[fg73r191,fg73r255,fg73r176,fg73r162,fg73r160,fg73r169,fg73r175,fg73r76,fg73r254,fg73r256,fg73r164,fg73r165,fg73r161,fg73r253],[1,86784,173568,94180,8688,173568,136192,49408,34048,34048,6321,5342,18688,173568]⟩,⟨[fg73r191,fg73r255,fg73r176,fg73r162,fg73r160,fg73r169,fg73r161,fg73r76,fg73r175,fg73r254,fg73r256,fg73r164,fg73r165,fg73r253],[1,86784,173568,94180,8688,173568,18688,49408,136192,34048,34048,6321,5342,173568]⟩,⟨[fg73r250,fg73r257,fg73r258,fg73r200,fg73r161,fg73r259,fg73r160,fg73r169,fg73r76,fg73r102,fg73r260,fg73r201,fg73r202,fg73r204],[15,657,1189632,2715648,1357824,849152,130320,1526016,1189632,676864,340480,94815,80130,1278834]⟩,⟨[fg73r250,fg73r204,fg73r181,fg73r200,fg73r261,fg73r161,fg73r160,fg73r169,fg73r76,fg73r258,fg73r189,fg73r201,fg73r205,fg73r102],[5,426278,80349,905216,396544,452608,43440,508672,396544,396544,340480,31605,26710,452608]⟩,⟨[fg73r250,fg73r102,fg73r181,fg73r262,fg73r259,fg73r258,fg73r200,fg73r169,fg73r161,fg73r76,fg73r260,fg73r201,fg73r205,fg73r263],[15,676864,241047,-130320,849152,1189632,2715648,1526016,1357824,1189632,340480,94815,80130,-1409154]⟩,⟨[fg73r250,fg73r264,fg73r76,fg73r161,fg73r259,fg73r258,fg73r181,fg73r169,fg73r200,fg73r102,fg73r260,fg73r201,fg73r205,fg73r265],[15,43440,1189632,1357824,849152,1189632,241047,1526016,2715648,676864,340480,94815,80130,-1365714]⟩,⟨[fg73r250,fg73r181,fg73r76,fg73r161,fg73r259,fg73r266,fg73r258,fg73r169,fg73r200,fg73r102,fg73r260,fg73r201,fg73r205,fg73r267],[15,241047,1189632,1357824,849152,130320,1189632,1526016,2715648,676864,340480,94815,80130,1278834]⟩]
private theorem fg73k11:WidePrice73.allOkay73 13 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r250,fg73r161,fg73r222,fg73r268,fg73r160,fg73r169,fg73r200,fg73r189,fg73r269,fg73r270,fg73r271,fg73r102,fg73r204],[3,192256,34220,198272,26064,384512,781056,204288,179309,16026,18963,192256,573002]⟩,⟨[fg73r250,fg73r161,fg73r222,fg73r268,fg73r160,fg73r169,fg73r200,fg73r189,fg73r272,fg73r273,fg73r204,fg73r102,fg73r274],[3,192256,34220,198272,26064,384512,781056,204288,16026,198272,573002,192256,18963]⟩,⟨[fg73r250,fg73r161,fg73r222,fg73r324,fg73r160,fg73r169,fg73r200,fg73r189,fg73r204,fg73r268,fg73r271,fg73r102,fg73r224],[3,192256,34220,179309,26064,384512,781056,204288,573002,198272,18963,192256,16026]⟩,⟨[fg73r250,fg73r161,fg73r222,fg73r177,fg73r268,fg73r200,fg73r169,fg73r76,fg73r206,fg73r325,fg73r24,fg73r271,fg73r28,fg73r326],[3,192256,34220,204288,67041,793088,384512,192256,26064,16026,58174,18963,70206,74142]⟩,⟨[fg73r250,fg73r276,fg73r260,fg73r45,fg73r277,fg73r161,fg73r160,fg73r200,fg73r102,fg73r204,fg73r278,fg73r165,fg73r279,fg73r183],[3,452608,204288,408576,124160,328448,26064,905216,1357824,436810,-328448,18963,16026,138731]⟩,⟨[fg73r250,fg73r278,fg73r277,fg73r260,fg73r102,fg73r160,fg73r157,fg73r280,fg73r204,fg73r281,fg73r45,fg73r201,fg73r228,fg73r229],[1,-260352,96128,164224,220288,8688,192256,164224,447342,356480,424576,6321,5342,59929]⟩,⟨[fg73r250,fg73r227,fg73r278,fg73r28,fg73r282,fg73r208,fg73r169,fg73r229,fg73r200,fg73r76,fg73r201,fg73r228,fg73r172,fg73r206],[1,452608,192256,520704,192256,449186,192256,-29191,520704,192256,6321,5342,68096,8688]⟩,⟨[fg73r250,fg73r283,fg73r200,fg73r172,fg73r161,fg73r229,fg73r208,fg73r169,fg73r278,fg73r206,fg73r201,fg73r228,fg73r28,fg73r284],[1,127168,260352,68096,65088,3353,58658,127168,-3008,8688,6321,5342,130176,3008]⟩,⟨[fg73r250,fg73r204,fg73r161,fg73r278,fg73r261,fg73r189,fg73r160,fg73r169,fg73r229,fg73r76,fg73r200,fg73r102,fg73r201,fg73r228],[5,426278,452608,-396544,396544,340480,43440,508672,80349,396544,905216,452608,31605,26710]⟩,⟨[fg73r250,fg73r169,fg73r278,fg73r161,fg73r76,fg73r102,fg73r160,fg73r200,fg73r204,fg73r260,fg73r45,fg73r165,fg73r285,fg73r286],[5,508672,-396544,452608,396544,508672,43440,905216,426278,396544,849152,31605,26710,80349]⟩,⟨[fg73r250,fg73r102,fg73r161,fg73r287,fg73r259,fg73r278,fg73r160,fg73r217,fg73r204,fg73r200,fg73r260,fg73r201,fg73r231,fg73r232],[3,1966592,576768,1526016,1085440,-1153536,26064,372480,2086986,1153536,68096,18963,16026,200811]⟩,⟨[fg73r250,fg73r200,fg73r278,fg73r28,fg73r161,fg73r288,fg73r160,fg73r289,fg73r169,fg73r204,fg73r172,fg73r201,fg73r231,fg73r232],[5,1301760,-396544,396544,452608,-396544,43440,-508672,508672,426278,340480,31605,26710,80349]⟩,⟨[fg73r250,fg73r278,fg73r161,fg73r261,fg73r102,fg73r160,fg73r290,fg73r200,fg73r204,fg73r169,fg73r214,fg73r201,fg73r231,fg73r232],[1,-198272,130176,198272,260352,8688,198272,260352,323182,62080,68096,6321,5342,35897]⟩,⟨[fg73r250,fg73r206,fg73r189,fg73r236,fg73r208,fg73r169,fg73r200,fg73r284,fg73r241,fg73r28,fg73r291,fg73r201,fg73r248,fg73r220],[5,43440,384512,192256,1092394,961280,2219008,22016,532736,1257728,22016,31605,26710,145955]⟩,⟨[fg73r250,fg73r160,fg73r157,fg73r259,fg73r204,fg73r292,fg73r294,fg73r169,fg73r293,fg73r102,fg73r260,fg73r201,fg73r248,fg73r220],[15,130320,4109568,885248,533874,2883840,4313856,2883840,408576,8174848,340480,94815,80130,437865]⟩,⟨[fg73r250,fg73r327,fg73r206,fg73r278,fg73r200,fg73r239,fg73r208,fg73r169,fg73r293,fg73r217,fg73r172,fg73r201,fg73r248,fg73r220],[1,328448,8688,520704,520704,68096,411810,192256,173568,18688,68096,6321,5342,111303]⟩,⟨[fg73r250,fg73r166,fg73r206,fg73r157,fg73r237,fg73r235,fg73r208,fg73r169,fg73r278,fg73r293,fg73r214,fg73r201,fg73r248,fg73r220],[3,985344,26064,576768,1177600,973312,578534,576768,576768,192256,204288,18963,16026,87573]⟩,⟨[fg73r250,fg73r293,fg73r157,fg73r296,fg73r260,fg73r160,fg73r169,fg73r204,fg73r217,fg73r45,fg73r201,fg73r248,fg73r294,fg73r220],[3,164224,492672,576768,1069440,26064,576768,436810,989312,3004032,18963,16026,1357824,87573]⟩,⟨[fg73r250,fg73r200,fg73r292,fg73r206,fg73r289,fg73r208,fg73r169,fg73r28,fg73r278,fg73r189,fg73r201,fg73r248,fg73r288,fg73r220],[3,781056,452608,26064,-1233664,442342,576768,328448,124160,204288,18963,16026,124160,87573]⟩,⟨[fg73r250,fg73r297,fg73r200,fg73r293,fg73r28,fg73r278,fg73r208,fg73r169,fg73r206,fg73r292,fg73r260,fg73r201,fg73r205,fg73r189],[27,788157,8511488,1481984,2956032,4081408,3981078,5190912,234576,1109504,364544,170667,144234,744960]⟩,⟨[fg73r250,fg73r102,fg73r278,fg73r76,fg73r262,fg73r259,fg73r298,fg73r169,fg73r200,fg73r161,fg73r260,fg73r201,fg73r285,fg73r263],[15,676864,-1189632,1189632,-130320,849152,241047,1526016,2715648,1357824,340480,94815,80130,-1409154]⟩,⟨[fg73r250,fg73r161,fg73r102,fg73r260,fg73r262,fg73r278,fg73r76,fg73r169,fg73r263,fg73r200,fg73r45,fg73r165,fg73r285,fg73r299],[5,452608,508672,396544,-43440,-396544,396544,508672,-469718,905216,849152,31605,26710,80349]⟩,⟨[fg73r250,fg73r300,fg73r28,fg73r293,fg73r262,fg73r278,fg73r200,fg73r169,fg73r263,fg73r292,fg73r260,fg73r201,fg73r285,fg73r189],[27,788157,2956032,1481984,-234576,4081408,8511488,5190912,3981078,1109504,364544,170667,144234,744960]⟩,⟨[fg73r250,fg73r102,fg73r264,fg73r76,fg73r301,fg73r259,fg73r278,fg73r169,fg73r200,fg73r161,fg73r260,fg73r201,fg73r285,fg73r265],[15,676864,43440,1189632,241047,849152,-1189632,1526016,2715648,1357824,340480,94815,80130,-1365714]⟩,⟨[fg73r250,fg73r264,fg73r102,fg73r260,fg73r76,fg73r278,fg73r292,fg73r169,fg73r200,fg73r259,fg73r161,fg73r165,fg73r285,fg73r265],[3,8688,360350,68096,270066,-109368,160698,401622,510990,41272,175146,18963,16026,-16026]⟩,⟨[fg73r250,fg73r302,fg73r265,fg73r28,fg73r293,fg73r200,fg73r278,fg73r169,fg73r206,fg73r292,fg73r260,fg73r201,fg73r285,fg73r189],[27,788157,3981078,2956032,1481984,8511488,4081408,5190912,234576,1109504,364544,170667,144234,744960]⟩,⟨[fg73r250,fg73r260,fg73r278,fg73r76,fg73r28,fg73r266,fg73r293,fg73r169,fg73r200,fg73r161,fg73r45,fg73r201,fg73r285,fg73r206],[1,63239,17110,63198,26824,8238,26783,133874,223937,58382,121621,6321,5342,450]⟩]
private theorem fg73k12:WidePrice73.allOkay73 13 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r156,fg73r196,fg73r162,fg73r328,fg73r166,fg73r160,fg73r169,fg73r329,fg73r176,fg73r330,fg73r331,fg73r164,fg73r165,fg73r175,fg73r173],[1,30688,-89896,30688,65440,3632,96128,30688,65440,17376,17376,3547,2626,65440,96128]⟩,⟨[fg73r198,fg73r161,fg73r222,fg73r268,fg73r160,fg73r169,fg73r200,fg73r189,fg73r332,fg73r270,fg73r271,fg73r333,fg73r102,fg73r204],[3,96128,14632,10641,10896,192256,392640,104256,89551,7878,10641,89551,96128,287302]⟩,⟨[fg73r198,fg73r223,fg73r76,fg73r161,fg73r259,fg73r334,fg73r160,fg73r169,fg73r102,fg73r260,fg73r200,fg73r270,fg73r332,fg73r222,fg73r204],[5,17735,200384,227008,142464,50096,18160,253632,111168,57920,454016,13130,50096,157976,282598]⟩,⟨[fg73r198,fg73r222,fg73r76,fg73r161,fg73r259,fg73r160,fg73r169,fg73r200,fg73r102,fg73r260,fg73r272,fg73r335,fg73r204,fg73r334,fg73r274],[5,157976,200384,227008,142464,18160,253632,454016,111168,57920,13130,50096,211658,50096,17735]⟩,⟨[fg73r198,fg73r76,fg73r223,fg73r259,fg73r334,fg73r160,fg73r169,fg73r102,fg73r260,fg73r272,fg73r200,fg73r204,fg73r335,fg73r222,fg73r161],[5,200384,17735,142464,50096,18160,253632,111168,57920,13130,454016,282598,50096,157976,227008]⟩,⟨[fg73r198,fg73r222,fg73r76,fg73r161,fg73r259,fg73r24,fg73r208,fg73r169,fg73r200,fg73r28,fg73r260,fg73r206,fg73r334,fg73r336,fg73r224],[1,14336,27792,36772,2604,43148,5814,59356,103088,29544,11584,3632,3547,3547,2626]⟩,⟨[fg73r198,fg73r161,fg73r222,fg73r177,fg73r268,fg73r200,fg73r169,fg73r76,fg73r206,fg73r24,fg73r337,fg73r271,fg73r333,fg73r28,fg73r326],[3,96128,14632,104256,10641,400768,192256,96128,10896,27578,7878,10641,23634,35706,34530]⟩,⟨[fg73r198,fg73r278,fg73r166,fg73r76,fg73r208,fg73r169,fg73r296,fg73r206,fg73r330,fg73r331,fg73r165,fg73r218,fg73r239,fg73r238],[1,48064,261760,165632,130318,96128,48064,3632,17376,17376,3547,2626,82816,-14802]⟩,⟨[fg73r198,fg73r206,fg73r259,fg73r293,fg73r208,fg73r169,fg73r217,fg73r338,fg73r166,fg73r330,fg73r331,fg73r165,fg73r218,fg73r278,fg73r238],[3,10896,52128,113504,225322,288384,4624,170256,955536,52128,52128,10641,7878,288384,-44406]⟩,⟨[fg73r198,fg73r76,fg73r204,fg73r339,fg73r166,fg73r160,fg73r169,fg73r278,fg73r240,fg73r330,fg73r331,fg73r165,fg73r218,fg73r238],[1,165632,31682,34752,261760,3632,96128,-34752,165632,17376,17376,3547,2626,26606]⟩,⟨[fg73r198,fg73r240,fg73r278,fg73r200,fg73r339,fg73r238,fg73r160,fg73r169,fg73r166,fg73r330,fg73r331,fg73r165,fg73r218,fg73r28,fg73r204],[1,165632,-34752,165632,34752,26606,3632,96128,96128,17376,17376,3547,2626,165632,31682]⟩,⟨[fg73r242,fg73r303,fg73r162,fg73r340,fg73r166,fg73r160,fg73r169,fg73r341,fg73r176,fg73r247,fg73r165,fg73r244,fg73r175,fg73r173],[1,78742862244928,-235734833781776,78742862244928,174402130010304,3956261350983,253144992255232,78742862244928,174402130010304,47829633882688,9405457066810,6966210141352,174402130010304,253144992255232]⟩,⟨[fg73r242,fg73r162,fg73r175,fg73r174,fg73r160,fg73r169,fg73r176,fg73r102,fg73r247,fg73r165,fg73r244,fg73r342,fg73r343],[1,-156991971536848,253144992255232,253144992255232,3956261350983,253144992255232,348804260020608,157485724489856,47829633882688,9405457066810,6966210141352,47829633882688,47829633882688]⟩,⟨[fg73r306,fg73r257,fg73r344,fg73r217,fg73r161,fg73r345,fg73r160,fg73r169,fg73r157,fg73r102,fg73r247,fg73r308,fg73r309,fg73r310],[1,48301919316,108024559110272,407659937393280,120389850455168,108024559110272,3956261350983,132755141800064,240779700910336,24730582689792,47829633882688,9405457066810,6966210141352,118168903912604]⟩,⟨[fg73r306,fg73r102,fg73r181,fg73r319,fg73r345,fg73r344,fg73r217,fg73r169,fg73r161,fg73r157,fg73r247,fg73r308,fg73r311,fg73r320],[1,24730582689792,20946932343372,-3956261350983,108024559110272,108024559110272,407659937393280,132755141800064,120389850455168,240779700910336,47829633882688,9405457066810,6966210141352,-122125165263587]⟩,⟨[fg73r306,fg73r346,fg73r157,fg73r161,fg73r345,fg73r344,fg73r181,fg73r169,fg73r217,fg73r102,fg73r247,fg73r308,fg73r311,fg73r347],[1,1318753783661,240779700910336,120389850455168,108024559110272,108024559110272,20946932343372,132755141800064,407659937393280,24730582689792,47829633882688,9405457066810,6966210141352,-120806411479926]⟩,⟨[fg73r306,fg73r181,fg73r157,fg73r161,fg73r345,fg73r266,fg73r344,fg73r169,fg73r217,fg73r102,fg73r247,fg73r308,fg73r311,fg73r225],[1,20946932343372,240779700910336,120389850455168,108024559110272,3956261350983,108024559110272,132755141800064,407659937393280,24730582689792,47829633882688,9405457066810,6966210141352,118168903912604]⟩,⟨[fg73r306,fg73r310,fg73r181,fg73r217,fg73r200,fg73r161,fg73r160,fg73r169,fg73r348,fg73r344,fg73r247,fg73r308,fg73r311,fg73r289],[1,118168903912604,20946932343372,648439638303616,240779700910336,120389850455168,3956261350983,132755141800064,-108024559110272,108024559110272,47829633882688,9405457066810,6966210141352,-24730582689792]⟩,⟨[fg73r306,fg73r222,fg73r157,fg73r349,fg73r160,fg73r169,fg73r28,fg73r217,fg73r247,fg73r332,fg73r350,fg73r351,fg73r161,fg73r310],[3,35314069899920,1080245591102720,270061397775680,11868784052949,506289984510464,33832811040896,1222979812179840,143488901648064,241845026575250,20898630424056,28216371200430,253144992255232,786604948178900]⟩,⟨[fg73r306,fg73r161,fg73r352,fg73r157,fg73r28,fg73r222,fg73r160,fg73r169,fg73r247,fg73r217,fg73r350,fg73r332,fg73r349,fg73r310],[3,253144992255232,28216371200430,1080245591102720,33832811040896,35314069899920,11868784052949,506289984510464,143488901648064,1222979812179840,20898630424056,270061397775680,270061397775680,899470432980620]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r349,fg73r28,fg73r160,fg73r169,fg73r217,fg73r247,fg73r353,fg73r335,fg73r310,fg73r272],[3,253144992255232,35314069899920,1080245591102720,270061397775680,33832811040896,11868784052949,506289984510464,1222979812179840,143488901648064,20898630424056,270061397775680,786604948178900,28216371200430]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r28,fg73r349,fg73r313,fg73r169,fg73r217,fg73r247,fg73r353,fg73r351,fg73r312,fg73r354],[3,253144992255232,35314069899920,1080245591102720,33832811040896,270061397775680,168906374069151,506289984510464,1222979812179840,143488901648064,20898630424056,28216371200430,11868784052949,241845026575250]⟩,⟨[fg73r306,fg73r161,fg73r157,fg73r28,fg73r222,fg73r160,fg73r169,fg73r217,fg73r247,fg73r353,fg73r335,fg73r310,fg73r352,fg73r349],[3,253144992255232,1080245591102720,33832811040896,35314069899920,11868784052949,506289984510464,1222979812179840,143488901648064,20898630424056,270061397775680,899470432980620,28216371200430,270061397775680]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r28,fg73r354,fg73r313,fg73r169,fg73r217,fg73r247,fg73r312,fg73r349,fg73r351,fg73r318],[3,253144992255232,35314069899920,1080245591102720,33832811040896,241845026575250,168906374069151,506289984510464,1222979812179840,143488901648064,11868784052949,270061397775680,28216371200430,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r157,fg73r28,fg73r355,fg73r160,fg73r169,fg73r217,fg73r247,fg73r310,fg73r222,fg73r352,fg73r349,fg73r318],[3,253144992255232,1080245591102720,33832811040896,270061397775680,11868784052949,506289984510464,1222979812179840,143488901648064,899470432980620,35314069899920,28216371200430,270061397775680,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r28,fg73r349,fg73r160,fg73r169,fg73r217,fg73r247,fg73r310,fg73r317,fg73r332,fg73r318],[3,253144992255232,35314069899920,1080245591102720,33832811040896,270061397775680,11868784052949,506289984510464,1222979812179840,143488901648064,786604948178900,28216371200430,270061397775680,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r28,fg73r349,fg73r160,fg73r169,fg73r217,fg73r247,fg73r310,fg73r317,fg73r335,fg73r318],[3,253144992255232,35314069899920,1080245591102720,33832811040896,270061397775680,11868784052949,506289984510464,1222979812179840,143488901648064,786604948178900,28216371200430,270061397775680,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r28,fg73r349,fg73r160,fg73r169,fg73r217,fg73r247,fg73r310,fg73r317,fg73r355,fg73r318],[3,253144992255232,35314069899920,1080245591102720,33832811040896,270061397775680,11868784052949,506289984510464,1222979812179840,143488901648064,786604948178900,28216371200430,270061397775680,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r166,fg73r349,fg73r313,fg73r169,fg73r217,fg73r247,fg73r312,fg73r317,fg73r354,fg73r318],[3,253144992255232,35314069899920,1046412780061824,33832811040896,270061397775680,281771858870871,506289984510464,1222979812179840,143488901648064,11868784052949,28216371200430,270061397775680,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r157,fg73r166,fg73r222,fg73r313,fg73r169,fg73r217,fg73r247,fg73r312,fg73r317,fg73r354,fg73r349,fg73r318],[3,253144992255232,1046412780061824,33832811040896,35314069899920,281771858870871,506289984510464,1222979812179840,143488901648064,11868784052949,28216371200430,270061397775680,270061397775680,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r349,fg73r313,fg73r169,fg73r28,fg73r217,fg73r247,fg73r312,fg73r317,fg73r354,fg73r318],[3,253144992255232,35314069899920,1080245591102720,270061397775680,281771858870871,506289984510464,33832811040896,1222979812179840,143488901648064,11868784052949,28216371200430,270061397775680,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r157,fg73r222,fg73r313,fg73r169,fg73r28,fg73r217,fg73r247,fg73r312,fg73r317,fg73r354,fg73r349,fg73r318],[3,253144992255232,1080245591102720,35314069899920,281771858870871,506289984510464,33832811040896,1222979812179840,143488901648064,11868784052949,28216371200430,270061397775680,270061397775680,20898630424056]⟩]
private theorem fg73k13:WidePrice73.allOkay73 14 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r306,fg73r276,fg73r161,fg73r102,fg73r356,fg73r217,fg73r160,fg73r247,fg73r157,fg73r310,fg73r357,fg73r244,fg73r358,fg73r183],[1,41217637816320,20608818908160,123652913448960,116268086673536,291391850719744,3956261350983,47829633882688,273753811163392,134655959039132,-116268086673536,9405457066810,6966210141352,29190459906636]⟩,⟨[fg73r306,fg73r200,fg73r357,fg73r102,fg73r217,fg73r160,fg73r356,fg73r359,fg73r310,fg73r247,fg73r308,fg73r360,fg73r229],[1,253144992255232,-126572496127616,61826456724480,534232433520896,3956261350983,126572496127616,30913228362240,155264777947292,47829633882688,9405457066810,6966210141352,24038255179596]⟩,⟨[fg73r306,fg73r361,fg73r161,fg73r356,fg73r157,fg73r217,fg73r160,fg73r169,fg73r229,fg73r357,fg73r247,fg73r308,fg73r360,fg73r310],[1,20608818908160,20608818908160,95659267765376,232536173347072,312000669627904,3956261350983,41217637816320,18886050452556,-95659267765376,47829633882688,9405457066810,6966210141352,93438321222812]⟩,⟨[fg73r306,fg73r217,fg73r357,fg73r161,fg73r362,fg73r157,fg73r160,fg73r310,fg73r189,fg73r245,fg73r102,fg73r308,fg73r360,fg73r169,fg73r229],[1,407659937393280,-108024559110272,120389850455168,108024559110272,240779700910336,3956261350983,118168903912604,95659267765376,47829633882688,120389850455168,9405457066810,6966210141352,132755141800064,20946932343372]⟩,⟨[fg73r306,fg73r169,fg73r357,fg73r161,fg73r157,fg73r356,fg73r160,fg73r217,fg73r310,fg73r102,fg73r247,fg73r244,fg73r323,fg73r286],[1,24730582689792,-108024559110272,12365291344896,240779700910336,108024559110272,3956261350983,299635378283008,118168903912604,24730582689792,47829633882688,9405457066810,6966210141352,20946932343372]⟩,⟨[fg73r306,fg73r356,fg73r157,fg73r217,fg73r102,fg73r357,fg73r160,fg73r310,fg73r363,fg73r247,fg73r308,fg73r364,fg73r232],[1,126572496127616,253144992255232,312000669627904,61826456724480,-126572496127616,3956261350983,155264777947292,30913228362240,47829633882688,9405457066810,6966210141352,24038255179596]⟩,⟨[fg73r306,fg73r310,fg73r357,fg73r161,fg73r217,fg73r365,fg73r157,fg73r160,fg73r356,fg73r169,fg73r247,fg73r308,fg73r364,fg73r232],[1,93438321222812,-95659267765376,20608818908160,291391850719744,20608818908160,232536173347072,3956261350983,95659267765376,41217637816320,47829633882688,9405457066810,6966210141352,18886050452556]⟩,⟨[fg73r306,fg73r189,fg73r161,fg73r157,fg73r362,fg73r357,fg73r160,fg73r310,fg73r217,fg73r245,fg73r102,fg73r308,fg73r364,fg73r169,fg73r232],[1,95659267765376,120389850455168,240779700910336,108024559110272,-108024559110272,3956261350983,118168903912604,407659937393280,47829633882688,120389850455168,9405457066810,6966210141352,132755141800064,20946932343372]⟩,⟨[fg73r306,fg73r366,fg73r157,fg73r292,fg73r367,fg73r313,fg73r169,fg73r217,fg73r312,fg73r357,fg73r245,fg73r244,fg73r316,fg73r189,fg73r238],[9,33832811040896,2312137741337984,793267787806592,506289984510464,1790229923551749,2278304930297088,3162649452029056,35606352158847,1485037142490496,430466704944192,84649113601290,62695891272168,759434976765696,-353231935957908]⟩,⟨[fg73r306,fg73r368,fg73r217,fg73r102,fg73r357,fg73r313,fg73r169,fg73r312,fg73r200,fg73r247,fg73r244,fg73r316,fg73r292,fg73r238],[3,157485724489856,1667443339965824,601949252275840,157485724489856,596743307850583,759434976765696,11868784052949,759434976765696,143488901648064,28216371200430,20898630424056,444463527785984,-117743978652636]⟩,⟨[fg73r306,fg73r312,fg73r345,fg73r367,fg73r313,fg73r169,fg73r217,fg73r338,fg73r166,fg73r247,fg73r244,fg73r316,fg73r357,fg73r238],[3,11868784052949,143488901648064,300974626137920,596743307850583,759434976765696,2276391003662560,451461939206880,2544287499330528,143488901648064,28216371200430,20898630424056,759434976765696,-117743978652636]⟩,⟨[fg73r306,fg73r217,fg73r312,fg73r357,fg73r367,fg73r369,fg73r313,fg73r169,fg73r370,fg73r247,fg73r244,fg73r316,fg73r200,fg73r238],[3,1571784072200448,11868784052949,1046412780061824,444463527785984,286977803296128,596743307850583,759434976765696,253144992255232,143488901648064,28216371200430,20898630424056,1839680567868416,-117743978652636]⟩,⟨[fg73r306,fg73r370,fg73r217,fg73r369,fg73r357,fg73r313,fg73r169,fg73r312,fg73r367,fg73r247,fg73r244,fg73r316,fg73r200,fg73r238],[3,253144992255232,1571784072200448,286977803296128,1046412780061824,596743307850583,759434976765696,11868784052949,444463527785984,143488901648064,28216371200430,20898630424056,1839680567868416,-117743978652636]⟩,⟨[fg73r306,fg73r367,fg73r217,fg73r357,fg73r313,fg73r169,fg73r322,fg73r312,fg73r292,fg73r157,fg73r247,fg73r308,fg73r371,fg73r220],[3,64746039403136,1065494087689984,194238118209408,596743307850583,759434976765696,46369842543360,11868784052949,333347645839488,759434976765696,143488901648064,28216371200430,20898630424056,117743978652636]⟩,⟨[fg73r306,fg73r297,fg73r217,fg73r367,fg73r357,fg73r313,fg73r169,fg73r322,fg73r312,fg73r292,fg73r157,fg73r247,fg73r308,fg73r311],[3,117743978652636,1065494087689984,64746039403136,194238118209408,596743307850583,759434976765696,46369842543360,11868784052949,333347645839488,759434976765696,143488901648064,28216371200430,20898630424056]⟩,⟨[fg73r306,fg73r102,fg73r357,fg73r157,fg73r319,fg73r169,fg73r298,fg73r356,fg73r217,fg73r161,fg73r247,fg73r308,fg73r323,fg73r320],[1,24730582689792,-108024559110272,240779700910336,-3956261350983,24730582689792,20946932343372,108024559110272,299635378283008,12365291344896,47829633882688,9405457066810,6966210141352,-122125165263587]⟩,⟨[fg73r306,fg73r161,fg73r356,fg73r319,fg73r357,fg73r157,fg73r169,fg73r320,fg73r217,fg73r102,fg73r247,fg73r244,fg73r323,fg73r299],[1,12365291344896,108024559110272,-3956261350983,-108024559110272,240779700910336,24730582689792,-122125165263587,299635378283008,24730582689792,47829633882688,9405457066810,6966210141352,20946932343372]⟩,⟨[fg73r306,fg73r319,fg73r45,fg73r246,fg73r166,fg73r357,fg73r320,fg73r169,fg73r367,fg73r157,fg73r217,fg73r366,fg73r308,fg73r323,fg73r300],[3,-11868784052949,430466704944192,143488901648064,1046412780061824,759434976765696,596743307850583,759434976765696,300974626137920,902923878413760,922005186041920,143488901648064,28216371200430,20898630424056,117743978652636]⟩,⟨[fg73r306,fg73r357,fg73r319,fg73r217,fg73r372,fg73r166,fg73r169,fg73r373,fg73r320,fg73r247,fg73r308,fg73r323,fg73r300],[1,126572496127616,-3956261350983,312000669627904,222231763892992,697608520041216,253144992255232,126572496127616,347068945212189,47829633882688,9405457066810,6966210141352,39247992884212]⟩,⟨[fg73r306,fg73r319,fg73r320,fg73r345,fg73r367,fg73r169,fg73r217,fg73r338,fg73r166,fg73r247,fg73r308,fg73r323,fg73r357,fg73r300],[3,-11868784052949,596743307850583,143488901648064,300974626137920,759434976765696,2276391003662560,451461939206880,2544287499330528,143488901648064,28216371200430,20898630424056,759434976765696,117743978652636]⟩,⟨[fg73r306,fg73r319,fg73r357,fg73r217,fg73r320,fg73r374,fg73r169,fg73r367,fg73r375,fg73r247,fg73r308,fg73r323,fg73r157,fg73r166],[1,-3956261350983,96153020718384,375608930487152,158025966769213,95659267765376,253144992255232,32051006906128,156991971536848,47829633882688,9405457066810,6966210141352,96153020718384,601455499322832]⟩,⟨[fg73r306,fg73r319,fg73r367,fg73r374,fg73r320,fg73r169,fg73r357,fg73r217,fg73r375,fg73r247,fg73r308,fg73r323,fg73r157,fg73r166],[1,-3956261350983,32051006906128,95659267765376,158025966769213,253144992255232,96153020718384,375608930487152,156991971536848,47829633882688,9405457066810,6966210141352,96153020718384,601455499322832]⟩,⟨[fg73r306,fg73r300,fg73r157,fg73r319,fg73r357,fg73r169,fg73r217,fg73r320,fg73r292,fg73r247,fg73r308,fg73r323,fg73r348,fg73r289],[3,117743978652636,601949252275840,-11868784052949,157485724489856,759434976765696,1222979812179840,596743307850583,601949252275840,143488901648064,28216371200430,20898630424056,157485724489856,-916920701255552]⟩,⟨[fg73r306,fg73r102,fg73r346,fg73r157,fg73r301,fg73r169,fg73r357,fg73r356,fg73r217,fg73r161,fg73r247,fg73r308,fg73r323,fg73r347],[1,24730582689792,1318753783661,240779700910336,20946932343372,24730582689792,-108024559110272,108024559110272,299635378283008,12365291344896,47829633882688,9405457066810,6966210141352,-120806411479926]⟩,⟨[fg73r306,fg73r346,fg73r356,fg73r157,fg73r357,fg73r102,fg73r169,fg73r217,fg73r347,fg73r161,fg73r247,fg73r244,fg73r323,fg73r376],[1,1318753783661,108024559110272,240779700910336,-108024559110272,24730582689792,24730582689792,299635378283008,-120806411479926,12365291344896,47829633882688,9405457066810,6966210141352,20946932343372]⟩,⟨[fg73r306,fg73r302,fg73r347,fg73r367,fg73r217,fg73r357,fg73r169,fg73r322,fg73r312,fg73r292,fg73r157,fg73r247,fg73r308,fg73r323],[3,117743978652636,596743307850583,64746039403136,1065494087689984,194238118209408,759434976765696,46369842543360,11868784052949,333347645839488,759434976765696,143488901648064,28216371200430,20898630424056]⟩,⟨[fg73r306,fg73r357,fg73r157,fg73r292,fg73r266,fg73r367,fg73r356,fg73r217,fg73r161,fg73r169,fg73r247,fg73r308,fg73r323,fg73r225],[1,-17170948968272,244312641294592,34827983918232,3956261350983,17497561946504,69663634807784,320498740638992,8832350960640,104985371679024,47829633882688,9405457066810,6966210141352,6451931414620]⟩,⟨[fg73r191,fg73r196,fg73r162,fg73r328,fg73r166,fg73r160,fg73r169,fg73r329,fg73r176,fg73r330,fg73r331,fg73r164,fg73r165,fg73r175,fg73r173],[1,62080,-178844,62080,130176,8688,192256,62080,130176,34048,34048,6321,5342,130176,192256]⟩,⟨[fg73r250,fg73r222,fg73r76,fg73r161,fg73r259,fg73r334,fg73r160,fg73r169,fg73r200,fg73r102,fg73r260,fg73r332,fg73r270,fg73r336,fg73r204],[15,964188,1189632,1357824,849152,297408,130320,1526016,2715648,676864,340480,202593,80130,94815,1278834]⟩,⟨[fg73r250,fg73r222,fg73r76,fg73r161,fg73r259,fg73r334,fg73r160,fg73r169,fg73r200,fg73r102,fg73r260,fg73r272,fg73r335,fg73r204,fg73r274],[15,964188,1189632,1357824,849152,297408,130320,1526016,2715648,676864,340480,80130,297408,1278834,94815]⟩,⟨[fg73r250,fg73r222,fg73r76,fg73r161,fg73r259,fg73r355,fg73r160,fg73r169,fg73r200,fg73r102,fg73r260,fg73r204,fg73r334,fg73r336,fg73r224],[15,964188,1189632,1357824,849152,202593,130320,1526016,2715648,676864,340480,1278834,297408,94815,80130]⟩,⟨[fg73r250,fg73r222,fg73r76,fg73r161,fg73r259,fg73r334,fg73r102,fg73r169,fg73r200,fg73r206,fg73r260,fg73r337,fg73r165,fg73r336,fg73r326],[15,964188,1189632,1357824,849152,297408,676864,1526016,2715648,130320,340480,80130,37797,57018,1409154]⟩]
private theorem fg73k14:WidePrice73.allOkay73 14 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r250,fg73r296,fg73r166,fg73r206,fg73r76,fg73r208,fg73r169,fg73r278,fg73r330,fg73r331,fg73r201,fg73r248,fg73r239,fg73r220],[1,96128,520704,8688,328448,256930,192256,96128,34048,34048,6321,5342,164224,29191]⟩,⟨[fg73r250,fg73r206,fg73r259,fg73r293,fg73r208,fg73r169,fg73r217,fg73r338,fg73r166,fg73r330,fg73r331,fg73r201,fg73r248,fg73r278,fg73r220],[3,26064,102144,226304,442342,576768,11008,339456,1901568,102144,102144,18963,16026,576768,87573]⟩,⟨[fg73r250,fg73r76,fg73r204,fg73r339,fg73r160,fg73r169,fg73r278,fg73r251,fg73r330,fg73r331,fg73r201,fg73r248,fg73r166,fg73r252],[1,328448,62830,68096,8688,192256,-68096,328448,34048,34048,6321,5342,520704,52921]⟩,⟨[fg73r250,fg73r278,fg73r200,fg73r339,fg73r251,fg73r160,fg73r169,fg73r252,fg73r166,fg73r330,fg73r331,fg73r201,fg73r248,fg73r28,fg73r204],[1,-68096,328448,68096,328448,8688,192256,52921,192256,34048,34048,6321,5342,328448,62830]⟩]
private theorem fg73k15:WidePrice73.allOkay73 14 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r198,fg73r222,fg73r76,fg73r161,fg73r259,fg73r334,fg73r160,fg73r169,fg73r200,fg73r102,fg73r260,fg73r377,fg73r270,fg73r336,fg73r378,fg73r204],[5,157976,200384,227008,142464,17735,18160,253632,454016,111168,57920,32361,13130,17735,32361,211658]⟩,⟨[fg73r198,fg73r161,fg73r222,fg73r268,fg73r345,fg73r379,fg73r160,fg73r169,fg73r102,fg73r200,fg73r76,fg73r270,fg73r377,fg73r271,fg73r366,fg73r204],[10,439828,287576,35470,242364,89551,36320,521452,208148,950596,358204,26260,89551,35470,115840,480068]⟩,⟨[fg73r198,fg73r222,fg73r76,fg73r161,fg73r259,fg73r334,fg73r102,fg73r169,fg73r200,fg73r206,fg73r260,fg73r165,fg73r380,fg73r336,fg73r378,fg73r326],[5,157976,200384,227008,142464,10706,111168,253632,454016,18160,57920,7029,13130,10706,39390,229818]⟩,⟨[fg73r198,fg73r206,fg73r222,fg73r268,fg73r345,fg73r379,fg73r161,fg73r169,fg73r28,fg73r200,fg73r76,fg73r325,fg73r24,fg73r381,fg73r366,fg73r326],[1,3632,14336,7878,2604,3547,36772,59356,13788,103088,27792,2626,27392,3547,11584,25698]⟩,⟨[fg73r198,fg73r206,fg73r222,fg73r268,fg73r345,fg73r379,fg73r161,fg73r169,fg73r102,fg73r200,fg73r76,fg73r381,fg73r380,fg73r271,fg73r366,fg73r326],[7,25424,209920,14058,182580,65917,312188,360708,150012,652492,263668,10771,18382,14058,81088,344238]⟩,⟨[fg73r198,fg73r217,fg73r206,fg73r382,fg73r293,fg73r295,fg73r208,fg73r169,fg73r343,fg73r278,fg73r383,fg73r384,fg73r165,fg73r218,fg73r200,fg73r238],[3,130880,10896,52128,261760,444768,521834,288384,52128,733152,52128,52128,10641,7878,785280,-155598]⟩,⟨[fg73r198,fg73r217,fg73r295,fg73r293,fg73r278,fg73r208,fg73r169,fg73r206,fg73r382,fg73r343,fg73r383,fg73r384,fg73r165,fg73r218,fg73r200,fg73r238],[3,130880,444768,261760,733152,521834,288384,10896,52128,52128,52128,52128,10641,7878,785280,-155598]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r28,fg73r349,fg73r160,fg73r169,fg73r217,fg73r247,fg73r377,fg73r350,fg73r351,fg73r385,fg73r310],[3,253144992255232,35314069899920,1080245591102720,33832811040896,28216371200430,11868784052949,506289984510464,1222979812179840,143488901648064,241845026575250,20898630424056,28216371200430,241845026575250,786604948178900]⟩,⟨[fg73r306,fg73r352,fg73r157,fg73r161,fg73r345,fg73r386,fg73r160,fg73r169,fg73r102,fg73r247,fg73r217,fg73r350,fg73r377,fg73r222,fg73r310],[1,9405457066810,240779700910336,120389850455168,108024559110272,27006139777568,3956261350983,132755141800064,24730582689792,47829633882688,407659937393280,6966210141352,27006139777568,83787729373488,155790732179844]⟩,⟨[fg73r306,fg73r222,fg73r157,fg73r161,fg73r345,fg73r160,fg73r169,fg73r217,fg73r102,fg73r247,fg73r353,fg73r387,fg73r310,fg73r386,fg73r272],[1,83787729373488,240779700910336,120389850455168,108024559110272,3956261350983,132755141800064,407659937393280,24730582689792,47829633882688,6966210141352,27006139777568,118168903912604,27006139777568,9405457066810]⟩,⟨[fg73r306,fg73r157,fg73r352,fg73r345,fg73r386,fg73r160,fg73r169,fg73r102,fg73r247,fg73r353,fg73r217,fg73r310,fg73r387,fg73r222,fg73r161],[1,240779700910336,9405457066810,108024559110272,27006139777568,3956261350983,132755141800064,24730582689792,47829633882688,6966210141352,407659937393280,155790732179844,27006139777568,83787729373488,120389850455168]⟩,⟨[fg73r306,fg73r222,fg73r157,fg73r161,fg73r388,fg73r158,fg73r313,fg73r169,fg73r217,fg73r366,fg73r164,fg73r45,fg73r312,fg73r386,fg73r389,fg73r318],[3,110557726434400,581533641044944,290766820522472,117679576093548,234334078121612,56040889267431,468668156243224,988645734058228,112865484801720,143488901648064,51618651109032,11868784052949,28216371200430,28216371200430,20898630424056]⟩,⟨[fg73r306,fg73r157,fg73r352,fg73r345,fg73r102,fg73r160,fg73r169,fg73r217,fg73r247,fg73r310,fg73r386,fg73r161,fg73r390,fg73r222,fg73r318],[1,240779700910336,9405457066810,108024559110272,24730582689792,3956261350983,132755141800064,407659937393280,47829633882688,155790732179844,27006139777568,120389850455168,27006139777568,83787729373488,6966210141352]⟩,⟨[fg73r306,fg73r222,fg73r157,fg73r161,fg73r388,fg73r386,fg73r313,fg73r169,fg73r217,fg73r366,fg73r164,fg73r45,fg73r158,fg73r312,fg73r389,fg73r318],[3,110557726434400,581533641044944,290766820522472,117679576093548,28216371200430,56040889267431,468668156243224,988645734058228,112865484801720,143488901648064,51618651109032,234334078121612,11868784052949,28216371200430,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r45,fg73r386,fg73r313,fg73r169,fg73r217,fg73r164,fg73r388,fg73r158,fg73r312,fg73r389,fg73r366,fg73r318],[3,290766820522472,110557726434400,581533641044944,51618651109032,28216371200430,56040889267431,468668156243224,988645734058228,143488901648064,117679576093548,234334078121612,11868784052949,28216371200430,112865484801720,20898630424056]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r349,fg73r217,fg73r169,fg73r312,fg73r158,fg73r247,fg73r388,fg73r391,fg73r351,fg73r385,fg73r274],[3,253144992255232,35314069899920,688114509455660,28216371200430,1060747082397206,506289984510464,11868784052949,162232729782634,143488901648064,196065540823530,20898630424056,28216371200430,62695891272168,81877191019521]⟩,⟨[fg73r250,fg73r217,fg73r382,fg73r278,fg73r293,fg73r208,fg73r169,fg73r327,fg73r206,fg73r343,fg73r383,fg73r384,fg73r201,fg73r248,fg73r200,fg73r220],[1,86784,34048,486656,173568,343714,192256,294400,8688,34048,34048,34048,6321,5342,520704,102791]⟩,⟨[fg73r250,fg73r217,fg73r206,fg73r327,fg73r293,fg73r208,fg73r169,fg73r278,fg73r382,fg73r343,fg73r383,fg73r384,fg73r201,fg73r248,fg73r200,fg73r220],[1,86784,8688,294400,173568,343714,192256,486656,34048,34048,34048,34048,6321,5342,520704,102791]⟩]
private theorem fg73k16:WidePrice73.allOkay73 15 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r306,fg73r222,fg73r157,fg73r161,fg73r345,fg73r386,fg73r160,fg73r169,fg73r217,fg73r102,fg73r247,fg73r392,fg73r350,fg73r389,fg73r393,fg73r310],[1,83787729373488,240779700910336,120389850455168,108024559110272,9405457066810,3956261350983,132755141800064,407659937393280,24730582689792,47829633882688,17600682710758,6966210141352,9405457066810,17600682710758,118168903912604]⟩,⟨[fg73r306,fg73r161,fg73r222,fg73r157,fg73r349,fg73r102,fg73r394,fg73r160,fg73r169,fg73r217,fg73r164,fg73r395,fg73r350,fg73r392,fg73r351,fg73r396,fg73r310],[3,349883002885332,228790091160120,756198748171524,28216371200430,158564467354580,72553507972575,11868784052949,409551973880364,1222979812179840,143488901648064,194554764124924,20898630424056,72553507972575,28216371200430,95659267765376,399652905658500]⟩,⟨[fg73r306,fg73r222,fg73r157,fg73r161,fg73r345,fg73r386,fg73r102,fg73r169,fg73r217,fg73r312,fg73r247,fg73r244,fg73r397,fg73r389,fg73r393,fg73r274],[1,83787729373488,240779700910336,120389850455168,108024559110272,6107509353512,24730582689792,132755141800064,407659937393280,3956261350983,47829633882688,3297947713298,6966210141352,6107509353512,20898630424056,122125165263587]⟩,⟨[fg73r306,fg73r312,fg73r222,fg73r157,fg73r349,fg73r45,fg73r394,fg73r161,fg73r169,fg73r217,fg73r164,fg73r388,fg73r398,fg73r158,fg73r399,fg73r396,fg73r274],[3,11868784052949,110557726434400,706925423589280,62695891272168,51618651109032,28216371200430,290766820522472,468668156243224,1051341625330396,143488901648064,54983684821380,20898630424056,171638186849444,28216371200430,112865484801720,194742675821241]⟩,⟨[fg73r306,fg73r312,fg73r222,fg73r157,fg73r349,fg73r102,fg73r394,fg73r161,fg73r169,fg73r217,fg73r164,fg73r395,fg73r399,fg73r397,fg73r351,fg73r396,fg73r274],[3,11868784052949,240055938817728,739299976685112,14134061628420,164197391183384,76778200844178,355515926714136,403919050051560,1222979812179840,143488901648064,211453535611336,14082309572010,20898630424056,14134061628420,95659267765376,388989994396233]⟩]
private theorem fg73k17:WidePrice73.allOkay73 16 fg73c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x338psismall:MixRules62 .psi 128 ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 0 ζ h.so h.q.hc h.bi h.q.hv.1 ezr d1x0 z0x0 z0x1 z0x3 ez d0x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 0 ζ h.q.hv.2 re uk h.q.hc h.so h.q.hv.1 z0x0 d2x0 z0x1 z0x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 1 ζ z0x0 d3x0 d2x0 ezr h.q.hc h.bi d4x0 re z0x1 z0x3
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 2 ζ z0x0 d6x0 d3x0 h.q.hc h.bi d2x0 d5x0 d4x0 z0x1 z0x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 3 ζ d6x0 z0x0 erz ez h.q.hc h.bi h.q.hv.1 ue z0x1 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 4 ζ z0x0 ezr ez h.q.hc h.bi h.q.hv.1 h.so d5x0 z0x1 z0x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (WidePrice73.f1 fg73k0 0 d3x4 d0x0)
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 5 ζ h.q.hv.2 re h.q.hc h.so h.q.hv.1 z0x0 uk z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 6 ζ z0x0 d2x0 ezr h.q.hc h.bi d3x0 d1x0 re z0x1 z0x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 0 ζ d0x1 z0x0 d4x0 d2x0 h.q.hc h.bi ay ez d0x0 ut z0x1 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 1 ζ d1x0 d5x0 z0x0 h.q.hc h.bi d2x0 d3x0 d0x0 ut z0x1 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 7 ζ z0x0 erz d5x0 h.q.hc h.bi ez h.q.hv.1 ue z0x1 z0x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 2 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi uv z0x1 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 0 ζ h.so d0x1 ez z0x0 h.q.hc h.bi d0x0 d0x2 ut z0x1 z0x3 erz ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 1 ζ d0x2 ez z0x0 ut h.q.hc h.bi erz d0x0 h.so z0x1 z0x3 ezr d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 1 ζ d0x2 ez z0x0 ut h.q.hc h.bi erz d0x0 h.so z0x1 z0x3 ezr d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 2 ζ d0x2 ez z0x0 h.q.hc h.bi erz h.q.he.1 d0x0 ut z0x1 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 3 ζ d0x2 ez z0x0 h.q.hc h.bi h.so h.q.he.1 erz d0x0 ut z0x1 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 8 ζ ez h.q.hv.1 h.q.hc h.bi erz h.q.hv.2 h.q.hr ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 9 ζ ez h.q.hv.1 h.q.hc h.bi erz h.q.hv.2 h.q.hr ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 10 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ezr h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 11 ζ ez kwz h.q.hc h.bi kz uk h.q.hL z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 3 ζ uk d0x0 ie h.q.hi h.so h.q.hc h.bi h.q.hv.2 h.q.hL z0x1 h.q.hK hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 4 ζ z0x0 d0x0 ie h.so h.q.ha h.q.hc h.bi h.q.he.1 h.q.hv.1 av h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 4 ζ h.so z0x0 h.q.hc h.bi ie d0x0 uv h.q.hL z0x1 h.q.hv.1 hg
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k5 0 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d2x0 hg)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 5 ζ cm z0x0 d2x0 h.q.hv.2 d3x0 d4x0 h.bi h.so d5x0 h.q.hL z0x1 d1x0
        ·exact False.elim (WidePrice73.f9 fg73k6 0 hg z0x0 h.q.hv.2 d5x2 h.so h.b0 h.q.hv.1 d0x0 h.q.he.2 d1x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 gr d1x0 h.q.he.2 d4x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 gr h.q.he.2 d1x0 d4x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 2 gr h.q.he.2 d1x0 d4x0)
      ·exact False.elim (WidePrice73.f6 fg73k3 0 hg z0x0 h.q.he.2 d1x0 d3x3 d3x1 d0x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 6 ζ cm z0x0 h.so ie d1x0 d2x0 h.bi h.q.hi h.q.he.1 h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 5 ζ hg z0x0 ie d3x2 h.so h.q.hc h.bi h.q.he.1 d0x0 uv h.q.hL z0x1 h.q.hv.1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 6 ζ h.q.hv.1 z0x0 d2x1 h.q.ha d0x0 ie h.bi h.so h.q.he.1 av h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 7 ζ d2x1 h.q.he.1 h.so h.q.ha d0x0 z0x0 h.bi ie h.q.hv.1 av h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 8 ζ z0x0 h.q.he.1 h.so h.q.ha d2x1 d0x0 h.bi ie h.q.hv.1 av h.q.hL z0x1 d2x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 3 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 7 ζ h.so ie her gr h.bi h.q.he.1 h.q.hi h.q.hc d0x1 z0x2 um z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 8 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi uv h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 9 ζ hw ie h.q.he.2 her gr h.bi cm uv h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 10 ζ hw ie h.q.he.2 her gr h.bi uv cm h.q.hi h.q.hL z0x1 z0x0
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
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.bi ie h.q.hv.1 av wax0 wax1 lmu2 d1x0 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 9 ζ hk h.q.hv.1 d1x0 h.q.hc h.bi ie uv wax0 wax1 lmu h.so hg
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 1 ζ h.so hk d0x0 h.q.ha d2x0 h.q.hc h.bi h.q.hv.1 ie h.q.he.1 wax1 wax0 lmu2 av hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 1 ζ h.so hk d0x0 h.q.hc h.bi ie uv wax0 wax1 lmu2 d2x0 h.q.hv.1 hg
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 2 ζ d1x0 h.q.he.1 h.so h.q.ha d2x0 h.q.hc h.bi h.q.hv.1 av ie wax1 wax0 hk hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 10 ζ h.so d1x0 hk h.q.hc h.bi uv ie wax1 wax0 d2x0 h.q.hv.1 hg
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 3 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.bi ie h.q.hv.1 av wax3 wax0 hg d1x0 wax1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 11 ζ h.so hk um d1x0 h.q.hc h.bi ie uv wax3 wax0 hg wax1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 12 ζ h.so hk d0x0 g0x0 h.bi ie uv wax3 lmu2 cm h.q.hv.1 d1x0
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 4 ζ h.q.he.1 d1x0 h.q.ha d2x0 h.q.hc h.bi h.q.hv.1 av wax3 ie hg wax0 hk h.so
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 13 ζ h.so hk h.q.hc h.bi ie uv wax3 wax0 hg d1x0 d2x0 h.q.hv.1
   ·rcases nu2 with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 5 ζ hk h.q.he.1 h.so h.q.ha h.q.hr g0x0 h.bi ie h.q.hi av cm d0x0 lmu2 wax3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 14 ζ h.so hk d1x0 g0x0 h.bi ie uv cm d0x0 lmu2 h.q.hv.1 wax3
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 11 ζ h.q.hr re ur ie g0x0 h.bi h.so h.q.hi hk cm d1x0 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 12 ζ h.bi h.q.hr re ur ie g0x0 h.q.hi h.so hk cm wax0 wax2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 2 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hv.1 h.bi ie cm av hL y lmu2 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 3 ζ cm hk d1x0 h.q.ha d0x0 h.so h.bi h.q.hi ie h.q.he.1 y h.q.hr lmu2 av g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 4 ζ cm hk d0x0 h.q.ha d1x0 h.so h.bi h.q.hv.1 ie h.q.he.1 lmu y lmu2 av g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 6 ζ h.so hk ue d0x0 ie h.bi h.q.he.1 cm h.q.hr y lmu2 d1x0 h.q.hi g0x0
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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k5 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k5 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 15 ζ hw av un la h.so h.q.hc ie h.q.hv.1 hg high.eq wax1 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k5 3 d1x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 16 ζ high.eq la av h.q.hv.1 h.q.hc h.q.hv.2 d1x0 hg d0x0 un h.q.hL wax1 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 d2x0 d1x0 d3x0)
       ·rcases step53 k (70) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 13 ζ d1x0 d4x0 d0x0 g0x0 cm h.so h.q.hv.1 h.b0 h.q.hL wax1 ie wax0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 14 ζ d0x0 d5x0 h.bi g0x0 cm d4x0 d1x0 h.q.hL wax1 h.q.he.1 wax0
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x4 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 17 ζ d0x0 high.eq h.q.hi d2x0 g0x0 h.bi wax0 ie h.q.he.1 h.q.hL wax1 d1x0 cm
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d2x1 d3x0)
       ·rcases step53 r (116) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f9 fg73k6 1 h.so wax0 d2x1 h.q.hv.1 ie h.b0 high.eq hg d0x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 18 ζ d4x0 ie d1x0 h.so wax0 g0x0 h.bi high.eq cm h.q.hL wax1 h.q.hi d2x1
      ·exact False.elim (WidePrice73.f9 fg73k6 2 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d2x2 hg h.q.hv.1 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 19 ζ hg h.so high.eq d1x2 uv h.q.hc h.bi wax0 h.q.he.1 ie h.q.hv.1 h.q.hL wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 20 ζ h.bi high.eq h.so h.q.he.1 h.q.hv.1 h.q.hc ie hg av un wax1 wax3 wax0
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 21 ζ h.q.hv.1 h.so d0x0 h.q.ha high.eq h.q.hc h.q.he.2 hg ie av h.q.hL wax2 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k4 0 d4x0 h.b0 ie d0x0 h.q.hv.1 d3x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 15 ζ d4x0 d2x0 g0x0 h.bi cm d0x0 h.so d1x0 h.q.hL wax2 h.q.hv.2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 16 ζ h.q.he.1 d0x0 d1x0 g0x0 h.bi d2x0 cm d3x0 h.q.hL wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 22 ζ ie high.eq h.q.hi h.so d2x1 h.q.hc d2x0 h.bi hg d1x0 h.q.hL wax2 wax0
     ·rcases step53 r (91) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 23 ζ high.eq h.so d1x2 h.q.hv.1 h.q.hc d2x0 ie hg h.bi um h.q.hL wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 17 ζ d2x0 h.so uv g0x0 cm ie h.q.he.1 h.bi d1x0 h.q.hL wax2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
        ·rcases step53 r (86) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f8 fg73k5 4 hg h.q.hv.2 ie d0x0 av d5x0 lm h.q.hv.1 d3x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 18 ζ h.q.hv.2 cm d4x0 high.w5 d5x0 g0x0 h.bi um wax1 wax2 d2x0 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 24 ζ cm uv high.w5 g0x0 h.bi ie d0x0 d4x0 h.q.hi d3x0 wax1 wax2 wax0
       ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 25 ζ h.q.hc h.q.hv.2 h.q.ha hg high.w2 lm h.bi h.q.hv.1 d4x0 av wax1 wax2 wax0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (106) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 26 ζ d6x0 cm high.eq ie d4x0 g0x0 h.bi lm h.q.he.2 d5x0 wax1 wax2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 19 ζ d4x0 h.q.he.1 wax0 cm g0x0 h.bi d2x0 d6x0 d5x0 wax1 wax2
         ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
          ·rcases step53 r (86) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f6 fg73k3 1 hg d5x2 d4x0 h.q.hv.1 ie lm d7x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 27 ζ d2x0 cm h.q.hv.2 d7x0 d6x0 g0x0 h.bi high.eq lm um wax1 wax2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 20 ζ d6x0 cm high.w5 h.q.hi g0x0 h.bi ie d2x0 um wax1 wax2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x4 d0x0)
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 28 ζ av h.q.hv.2 d0x1 lm h.q.hc h.bi hg h.q.he.2 un wax1 wax2 d1x0 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 7 ζ high.eq d2x0 h.q.he.1 g0x0 h.bi d0x1 cm d0x0 ut wax1 wax2 d1x0 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 29 ζ high.eq high.w2 d2x0 h.q.hi g0x0 h.bi ie cm uv wax1 wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 8 ζ cm h.q.ha lm g0x0 h.bi h.q.he.2 d0x1 d1x0 d0x0 ut wax1 wax2 high.eq wax0
     ·exact False.elim (WidePrice73.f6 fg73k3 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k5 5 h.q.hv.1 high.eq lm d0x1 d2x0 ay ie)
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 5 ζ h.q.he.2 cm ya lm d3x0 g0x0 h.bi d2x0 high.eq d0x0 ut wax1 wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 9 ζ h.q.he.1 hg d0x1 d1x0 h.q.hc h.bi high.eq d3x0 d0x0 ut wax1 wax2 wax0
     ·exact False.elim (WidePrice73.f6 fg73k3 3 d1x0 high.w2 d0x1 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k5 6 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 6 ζ h.q.he.2 d3x0 lm high.eq g0x0 h.bi cm ya d2x0 d0x0 ut wax1 wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 10 ζ d3x0 high.eq ie d0x1 wax0 h.q.hc h.bi d1x0 d0x0 ut wax1 wax2 h.q.hi hg
     ·exact False.elim (WidePrice73.f6 fg73k3 4 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 30 ζ h.q.hi lm ie high.eq g0x0 h.bi cm high.w2 av h.q.hL y7 uv wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 31 ζ ge8 ie lm h.q.hi high.eq g0x0 h.bi cm high.w2 av h.q.hL wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 0 ζ h.q.hv.1 high.eq h.q.he.1 g0x1 h.q.ha d0x0 h.bi ie h.so av h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 1 ζ h.so h.q.hv.1 av g0x1 high.eq h.q.he.1 h.bi g0x0 ie un d0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 2 ζ d0x0 h.q.hi lm g0x1 high.eq ie h.bi g0x0 high.w2 av h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 3 ζ h.q.hv.1 g0x1 h.q.he.1 d0x0 h.q.ha high.eq h.bi ie h.so av h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 4 ζ g0x1 h.q.hv.1 av h.q.he.1 high.eq high.w2 h.bi ie h.q.ha h.so d0x1 y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 5 ζ d0x0 g0x0 h.q.hi lm ie high.eq h.bi cm high.w2 av h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 6 ζ h.q.hi high.eq h.q.he.1 h.q.ha g0x1 lm h.bi ie h.so av h.q.hL y g0x0
theorem JoinG73p128x338skipfirst:MixRules62 .skip 128 ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ 0:=by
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 30 ζ h.so h.q.hc h.bi h.q.hv.1 ezr d1x0 z0x0 z0x1 z0x3 ez d0x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 12 ζ h.q.hv.2 re uk h.q.hc h.so h.q.hv.1 z0x0 d2x0 z0x1 z0x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 13 ζ z0x0 d3x0 d2x0 ezr h.q.hc h.bi d4x0 re z0x1 z0x3
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 14 ζ z0x0 d6x0 d3x0 h.q.hc h.bi d2x0 d5x0 d4x0 z0x1 z0x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 15 ζ d6x0 z0x0 erz ez h.q.hc h.bi h.q.hv.1 ue z0x1 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 16 ζ z0x0 ezr ez h.q.hc h.bi h.q.hv.1 h.so d5x0 z0x1 z0x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (WidePrice73.f1 fg73k0 0 d3x4 d0x0)
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 17 ζ h.q.hv.2 re h.q.hc h.so h.q.hv.1 z0x0 uk z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 18 ζ z0x0 d2x0 ezr h.q.hc h.bi d3x0 d1x0 re z0x1 z0x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 27 ζ d0x1 z0x0 d4x0 d2x0 h.q.hc h.bi ay ez d0x0 ut z0x1 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k8 31 ζ d1x0 d5x0 z0x0 h.q.hc h.bi d2x0 d3x0 d0x0 ut z0x1 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 19 ζ z0x0 erz d5x0 h.q.hc h.bi ez h.q.hv.1 ue z0x1 z0x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 0 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi uv z0x1 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 23 ζ h.so d0x1 ez z0x0 h.q.hc h.bi d0x0 d0x2 ut z0x1 z0x3 erz ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 24 ζ d0x2 ez z0x0 ut h.q.hc h.bi erz d0x0 h.so z0x1 z0x3 ezr d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 24 ζ d0x2 ez z0x0 ut h.q.hc h.bi erz d0x0 h.so z0x1 z0x3 ezr d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 25 ζ d0x2 ez z0x0 h.q.hc h.bi erz h.q.he.1 d0x0 ut z0x1 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 26 ζ d0x2 ez z0x0 h.q.hc h.bi h.so h.q.he.1 erz d0x0 ut z0x1 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 20 ζ ez h.q.hv.1 h.q.hc h.bi erz h.q.hv.2 h.q.hr ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 21 ζ ez h.q.hv.1 h.q.hc h.bi erz h.q.hv.2 h.q.hr ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 22 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ezr h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k7 23 ζ ez kwz h.q.hc h.bi kz uk h.q.hL z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 1 ζ uk d0x0 ie h.q.hi h.so h.q.hc h.bi h.q.hv.2 h.q.hL z0x1 h.q.hK hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 27 ζ z0x0 d0x0 ie h.so h.q.ha h.q.hc h.bi h.q.he.1 h.q.hv.1 av h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 2 ζ h.so z0x0 h.q.hc h.bi ie d0x0 uv h.q.hL z0x1 h.q.hv.1 hg
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k5 0 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d2x0 hg)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 3 ζ cm z0x0 d2x0 h.q.hv.2 d3x0 d4x0 h.bi h.so d5x0 h.q.hL z0x1 d1x0
        ·exact False.elim (WidePrice73.f9 fg73k6 0 hg z0x0 h.q.hv.2 d5x2 h.so h.b0 h.q.hv.1 d0x0 h.q.he.2 d1x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 gr d1x0 h.q.he.2 d4x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 gr h.q.he.2 d1x0 d4x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 2 gr h.q.he.2 d1x0 d4x0)
      ·exact False.elim (WidePrice73.f6 fg73k3 0 hg z0x0 h.q.he.2 d1x0 d3x3 d3x1 d0x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 4 ζ cm z0x0 h.so ie d1x0 d2x0 h.bi h.q.hi h.q.he.1 h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 28 ζ hg z0x0 ie d3x2 h.so h.q.hc h.bi h.q.he.1 d0x0 uv h.q.hL z0x1 h.q.hv.1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 29 ζ h.q.hv.1 z0x0 d2x1 h.q.ha d0x0 ie h.bi h.so h.q.he.1 av h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 30 ζ d2x1 h.q.he.1 h.so h.q.ha d0x0 z0x0 h.bi ie h.q.hv.1 av h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 31 ζ z0x0 h.q.he.1 h.so h.q.ha d2x1 d0x0 h.bi ie h.q.hv.1 av h.q.hL z0x1 d2x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 3 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 5 ζ h.so ie her gr h.bi h.q.he.1 h.q.hi h.q.hc d0x1 z0x2 um z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 6 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi uv h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 7 ζ hw ie h.q.he.2 her gr h.bi cm uv h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 8 ζ hw ie h.q.he.2 her gr h.bi uv cm h.q.hi h.q.hL z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 28 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.bi ie h.q.hv.1 av wax0 wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 0 ζ h.so hk d0x0 h.q.hc h.bi ie uv wax0 wax1 lmu h.q.hv.1 hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 29 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.bi ie h.q.hv.1 av wax3 wax0 hg wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 1 ζ h.so hk d0x0 h.q.hc h.bi ie uv wax3 wax0 hg h.q.hv.1 wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 30 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.bi ie h.q.hv.1 av hg d0x0 lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 2 ζ h.so hk wax0 h.q.hc h.bi ie uv hg d0x0 lmu h.q.hv.1 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 9 ζ h.bi h.q.hr re ur ie g0x0 h.q.hi h.so hk cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 31 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hv.1 h.bi ie cm av y hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 3 ζ h.so hk ue d0x0 ie h.bi h.q.he.1 cm y h.q.hr lmu h.q.hi g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k5 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k5 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 4 ζ hw av un la h.so h.q.hc ie h.q.hv.1 hg high.eq wax1 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k5 3 d1x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 5 ζ high.eq la av h.q.hv.1 h.q.hc h.q.hv.2 d1x0 hg d0x0 un h.q.hL wax1 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 d2x0 d1x0 d3x0)
       ·rcases step53 k (70) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 10 ζ d1x0 d4x0 d0x0 g0x0 cm h.so h.q.hv.1 h.b0 h.q.hL wax1 ie wax0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 11 ζ d0x0 d5x0 h.bi g0x0 cm d4x0 d1x0 h.q.hL wax1 h.q.he.1 wax0
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x4 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 6 ζ d0x0 high.eq h.q.hi d2x0 g0x0 h.bi wax0 ie h.q.he.1 h.q.hL wax1 d1x0 cm
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d2x1 d3x0)
       ·rcases step53 r (116) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f9 fg73k6 1 h.so wax0 d2x1 h.q.hv.1 ie h.b0 high.eq hg d0x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 7 ζ d4x0 ie d1x0 h.so wax0 g0x0 h.bi high.eq cm h.q.hL wax1 h.q.hi d2x1
      ·exact False.elim (WidePrice73.f9 fg73k6 2 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d2x2 hg h.q.hv.1 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 8 ζ hg h.so high.eq d1x2 uv h.q.hc h.bi wax0 h.q.he.1 ie h.q.hv.1 h.q.hL wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 9 ζ h.bi high.eq h.so h.q.he.1 h.q.hv.1 h.q.hc ie hg av un wax1 wax3 wax0
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 10 ζ h.q.hv.1 h.so d0x0 h.q.ha high.eq h.q.hc h.q.he.2 hg ie av h.q.hL wax2 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k4 0 d4x0 h.b0 ie d0x0 h.q.hv.1 d3x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 12 ζ d4x0 d2x0 g0x0 h.bi cm d0x0 h.so d1x0 h.q.hL wax2 h.q.hv.2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 13 ζ h.q.he.1 d0x0 d1x0 g0x0 h.bi d2x0 cm d3x0 h.q.hL wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 11 ζ ie high.eq h.q.hi h.so d2x1 h.q.hc d2x0 h.bi hg d1x0 h.q.hL wax2 wax0
     ·rcases step53 r (91) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 12 ζ high.eq h.so d1x2 h.q.hv.1 h.q.hc d2x0 ie hg h.bi um h.q.hL wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 14 ζ d2x0 h.so uv g0x0 cm ie h.q.he.1 h.bi d1x0 h.q.hL wax2 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
         ·rcases step53 r (86) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f8 fg73k5 4 hg h.q.hv.2 ie d0x0 av d5x0 lm h.q.hv.1 d3x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 15 ζ h.q.hv.2 cm d4x0 high.w5 d5x0 g0x0 h.bi um h.q.hL y7 d2x0 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 13 ζ cm uv high.w5 g0x0 h.bi ie d0x0 d4x0 h.q.hi d3x0 h.q.hL y7 wax0
        ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 14 ζ h.q.hc h.q.hv.2 h.q.ha hg high.w2 d4x0 h.bi lm h.q.hv.1 av h.q.hL y7 wax0
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (138) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 15 ζ d6x0 cm high.eq ie d4x0 g0x0 h.bi lm h.q.he.2 d5x0 h.q.hL y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 16 ζ d6x0 h.q.he.1 eq7 cm g0x0 h.bi d2x0 d4x0 d5x0 h.q.hL y7
          ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
           ·rcases step53 r (86) with d7x0|d7x0
            ·exact False.elim (WidePrice73.f6 fg73k3 1 hg d5x2 d4x0 h.q.hv.1 ie lm d7x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 16 ζ d2x0 cm h.q.hv.2 d7x0 d6x0 g0x0 h.bi high.eq lm um h.q.hL y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 17 ζ d6x0 cm high.w5 h.q.hi g0x0 h.bi ie d2x0 um h.q.hL y7 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x4 d0x0)
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 17 ζ lm h.q.hv.2 d0x1 av h.q.hc h.bi hg h.q.he.2 un h.q.hL y7 d1x0 wax0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 0 ζ d0x1 d2x0 cm h.q.he.1 g0x0 h.bi high.eq d0x0 ut h.q.hL y7 d1x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 18 ζ ie high.w2 cm d2x0 g0x0 h.bi h.q.hi high.eq uv h.q.hL y7 d2x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 1 ζ cm h.q.ha lm g0x0 h.bi h.q.he.2 d0x1 d1x0 d0x0 ut h.q.hL y7 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k3 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k5 12 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
       ·rcases step53 k (138) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 16 ζ h.q.he.2 ya high.eq lm g0x0 h.bi d3x0 cm d2x0 d0x0 ut h.q.hL y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 2 ζ h.q.he.1 hg d0x1 h.q.hc h.bi high.eq d3x0 d0x0 ut h.q.hL y7 d1x0 eq7
      ·exact False.elim (WidePrice73.f6 fg73k3 6 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k5 6 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
       ·rcases step53 k (138) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k16 17 ζ h.q.he.2 cm d3x0 lm g0x0 h.bi high.eq ya d2x0 d0x0 ut h.q.hL y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 3 ζ high.eq ie d0x1 d3x0 h.q.hc h.bi eq7 d1x0 d0x0 ut h.q.hL y7 h.q.hi hg
      ·exact False.elim (WidePrice73.f6 fg73k3 6 d1x0 d0x1 high.w2 ie d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 19 ζ ge8 ie lm h.q.hi high.eq g0x0 h.bi cm high.w2 av h.q.hL wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 20 ζ h.q.hv.1 high.eq h.q.he.1 g0x1 h.q.ha d0x0 h.bi ie h.so av h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 21 ζ h.so h.q.hv.1 av g0x1 high.eq h.q.he.1 h.bi g0x0 ie un d0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 22 ζ d0x0 h.q.hi lm g0x1 high.eq ie h.bi g0x0 high.w2 av h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 23 ζ h.q.hv.1 g0x1 h.q.he.1 d0x0 h.q.ha high.eq h.bi ie h.so av h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 24 ζ g0x1 h.q.hv.1 av h.q.he.1 high.eq high.w2 h.bi ie h.q.ha h.so d0x1 y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 25 ζ d0x0 g0x0 h.q.hi lm ie high.eq h.bi cm high.w2 av h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k12 26 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.bi ie h.so un h.q.hL y cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
