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
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 85))
private noncomputable def fg73r9:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.k 564)
private noncomputable def fg73r11:FQ.R:=.eq (.v 0) (.mul (2) (.k 512))
private noncomputable def fg73r12:FQ.R:=.eq (.v 0) (.mul (3) (.k 512))
private noncomputable def fg73r13:FQ.R:=.le (.v 0) (.k 564)
private noncomputable def fg73r14:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r15:FQ.R:=.le (.mul (4) (.k 512)) (.v 1)
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.k 512)) (.v 0)
private noncomputable def fg73r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r18:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fg73r20:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r21:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r22:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r23:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def fg73r25:FQ.R:=.le (.v 0) (.k 232)
private noncomputable def fg73r26:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r27:FQ.R:=.le (.add (.k 564) (.k 1)) (.v 1)
private noncomputable def fg73r28:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def fg73r29:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r30:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r31:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def fg73r32:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def fg73r33:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 2)
private noncomputable def fg73r34:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fg73r35:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 0))
private noncomputable def fg73r36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 0)) (.v 4))) (.mul (3) (.k 256))
private noncomputable def fg73r37:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def fg73r38:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 1)
private noncomputable def fg73r39:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fg73r40:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 4))
private noncomputable def fg73r41:FQ.R:=.le (.v 4) (.k 172)
private noncomputable def fg73r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 4)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def fg73r43:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r44:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (3) (.k 256))
private noncomputable def fg73r46:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 4)
private noncomputable def fg73r47:FQ.R:=.le (.v 3) (.k 230)
private noncomputable def fg73r48:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def fg73r49:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r50:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 3))
private noncomputable def fg73r51:FQ.R:=.le (.v 3) (.k 180)
private noncomputable def fg73r52:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def fg73r53:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 1))
private noncomputable def fg73r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 256))
private noncomputable def fg73r55:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r56:FQ.R:=.le (.v 1) (.k 170)
private noncomputable def fg73r57:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 1))
private noncomputable def fg73r58:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def fg73r59:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 1) (.v 4))
private noncomputable def fg73r60:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r61:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r62:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fg73r63:FQ.R:=.le (.v 0) (.k 170)
private noncomputable def fg73r64:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 4)) (.v 3)) (.v 0))
private noncomputable def fg73r65:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 0) (.v 2))
private noncomputable def fg73r66:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r67:FQ.R:=.le (.add (.mul (2) (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fg73r68:FQ.R:=.le (.k 512) (.v 4)
private noncomputable def fg73r69:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def fg73r70:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def fg73r71:FQ.R:=.le (.v 3) (.k 358)
private noncomputable def fg73r72:FQ.R:=.le (.add (.k 332) (.k 1)) (.v 4)
private noncomputable def fg73r73:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def fg73r74:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r75:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r76:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r77:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r78:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.mul (4) (.v 0)))
private noncomputable def fg73r79:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 2)) (.v 1)) (.k 1)) (.v 4)) (.v 5)) (.k 0)
private noncomputable def fg73r80:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r81:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r82:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r83:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 2)
private noncomputable def fg73r84:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.k 0)
private noncomputable def fg73r85:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 0)))
private noncomputable def fg73r86:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 3)
private noncomputable def fg73r87:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 115))
private noncomputable def fg73r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 0)) (.v 3))) (.mul (3) (.k 256))
private noncomputable def fg73r89:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 2)) (.v 3))
private noncomputable def fg73r90:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fg73r91:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 5)) (.v 4)) (.v 0))
private noncomputable def fg73r92:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r93:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r94:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r95:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r96:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fg73r97:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def fg73r98:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 0)
private noncomputable def fg73r99:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 115))
private noncomputable def fg73r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul (3) (.k 256))
private noncomputable def fg73r101:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fg73r102:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 5)) (.v 4)) (.v 1))
private noncomputable def fg73r103:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fg73r104:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 0))
private noncomputable def fg73r105:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r106:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def fg73r107:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r108:FQ.R:=.le (.v 2) (.k 165)
private noncomputable def fg73r109:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fg73r110:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 2)) (.v 5))
private noncomputable def fg73r111:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 4)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def fg73r112:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 85))
private noncomputable def fg73r113:FQ.R:=.le (.add (.v 4) (.v 5)) (.k 1)
private noncomputable def fg73r114:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 3))
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r116:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r117:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r118:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 84))
private noncomputable def fg73r119:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.sub (.add (.mul (3) (.v 2)) (.v 4)) (.mul (2) (.v 5)))
private noncomputable def fg73r120:FQ.R:=.le (.add (.v 2) (.v 3)) (.k 1)
private noncomputable def fg73r121:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 5))
private noncomputable def fg73r122:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 84))
private noncomputable def fg73r123:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 0))) (.v 2))
private noncomputable def fg73r124:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def fg73r125:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def fg73r126:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 1)) (.k 1)) (.v 4)) (.v 2)) (.k 0)
private noncomputable def fg73r127:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 85))
private noncomputable def fg73r128:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 5)
private noncomputable def fg73r129:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r130:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def fg73r131:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 0)
private noncomputable def fg73r132:FQ.R:=.le (.sub (.v 1) (.v 3)) (.mul (2) (.k 85))
private noncomputable def fg73r133:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 1))
private noncomputable def fg73r134:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fg73r135:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r136:FQ.R:=.le (.add (.v 3) (.v 5)) (.k 1)
private noncomputable def fg73r137:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r138:FQ.R:=.le (.sub (.v 0) (.v 4)) (.mul (2) (.k 84))
private noncomputable def fg73r139:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r140:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def fg73r141:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 255))
private noncomputable def fg73r142:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 4) (.v 1))) (.v 0))
private noncomputable def fg73r143:FQ.R:=.eq (.v 5) (.mul (3) (.k 256))
private noncomputable def fg73r144:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.k 512)
private noncomputable def fg73r145:FQ.R:=.le (.v 2) (.k 229)
private noncomputable def fg73r146:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 5)) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def fg73r147:FQ.R:=.le (.add (.k 562) (.k 1)) (.v 3)
private noncomputable def fg73r148:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r149:FQ.R:=.le (.v 3) (.k 281)
private noncomputable def fg73r150:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 5)
private noncomputable def fg73r151:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (3) (.k 512))
private noncomputable def fg73r152:FQ.R:=.le (.v 0) (.k 280)
private noncomputable def fg73r153:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 1)
private noncomputable def fg73r154:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 3))) (.v 4)) (.sub (.mul (2) (.v 0)) (.v 5))
private noncomputable def fg73r155:FQ.R:=.le (.add (.v 3) (.v 2)) (.k 1)
private noncomputable def fg73r156:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 5))) (.mul (3) (.k 512))
private noncomputable def fg73r157:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 230))
private noncomputable def fg73r158:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r159:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 0))
private noncomputable def fg73r160:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def fg73r161:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (3) (.k 512))
private noncomputable def fg73r162:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 179))
private noncomputable def fg73r163:FQ.R:=.le (.add (.k 332) (.k 1)) (.v 5)
private noncomputable def fg73r164:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (5) (.k 512))
private noncomputable def fg73r165:FQ.R:=.le (.k 512) (.v 2)
private noncomputable def fg73r166:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 179))
private noncomputable def fg73r167:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r168:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 3)
private noncomputable def fg73r169:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 3))
private noncomputable def fg73r170:FQ.R:=.le (.v 2) (.k 342)
private noncomputable def fg73r171:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r172:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r173:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r174:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 170))
private noncomputable def fg73r175:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r176:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def fg73r177:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 1))
private noncomputable def fg73r178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def fg73r179:FQ.R:=.eq (.v 4) (.mul (2) (.k 512))
private noncomputable def fg73r180:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 340))
private noncomputable def fg73r181:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 0)
private noncomputable def fg73r182:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r183:FQ.R:=.le (.v 5) (.k 83)
private noncomputable def fg73r184:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r185:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 6))) (.mul (5) (.k 128))
private noncomputable def fg73r186:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.k 256)
private noncomputable def fg73r187:FQ.R:=.le (.v 3) (.k 115)
private noncomputable def fg73r188:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r189:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r190:FQ.R:=.le (.add (.k 281) (.k 1)) (.v 4)
private noncomputable def fg73r191:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r192:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fg73r193:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 4))
private noncomputable def fg73r194:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fg73r195:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 2))
private noncomputable def fg73r196:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def fg73r197:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 3))) (.v 0)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r198:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 1) (.v 6))
private noncomputable def fg73r199:FQ.R:=.le (.add (.v 3) (.v 2)) (.v 6)
private noncomputable def fg73r200:FQ.R:=.le (.v 4) (.k 166)
private noncomputable def fg73r201:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 1)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def fg73r202:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r203:FQ.R:=.le (.v 5) (.k 213)
private noncomputable def fg73r204:FQ.R:=.le (.sub (.v 3) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r205:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def fg73r206:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 3)
private noncomputable def fg73r207:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 4))) (.v 6))
private noncomputable def fg73r208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (6) (.k 256))
private noncomputable def fg73r209:FQ.R:=.le (.add (.v 1) (.v 2)) (.v 3)
private noncomputable def fg73r210:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def fg73r211:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fg73r212:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 3))
private noncomputable def fg73r213:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fg73r214:FQ.R:=.le (.v 3) (.k 172)
private noncomputable def fg73r215:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def fg73r216:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r217:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def fg73r218:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def fg73r219:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 5)
private noncomputable def fg73r220:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def fg73r221:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 5))
private noncomputable def fg73r222:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.mul (4) (.v 0)))
private noncomputable def fg73r223:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r224:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r225:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 85))
private noncomputable def fg73r226:FQ.R:=.le (.sub (.v 3) (.v 4)) (.v 3)
private noncomputable def fg73r227:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 6))) (.v 2))
private noncomputable def fg73r228:FQ.R:=.le (.add (.v 6) (.v 0)) (.k 1)
private noncomputable def fg73r229:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r230:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r231:FQ.R:=.le (.sub (.v 2) (.v 3)) (.v 2)
private noncomputable def fg73r232:FQ.R:=.le (.v 0) (.k 172)
private noncomputable def fg73r233:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 2) (.v 5))) (.v 1))
private noncomputable def fg73r234:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r235:FQ.R:=.le (.add (.v 5) (.v 6)) (.v 1)
private noncomputable def fg73r236:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r237:FQ.R:=.le (.add (.v 3) (.v 4)) (.k 1)
private noncomputable def fg73r238:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 0) (.v 3))) (.v 6))
private noncomputable def fg73r239:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fg73r240:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 0))) (.v 2))
private noncomputable def fg73r241:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 2))
private noncomputable def fg73r242:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 0)) (.v 6)) (.v 4)) (.v 2))
private noncomputable def fg73r243:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r244:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.mul (4) (.v 5)))
private noncomputable def fg73r245:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 5))
private noncomputable def fg73r246:FQ.R:=.le (.sub (.v 3) (.v 6)) (.v 3)
private noncomputable def fg73r247:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def fg73r248:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 3) (.v 6))
private noncomputable def fg73r249:FQ.R:=.le (.sub (.v 1) (.v 5)) (.mul (2) (.k 85))
private noncomputable def fg73r250:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r251:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 4) (.v 2))) (.v 5))
private noncomputable def fg73r252:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r253:FQ.R:=.le (.sub (.v 4) (.v 6)) (.v 4)
private noncomputable def fg73r254:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 85))
private noncomputable def fg73r255:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def fg73r256:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r257:FQ.R:=.eq (.v 5) (.sub (.v 3) (.v 6))
private noncomputable def fg73r258:FQ.R:=.le (.v 5) (.neg (.k 1))
private noncomputable def fg73r259:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r260:FQ.R:=.le (.v 2) (.k 172)
private noncomputable def fg73r261:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 4) (.v 5))) (.v 3))
private noncomputable def fg73r262:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r263:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 256))
private noncomputable def fg73r264:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 0))
private noncomputable def fg73r265:FQ.R:=.eq (.v 6) (.mul (3) (.k 256))
private noncomputable def fg73r266:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def fg73r267:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.k 512)
private noncomputable def fg73r268:FQ.R:=.le (.v 4) (.k 564)
private noncomputable def fg73r269:FQ.R:=.le (.mul (2) (.add (.k 281) (.k 1))) (.sub (.v 4) (.v 2))
private noncomputable def fg73r270:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 128)
private noncomputable def fg73r271:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r272:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r273:FQ.R:=.le (.v 2) (.k 140)
private noncomputable def fg73r274:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r275:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r276:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r277:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r278:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r279:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r280:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r281:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r282:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r283:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r284:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r285:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r286:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r287:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r288:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r289:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 6))
private noncomputable def fg73r290:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.k 0)
private noncomputable def fg73r291:FQ.R:=.le (.sub (.v 3) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r292:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 7)))
private noncomputable def fg73r293:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 6)
private noncomputable def fg73r294:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fg73r295:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 1))
private noncomputable def fg73r296:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 7))) (.v 3))
private noncomputable def fg73r297:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 3)
private noncomputable def fg73r298:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 0))
private noncomputable def fg73r299:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 256))
private noncomputable def fg73r300:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def fg73r301:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fg73r302:FQ.R:=.le (.add (.v 5) (.v 4)) (.k 1)
private noncomputable def fg73r303:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 0))
private noncomputable def fg73r304:FQ.R:=.le (.v 7) (.k 165)
private noncomputable def fg73r305:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (5) (.k 256))
private noncomputable def fg73r306:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r307:FQ.R:=.eq (.v 3) (.k 256)
private noncomputable def fg73r308:FQ.R:=.le (.add (.v 6) (.v 0)) (.v 1)
private noncomputable def fg73r309:FQ.R:=.le (.v 7) (.k 213)
private noncomputable def fg73r310:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 6))) (.v 1))
private noncomputable def fg73r311:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def fg73r312:FQ.R:=.le (.add (.v 0) (.mul (3) (.v 1))) (.v 2)
private noncomputable def fg73r313:FQ.R:=.le (.v 5) (.k 172)
private noncomputable def fg73r314:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fg73r315:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 6)
private noncomputable def fg73r316:FQ.R:=.le (.sub (.v 7) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r317:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fg73r318:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 0))
private noncomputable def fg73r319:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 7))) (.v 2))
private noncomputable def fg73r320:FQ.R:=.le (.add (.v 7) (.v 6)) (.v 2)
private noncomputable def fg73r321:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 0))
private noncomputable def fg73r322:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r323:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 6))
private noncomputable def fg73r324:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 0)) (.sub (.mul (2) (.v 7)) (.v 4))
private noncomputable def fg73r325:FQ.R:=.le (.v 6) (.k 178)
private noncomputable def fg73r326:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 4))) (.mul (5) (.k 256))
private noncomputable def fg73r327:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fg73r328:FQ.R:=.le (.add (.v 4) (.mul (3) (.v 6))) (.v 7)
private noncomputable def fg73r329:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 7) (.v 3))) (.v 2))
private noncomputable def fg73r330:FQ.R:=.le (.sub (.v 5) (.mul (2) (.v 6))) (.mul (4) (.k 0))
private noncomputable def fg73r331:FQ.R:=.le (.v 0) (.k 212)
private noncomputable def fg73r332:FQ.R:=.le (.add (.v 5) (.v 6)) (.v 7)
private noncomputable def fg73r333:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def fg73r334:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 7))
private noncomputable def fg73r335:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r336:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r337:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r338:FQ.R:=.le (.v 7) (.k 277)
private noncomputable def fg73r339:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2)))
private noncomputable def fg73r340:FQ.R:=.le (.v 6) (.k 277)
private noncomputable def fg73r341:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 7)))
private noncomputable def fg73r342:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 2))
private noncomputable def fg73r343:FQ.R:=.le (.v 5) (.k 180)
private noncomputable def fg73r344:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (5) (.k 256))
private noncomputable def fg73r345:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fg73r346:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 85))
private noncomputable def fg73r347:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 6) (.v 1))) (.v 5))
private noncomputable def fg73r348:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 7))) (.v 6)
private noncomputable def fg73r349:FQ.R:=.le (.sub (.v 3) (.mul (2) (.v 7))) (.mul (4) (.k 0))
private noncomputable def fg73r350:FQ.R:=.le (.v 5) (.k 212)
private noncomputable def fg73r351:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 6))) (.v 7))
private noncomputable def fg73r352:FQ.R:=.le (.add (.v 6) (.v 0)) (.v 7)
private noncomputable def fg73r353:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r354:FQ.R:=.le (.v 6) (.k 212)
private noncomputable def fg73r355:FQ.R:=.le (.add (.v 3) (.v 5)) (.v 4)
private noncomputable def fg73r356:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 4))) (.v 5))
private noncomputable def fg73r357:FQ.R:=.le (.add (.v 4) (.v 6)) (.v 5)
private noncomputable def fg73r358:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def fg73r359:FQ.R:=.le (.add (.v 4) (.v 6)) (.k 1)
private noncomputable def fg73r360:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (6) (.k 256))
private noncomputable def fg73r361:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r362:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 0)) (.mul (2) (.v 4)))
private noncomputable def fg73r363:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def fg73r364:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r365:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r366:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 512)
private noncomputable def fg73r367:FQ.R:=.le (.v 5) (.k 562)
private noncomputable def fg73r368:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 4) (.v 5))
private noncomputable def fg73r369:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fg73r370:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 512))
private noncomputable def fg73r371:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def fg73r372:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r373:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 6)
private noncomputable def fg73r374:FQ.R:=.le (.v 7) (.k 342)
private noncomputable def fg73r375:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 7)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 6) (.v 1))) (.v 3))
private noncomputable def fg73r376:FQ.R:=.le (.sub (.v 4) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r377:FQ.R:=.le (.v 5) (.k 724)
private noncomputable def fg73r378:FQ.R:=.eq (.v 2) (.mul (2) (.k 512))
private noncomputable def fg73r379:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1)))
private noncomputable def fg73r380:FQ.R:=.le (.v 3) (.k 724)
private noncomputable def fg73r381:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.v 6))
private noncomputable def fg73r382:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 7))
private noncomputable def fg73r383:FQ.R:=.le (.add (.v 1) (.v 2)) (.v 7)
private noncomputable def fg73r384:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4)))
private noncomputable def fg73r385:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r386:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fg73r387:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 7)
private noncomputable def fg73r388:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 8)) (.v 6)) (.v 5))
private noncomputable def fg73r389:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fg73r390:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 5) (.v 7))
private noncomputable def fg73r391:FQ.R:=.le (.v 5) (.k 116)
private noncomputable def fg73r392:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r393:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 2)
private noncomputable def fg73r394:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 8)) (.v 4)) (.sub (.add (.mul (3) (.v 8)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r395:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r396:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r397:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 114))
private noncomputable def fg73r398:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 2))
private noncomputable def fg73r399:FQ.R:=.le (.add (.v 6) (.v 5)) (.k 1)
private noncomputable def fg73r400:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def fg73r401:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r402:FQ.R:=.le (.v 0) (.k 230)
private noncomputable def fg73r403:FQ.R:=.le (.add (.v 6) (.v 5)) (.v 1)
private noncomputable def fg73r404:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def fg73r405:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def fg73r406:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fg73r407:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r408:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (3) (.k 256))
private noncomputable def fg73r409:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 8)
private noncomputable def fg73r410:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def fg73r411:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 3) (.v 8))
private noncomputable def fg73r412:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fg73r413:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fg73r414:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul (2) (.k 115))
private noncomputable def fg73r415:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (3) (.k 256))
private noncomputable def fg73r416:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 89))
private noncomputable def fg73r417:FQ.R:=.le (.add (.v 0) (.v 5)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 6)) (.v 1)) (.mul (3) (.v 7))) (.mul (4) (.v 8))) (.v 5)) (.v 3)) (.v 7))
private noncomputable def fg73r418:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r419:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r420:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 1))) (.mul (5) (.k 256))
private noncomputable def fg73r421:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 89))
private noncomputable def fg73r422:FQ.R:=.le (.add (.v 7) (.v 5)) (.k 1)
private noncomputable def fg73r423:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 7))) (.v 6)) (.sub (.mul (2) (.v 8)) (.v 2))
private noncomputable def fg73r424:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (5) (.k 256))
private noncomputable def fg73r425:FQ.R:=.le (.v 2) (.k 180)
private noncomputable def fg73r426:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r427:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 2)) (.v 6)) (.k 1)) (.v 1)) (.v 7)) (.sub (.add (.mul (3) (.v 1)) (.v 0)) (.mul (2) (.v 3)))
private noncomputable def fg73r428:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def fg73r429:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 8)) (.v 7)) (.v 2))
private noncomputable def fg73r430:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 2)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def fg73r431:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r432:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 3))
private noncomputable def fg73r433:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def fg73r434:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r435:FQ.R:=.le (.v 6) (.k 180)
private noncomputable def fg73r436:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 6)) (.v 3))) (.mul (5) (.k 256))
private noncomputable def fg73r437:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def fg73r438:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def fg73r439:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 7))
private noncomputable def fg73r440:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def fg73r441:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 0) (.v 5))) (.v 7))
private noncomputable def fg73r442:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def fg73r443:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def fg73r444:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 7)))
private noncomputable def fg73r445:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 0))) (.v 2))
private noncomputable def fg73r446:FQ.R:=.le (.sub (.v 5) (.v 7)) (.mul (2) (.k 1))
private noncomputable def fg73r447:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def fg73r448:FQ.R:=.le (.v 1) (.k 213)
private noncomputable def fg73r449:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 3)))
private noncomputable def fg73r450:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r451:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fg73r452:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 7))) (.v 5))
private noncomputable def fg73r453:FQ.R:=.eq (.v 8) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 4))
private noncomputable def fg73r454:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 1))
private noncomputable def fg73r455:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 5)
private noncomputable def fg73r456:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 4)) (.v 8))) (.mul (6) (.k 256))
private noncomputable def fg73r457:FQ.R:=.le (.v 4) (.k 213)
private noncomputable def fg73r458:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 6)))
private noncomputable def fg73r459:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 7))) (.v 8))
private noncomputable def fg73r460:FQ.R:=.le (.sub (.v 2) (.v 6)) (.mul (2) (.k 1))
private noncomputable def fg73r461:FQ.R:=.le (.add (.v 7) (.v 5)) (.v 8)
private noncomputable def fg73r462:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 8))
private noncomputable def fg73r463:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (6) (.k 256))
private noncomputable def fg73r464:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 4)) (.v 3))
private noncomputable def fg73r465:FQ.R:=.eq (.v 7) (.k 256)
private noncomputable def fg73r466:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 7)))) (.add (.mul (3) (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fg73r467:FQ.R:=.le (.v 8) (.k 277)
private noncomputable def fg73r468:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 1))
private noncomputable def fg73r469:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 8) (.v 3)) (.v 6)))
private noncomputable def fg73r470:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r471:FQ.R:=.le (.v 7) (.k 140)
private noncomputable def fg73r472:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 8))
private noncomputable def fg73r473:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 8)
private noncomputable def fg73r474:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (3) (.k 256))
private noncomputable def fg73r475:FQ.R:=.le (.sub (.v 3) (.v 8)) (.mul (2) (.k 115))
private noncomputable def fg73r476:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 0)) (.k 1)) (.v 8)) (.v 2)) (.sub (.add (.mul (3) (.v 8)) (.v 4)) (.mul (2) (.v 5)))
private noncomputable def fg73r477:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (3) (.k 256))
private noncomputable def fg73r478:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 3))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r479:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 8)) (.v 0))
private noncomputable def fg73r480:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fg73r481:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def fg73r482:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r483:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 1))
private noncomputable def fg73r484:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 2)
private noncomputable def fg73r485:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 1))
private noncomputable def fg73r486:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 3) (.v 7))) (.v 2))
private noncomputable def fg73r487:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def fg73r488:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 512)
private noncomputable def fg73r489:FQ.R:=.le (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 5))) (.v 8)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r490:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r491:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul (2) (.k 281))
private noncomputable def fg73r492:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fg73r493:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def fg73r494:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 8))) (.v 6)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r495:FQ.R:=.le (.add (.v 8) (.v 5)) (.k 1)
private noncomputable def fg73r496:FQ.R:=.le (.sub (.v 2) (.v 7)) (.mul (2) (.k 281))
private noncomputable def fg73r497:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r498:FQ.R:=.le (.add (.v 6) (.v 5)) (.v 8)
private noncomputable def fg73r499:FQ.R:=.le (.v 2) (.k 564)
private noncomputable def fg73r500:FQ.R:=.le (.mul (2) (.add (.k 281) (.k 1))) (.sub (.v 2) (.v 8))
private noncomputable def fg73r501:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 229))
private noncomputable def fg73r502:FQ.R:=.le (.k 512) (.v 3)
private noncomputable def fg73r503:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (3) (.k 512))
private noncomputable def fg73r504:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 0)) (.v 3)) (.v 4))
private noncomputable def fg73r505:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 512))
private noncomputable def fg73r506:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r507:FQ.R:=.le (.mul (2) (.add (.k 229) (.k 1))) (.sub (.v 4) (.v 8))
private noncomputable def fg73r508:FQ.R:=.le (.v 4) (.k 460)
private noncomputable def fg73r509:FQ.R:=.le (.add (.v 6) (.v 1)) (.v 8)
private noncomputable def fg73r510:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r511:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r512:FQ.R:=.le (.sub (.v 8) (.v 1)) (.mul (2) (.k 230))
private noncomputable def fg73r513:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 512))
private noncomputable def fg73r514:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 1))
private noncomputable def fg73r515:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 0)) (.v 3)) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6)))
private noncomputable def fg73r516:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 230))
private noncomputable def fg73r517:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 1))) (.mul (3) (.k 512))
private noncomputable def fg73r518:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul (2) (.k 230))
private noncomputable def fg73r519:FQ.R:=.le (.k 512) (.v 8)
private noncomputable def fg73r520:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 8)) (.v 7)) (.v 5))
private noncomputable def fg73r521:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r522:FQ.R:=.le (.sub (.v 8) (.v 5)) (.mul (2) (.k 178))
private noncomputable def fg73r523:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 512))
private noncomputable def fg73r524:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 0))
private noncomputable def fg73r525:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 3)) (.v 0))) (.mul (5) (.k 512))
private noncomputable def fg73r526:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r527:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 1))
private noncomputable def fg73r528:FQ.R:=.le (.v 4) (.k 358)
private noncomputable def fg73r529:FQ.R:=.le (.add (.v 6) (.v 0)) (.v 5)
private noncomputable def fg73r530:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def fg73r531:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def fg73r532:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul (2) (.k 179))
private noncomputable def fg73r533:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 8)) (.v 6))
private noncomputable def fg73r534:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (5) (.k 512))
private noncomputable def fg73r535:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (192256) (.sub (.v 0) (.v 1))) (.mul (192256) (.v 1))) (.mul (-538624) (.v 2))) (.mul (119084) (.v 3))) (.mul (150228) (.sub (.v 4) (.v 5)))) (.mul (-269312) (.v 6))) (.mul (-73172) (.sub (.v 7) (.v 5)))) (.mul (6590) (.v 8))) (.mul (7963) (.v 9))) (.mul (5452) (.v 10))) (.k 0)
private noncomputable def fg73r536:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r537:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r538:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r539:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r540:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r541:FQ.R:=.le (.neg (.k 128)) (.v 9)
private noncomputable def fg73r542:FQ.R:=.le (.mul (-4) (.k 128)) (.v 10)
private noncomputable def fg73r543:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r544:FQ.R:=.le (.mul (-8) (.k 128)) (.v 10)
private noncomputable def fg73r545:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r546:FQ.R:=.le (.mul (-12) (.k 128)) (.v 10)
private noncomputable def fg73r547:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r548:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r549:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r550:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r551:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r552:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 10)
private noncomputable def fg73r553:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r554:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r555:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1042786304) (.sub (.v 0) (.v 1))) (.mul (1042786304) (.v 1))) (.mul (-2930854912) (.v 2))) (.mul (645485036) (.v 3))) (.mul (819942420) (.sub (.v 4) (.v 5)))) (.mul (-1465427456) (.v 6))) (.mul (-397301268) (.sub (.v 7) (.v 5)))) (.mul (28936558) (.v 8))) (.mul (42053003) (.v 9))) (.mul (29829564) (.v 10))) (.k 0)
private noncomputable def fg73r556:FQ.R:=.le (.neg (.k 512)) (.v 9)
private noncomputable def fg73r557:FQ.R:=.le (.mul (-4) (.k 512)) (.v 10)
private noncomputable def fg73r558:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def fg73r559:FQ.R:=.le (.mul (-8) (.k 512)) (.v 10)
private noncomputable def fg73r560:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def fg73r561:FQ.R:=.le (.mul (-12) (.k 512)) (.v 10)
private noncomputable def fg73r562:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r563:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def fg73r564:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (192256) (.sub (.v 0) (.v 1))) (.mul (192256) (.v 1))) (.mul (-538624) (.v 2))) (.mul (119084) (.v 3))) (.mul (150228) (.sub (.v 4) (.v 5)))) (.mul (-269312) (.v 6))) (.mul (-73172) (.sub (.v 7) (.v 5)))) (.mul (6590) (.v 8))) (.mul (538624) (.v 6))) (.mul (-80920) (.v 9))) (.mul (7963) (.v 10))) (.mul (5452) (.v 11))) (.k 0)
private noncomputable def fg73r565:FQ.R:=.le (.sub (.mul (2) (.v 9)) (.v 0)) (.v 4)
private noncomputable def fg73r566:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r567:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r568:FQ.R:=.le (.neg (.k 128)) (.v 10)
private noncomputable def fg73r569:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 11)
private noncomputable def fg73r570:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r571:FQ.R:=.le (.k 128) (.v 9)
private noncomputable def fg73r572:FQ.R:=.le (.mul (-12) (.k 128)) (.v 11)
private noncomputable def fg73r573:FQ.R:=.le (.sub (.v 9) (.k 128)) (.v 8)
private noncomputable def fg73r574:FQ.R:=.le (.mul (2) (.add (.k 70) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r575:FQ.R:=.eq (.v 9) (.k 128)
private noncomputable def fg73r576:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r577:FQ.R:=.le (.v 9) (.v 4)
private noncomputable def fg73r578:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 11)
private noncomputable def fg73r579:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r580:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r581:FQ.R:=.le (.mul (-4) (.k 128)) (.v 11)
private noncomputable def fg73r582:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r583:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r584:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r585:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r586:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r587:FQ.R:=.le (.mul (4) (.k 128)) (.v 10)
private noncomputable def fg73r588:FQ.R:=.le (.mul (9) (.k 128)) (.v 11)
private noncomputable def fg73r589:FQ.R:=.le (.v 3) (.k 70)
private noncomputable def fg73r590:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r591:FQ.R:=.le (.mul (-6) (.k 128)) (.v 11)
private noncomputable def fg73r592:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r593:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def fg73r594:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r595:FQ.R:=.le (.mul (0) (.k 128)) (.v 11)
private noncomputable def fg73r596:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r597:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r598:FQ.R:=.le (.add (.k 91) (.k 1)) (.v 4)
private noncomputable def fg73r599:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r600:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 9)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r601:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r602:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r603:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r604:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r605:FQ.R:=.le (.mul (-8) (.k 128)) (.v 11)
private noncomputable def fg73r606:FQ.R:=.le (.add (.k 138) (.k 1)) (.v 3)
private noncomputable def fg73r607:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 128))
private noncomputable def fg73r608:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (773120) (.sub (.v 0) (.v 1))) (.mul (773120) (.v 1))) (.mul (-2154496) (.v 2))) (.mul (479792) (.v 3))) (.mul (597456) (.sub (.v 4) (.v 5)))) (.mul (-1077248) (.v 6))) (.mul (-293328) (.sub (.v 7) (.v 5)))) (.mul (24290) (.v 8))) (.mul (30422) (.v 9))) (.mul (1349) (.v 10))) (.mul (21707) (.v 11))) (.k 0)
private noncomputable def fg73r609:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r610:FQ.R:=.le (.neg (.k 256)) (.v 9)
private noncomputable def fg73r611:FQ.R:=.le (.mul (-2) (.k 256)) (.v 10)
private noncomputable def fg73r612:FQ.R:=.le (.mul (-4) (.k 256)) (.v 11)
private noncomputable def fg73r613:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fg73r614:FQ.R:=.le (.mul (-8) (.k 256)) (.v 11)
private noncomputable def fg73r615:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def fg73r616:FQ.R:=.le (.mul (-12) (.k 256)) (.v 11)
private noncomputable def fg73r617:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r618:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def fg73r619:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fg73r620:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1546240) (.sub (.v 0) (.v 1))) (.mul (1546240) (.v 1))) (.mul (-4328448) (.v 2))) (.mul (953496) (.v 3))) (.mul (1210728) (.sub (.v 4) (.v 5)))) (.mul (-2164224) (.v 6))) (.mul (-592744) (.sub (.v 7) (.v 5)))) (.mul (49390) (.v 8))) (.mul (60996) (.v 9))) (.mul (1207) (.v 10))) (.mul (43741) (.v 11))) (.k 0)
private noncomputable def fg73r621:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (149575262208) (.sub (.v 0) (.v 1))) (.mul (149575262208) (.v 1))) (.mul (-419873515520) (.v 2))) (.mul (92387985840) (.v 3))) (.mul (117548771920) (.sub (.v 4) (.v 5)))) (.mul (-209936757760) (.v 6))) (.mul (-57187276368) (.sub (.v 7) (.v 5)))) (.mul (4073727925) (.v 8))) (.mul (5909514496) (.v 9))) (.mul (117893546) (.v 10))) (.mul (4237923718) (.v 11))) (.k 0)
private noncomputable def fg73r622:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1042786304) (.sub (.v 0) (.v 1))) (.mul (1042786304) (.v 1))) (.mul (-2930854912) (.v 2))) (.mul (645485036) (.v 3))) (.mul (819942420) (.sub (.v 4) (.v 5)))) (.mul (-1465427456) (.v 6))) (.mul (-397301268) (.sub (.v 7) (.v 5)))) (.mul (28936558) (.v 8))) (.mul (1872544768) (.v 6))) (.mul (-436678088) (.v 9))) (.mul (42053003) (.v 10))) (.mul (29829564) (.v 11))) (.k 0)
private noncomputable def fg73r623:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r624:FQ.R:=.le (.neg (.k 512)) (.v 10)
private noncomputable def fg73r625:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 11)
private noncomputable def fg73r626:FQ.R:=.le (.k 512) (.v 9)
private noncomputable def fg73r627:FQ.R:=.le (.mul (-12) (.k 512)) (.v 11)
private noncomputable def fg73r628:FQ.R:=.le (.sub (.v 9) (.k 512)) (.v 8)
private noncomputable def fg73r629:FQ.R:=.eq (.v 9) (.k 512)
private noncomputable def fg73r630:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 3)
private noncomputable def fg73r631:FQ.R:=.le (.mul (2) (.add (.k 281) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r632:FQ.R:=.le (.add (.k 564) (.k 1)) (.v 4)
private noncomputable def fg73r633:FQ.R:=.le (.add (.k 232) (.k 1)) (.v 3)
private noncomputable def fg73r634:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def fg73r635:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 11)
private noncomputable def fg73r636:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r637:FQ.R:=.le (.mul (-4) (.k 512)) (.v 11)
private noncomputable def fg73r638:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r639:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r640:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r641:FQ.R:=.le (.mul (4) (.k 512)) (.v 10)
private noncomputable def fg73r642:FQ.R:=.le (.mul (9) (.k 512)) (.v 11)
private noncomputable def fg73r643:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r644:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 4)
private noncomputable def fg73r645:FQ.R:=.le (.mul (-6) (.k 512)) (.v 11)
private noncomputable def fg73r646:FQ.R:=.le (.add (.k 280) (.k 1)) (.v 3)
private noncomputable def fg73r647:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def fg73r648:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r649:FQ.R:=.le (.v 3) (.k 332)
private noncomputable def fg73r650:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r651:FQ.R:=.le (.mul (0) (.k 512)) (.v 11)
private noncomputable def fg73r652:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def fg73r653:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fg73r654:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 179))
private noncomputable def fg73r655:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r656:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 171))
private noncomputable def fg73r657:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 4)
private noncomputable def fg73r658:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def fg73r659:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def fg73r660:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r661:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r662:FQ.R:=.le (.mul (-8) (.k 512)) (.v 11)
private noncomputable def fg73r663:FQ.R:=.le (.add (.k 554) (.k 1)) (.v 3)
private noncomputable def fg73r664:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 512))
private noncomputable def fg73r665:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (107527772848230400) (.sub (.v 0) (.v 1))) (.mul (-301280646565324800) (.v 2))) (.mul (66558962283745800) (.v 3))) (.mul (84081360998916600) (.sub (.v 4) (.v 5)))) (.mul (-150640323282662400) (.v 6))) (.mul (-40968810564484600) (.sub (.v 7) (.v 5)))) (.mul (2699205161424491) (.v 8))) (.mul (21556275217216000) (.v 9))) (.mul (4328095883456650) (.v 10))) (.mul (3025407376533900) (.v 11))) (.k 0)
private noncomputable def fg73r666:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r667:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r668:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def fg73r669:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r670:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r671:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r672:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r673:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r674:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r675:FQ.R:=.le (.add (.mul (2) (.v 9)) (.v 12)) (.add (.v 7) (.v 4))
private noncomputable def fg73r676:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r677:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 12)
private noncomputable def fg73r678:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 70))
private noncomputable def fg73r679:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def fg73r680:FQ.R:=.eq (.v 8) (.v 9)
private noncomputable def fg73r681:FQ.R:=.eq (.v 9) (.mul (2) (.k 128))
private noncomputable def fg73r682:FQ.R:=.le (.mul (2) (.v 9)) (.mul (3) (.v 8))
private noncomputable def fg73r683:FQ.R:=.eq (.v 9) (.mul (3) (.k 128))
private noncomputable def fg73r684:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r685:FQ.R:=.le (.mul (4) (.k 128)) (.v 9)
private noncomputable def fg73r686:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 12)
private noncomputable def fg73r687:FQ.R:=.le (.v 12) (.k 128)
private noncomputable def fg73r688:FQ.R:=.le (.mul (-5) (.k 128)) (.v 11)
private noncomputable def fg73r689:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 10)
private noncomputable def fg73r690:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r691:FQ.R:=.le (.v 12) (.mul (2) (.k 128))
private noncomputable def fg73r692:FQ.R:=.le (.mul (2) (.k 128)) (.v 10)
private noncomputable def fg73r693:FQ.R:=.le (.v 12) (.mul (3) (.k 128))
private noncomputable def fg73r694:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 12))) (.v 11)
private noncomputable def fg73r695:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r696:FQ.R:=.le (.mul (2) (.k 128)) (.v 9)
private noncomputable def fg73r697:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r698:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 12)) (.v 4))
private noncomputable def fg73r699:FQ.R:=.le (.mul (-9) (.k 128)) (.v 11)
private noncomputable def fg73r700:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def fg73r701:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r702:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def fg73r703:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def fg73r704:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fg73r705:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def fg73r706:FQ.R:=.le (.mul (-3) (.k 128)) (.v 11)
private noncomputable def fg73r707:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r708:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r709:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def fg73r710:FQ.R:=.le (.v 4) (.k 91)
private noncomputable def fg73r711:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r712:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def fg73r713:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r714:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r715:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def fg73r716:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def fg73r717:FQ.R:=.le (.v 3) (.k 138)
private noncomputable def fg73r718:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r719:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r720:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r721:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r722:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r723:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r724:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (773120) (.sub (.v 0) (.v 1))) (.mul (773120) (.v 1))) (.mul (-2154496) (.v 2))) (.mul (479792) (.v 3))) (.mul (597456) (.sub (.v 4) (.v 5)))) (.mul (-1077248) (.v 6))) (.mul (-293328) (.sub (.v 7) (.v 5)))) (.mul (24290) (.v 8))) (.mul (2154496) (.v 6))) (.mul (-321098) (.v 9))) (.mul (30422) (.v 10))) (.mul (1349) (.v 11))) (.mul (21707) (.v 12))) (.k 0)
private noncomputable def fg73r725:FQ.R:=.le (.neg (.k 256)) (.v 10)
private noncomputable def fg73r726:FQ.R:=.le (.mul (-2) (.k 256)) (.v 11)
private noncomputable def fg73r727:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r728:FQ.R:=.le (.k 256) (.v 9)
private noncomputable def fg73r729:FQ.R:=.le (.mul (-12) (.k 256)) (.v 12)
private noncomputable def fg73r730:FQ.R:=.le (.sub (.v 9) (.k 256)) (.v 8)
private noncomputable def fg73r731:FQ.R:=.eq (.v 9) (.k 256)
private noncomputable def fg73r732:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 3)
private noncomputable def fg73r733:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 4)
private noncomputable def fg73r734:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fg73r735:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 12)
private noncomputable def fg73r736:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r737:FQ.R:=.le (.mul (-4) (.k 256)) (.v 12)
private noncomputable def fg73r738:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r739:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r740:FQ.R:=.le (.mul (3) (.k 256)) (.v 11)
private noncomputable def fg73r741:FQ.R:=.le (.mul (4) (.k 256)) (.v 10)
private noncomputable def fg73r742:FQ.R:=.le (.mul (9) (.k 256)) (.v 12)
private noncomputable def fg73r743:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def fg73r744:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fg73r745:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def fg73r746:FQ.R:=.le (.mul (-6) (.k 256)) (.v 12)
private noncomputable def fg73r747:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r748:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def fg73r749:FQ.R:=.le (.add (.k 232) (.k 1)) (.v 4)
private noncomputable def fg73r750:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r751:FQ.R:=.le (.v 3) (.k 166)
private noncomputable def fg73r752:FQ.R:=.le (.mul (0) (.k 256)) (.v 12)
private noncomputable def fg73r753:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def fg73r754:FQ.R:=.le (.add (.k 166) (.k 1)) (.v 3)
private noncomputable def fg73r755:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r756:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fg73r757:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r758:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def fg73r759:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1546240) (.sub (.v 0) (.v 1))) (.mul (1546240) (.v 1))) (.mul (-4328448) (.v 2))) (.mul (953496) (.v 3))) (.mul (1210728) (.sub (.v 4) (.v 5)))) (.mul (-2164224) (.v 6))) (.mul (-592744) (.sub (.v 7) (.v 5)))) (.mul (49390) (.v 8))) (.mul (2782208) (.v 6))) (.mul (-641274) (.v 9))) (.mul (60996) (.v 10))) (.mul (1207) (.v 11))) (.mul (43741) (.v 12))) (.k 0)
private noncomputable def fg73r760:FQ.R:=.le (.v 3) (.k 140)
private noncomputable def fg73r761:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r762:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fg73r763:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fg73r764:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def fg73r765:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fg73r766:FQ.R:=.le (.mul (-8) (.k 256)) (.v 12)
private noncomputable def fg73r767:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def fg73r768:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 256))
private noncomputable def fg73r769:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def fg73r770:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1731899392) (.sub (.v 0) (.v 1))) (.mul (300099584) (.v 1))) (.mul (-4801593344) (.v 2))) (.mul (1074685472) (.v 3))) (.mul (1326111200) (.sub (.v 4) (.v 5)))) (.mul (-2400796672) (.v 6))) (.mul (-657213920) (.sub (.v 7) (.v 5)))) (.mul (44119437) (.v 8))) (.mul (276301824) (.v 9))) (.mul (65159508) (.v 10))) (.mul (2704682) (.v 11))) (.mul (48127382) (.v 12))) (.k 0)
private noncomputable def fg73r771:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fg73r772:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fg73r773:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (149575262208) (.sub (.v 0) (.v 1))) (.mul (149575262208) (.v 1))) (.mul (-419873515520) (.v 2))) (.mul (92387985840) (.v 3))) (.mul (117548771920) (.sub (.v 4) (.v 5)))) (.mul (-209936757760) (.v 6))) (.mul (-57187276368) (.sub (.v 7) (.v 5)))) (.mul (4073727925) (.v 8))) (.mul (144985747456) (.v 6))) (.mul (-62133052084) (.v 9))) (.mul (5909514496) (.v 10))) (.mul (117893546) (.v 11))) (.mul (4237923718) (.v 12))) (.k 0)
private noncomputable def fg73r774:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r775:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r776:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r777:FQ.R:=.eq (.v 9) (.mul (3) (.k 256))
private noncomputable def fg73r778:FQ.R:=.le (.mul (-3) (.k 256)) (.v 12)
private noncomputable def fg73r779:FQ.R:=.le (.add (.k 229) (.k 1)) (.v 3)
private noncomputable def fg73r780:FQ.R:=.le (.add (.k 562) (.k 1)) (.v 4)
private noncomputable def fg73r781:FQ.R:=.eq (.v 9) (.mul (2) (.k 512))
private noncomputable def fg73r782:FQ.R:=.eq (.v 9) (.mul (3) (.k 512))
private noncomputable def fg73r783:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def fg73r784:FQ.R:=.le (.mul (4) (.k 512)) (.v 9)
private noncomputable def fg73r785:FQ.R:=.le (.v 12) (.k 512)
private noncomputable def fg73r786:FQ.R:=.le (.mul (-5) (.k 512)) (.v 11)
private noncomputable def fg73r787:FQ.R:=.le (.sub (.v 12) (.k 512)) (.v 10)
private noncomputable def fg73r788:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def fg73r789:FQ.R:=.le (.v 12) (.mul (2) (.k 512))
private noncomputable def fg73r790:FQ.R:=.le (.mul (2) (.k 512)) (.v 10)
private noncomputable def fg73r791:FQ.R:=.le (.v 12) (.mul (3) (.k 512))
private noncomputable def fg73r792:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 12))) (.v 11)
private noncomputable def fg73r793:FQ.R:=.le (.mul (2) (.k 512)) (.v 9)
private noncomputable def fg73r794:FQ.R:=.le (.mul (-9) (.k 512)) (.v 11)
private noncomputable def fg73r795:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 230))
private noncomputable def fg73r796:FQ.R:=.le (.add (.k 281) (.k 1)) (.v 3)
private noncomputable def fg73r797:FQ.R:=.le (.mul (-3) (.k 512)) (.v 11)
private noncomputable def fg73r798:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def fg73r799:FQ.R:=.le (.sub (.v 12) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r800:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def fg73r801:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def fg73r802:FQ.R:=.le (.v 3) (.k 554)
private noncomputable def fg73r803:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r804:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 512))
private noncomputable def fg73r805:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 512))
private noncomputable def fg73r806:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r807:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 512))
private noncomputable def fg73r808:FQ.R:=.le (.mul (17) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r809:FQ.R:=.le (.v 3) (.sub (.v 12) (.mul (2) (.v 7)))
private noncomputable def fg73r810:FQ.R:=.le (.add (.sub (.v 12) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r811:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 12))
private noncomputable def fg73r812:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (107527772848230400) (.sub (.v 0) (.v 1))) (.mul (-301280646565324800) (.v 2))) (.mul (66558962283745800) (.v 3))) (.mul (84081360998916600) (.sub (.v 4) (.v 5)))) (.mul (-150640323282662400) (.v 6))) (.mul (-40968810564484600) (.sub (.v 7) (.v 5)))) (.mul (2699205161424491) (.v 8))) (.mul (74777351141520384) (.v 6))) (.mul (21556275217216000) (.v 9))) (.mul (-44477084255235782) (.v 10))) (.mul (4328095883456650) (.v 11))) (.mul (3025407376533900) (.v 12))) (.k 0)
private noncomputable def fg73r813:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r814:FQ.R:=.le (.neg (.k 512)) (.v 11)
private noncomputable def fg73r815:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r816:FQ.R:=.le (.k 512) (.v 10)
private noncomputable def fg73r817:FQ.R:=.le (.mul (-12) (.k 512)) (.v 12)
private noncomputable def fg73r818:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r819:FQ.R:=.le (.sub (.v 10) (.k 512)) (.v 8)
private noncomputable def fg73r820:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 12)
private noncomputable def fg73r821:FQ.R:=.le (.mul (-4) (.k 512)) (.v 12)
private noncomputable def fg73r822:FQ.R:=.eq (.v 10) (.k 512)
private noncomputable def fg73r823:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def fg73r824:FQ.R:=.le (.mul (9) (.k 512)) (.v 12)
private noncomputable def fg73r825:FQ.R:=.le (.mul (0) (.k 512)) (.v 12)
private noncomputable def fg73r826:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 12) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 13)
private noncomputable def fg73r827:FQ.R:=.le (.v 13) (.k 128)
private noncomputable def fg73r828:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 10)
private noncomputable def fg73r829:FQ.R:=.le (.v 13) (.mul (2) (.k 128))
private noncomputable def fg73r830:FQ.R:=.le (.v 13) (.mul (3) (.k 128))
private noncomputable def fg73r831:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 13))) (.v 11)
private noncomputable def fg73r832:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 13)
private noncomputable def fg73r833:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fg73r834:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 13)) (.v 4))
private noncomputable def fg73r835:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def fg73r836:FQ.R:=.le (.mul (2) (.v 5)) (.v 13)
private noncomputable def fg73r837:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r838:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.k 0)
private noncomputable def fg73r839:FQ.R:=.le (.add (.mul (2) (.v 9)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fg73r840:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r841:FQ.R:=.le (.v 4) (.k 281)
private noncomputable def fg73r842:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r843:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fg73r844:FQ.R:=.le (.v 4) (.k 283)
private noncomputable def fg73r845:FQ.R:=.eq (.v 9) (.mul (2) (.k 256))
private noncomputable def fg73r846:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def fg73r847:FQ.R:=.le (.mul (4) (.k 256)) (.v 9)
private noncomputable def fg73r848:FQ.R:=.le (.mul (2) (.k 256)) (.v 9)
private noncomputable def fg73r849:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 13)
private noncomputable def fg73r850:FQ.R:=.le (.v 13) (.k 256)
private noncomputable def fg73r851:FQ.R:=.le (.neg (.k 256)) (.v 11)
private noncomputable def fg73r852:FQ.R:=.le (.mul (-5) (.k 256)) (.v 12)
private noncomputable def fg73r853:FQ.R:=.le (.sub (.v 13) (.k 256)) (.v 10)
private noncomputable def fg73r854:FQ.R:=.le (.mul (2) (.k 256)) (.v 12)
private noncomputable def fg73r855:FQ.R:=.le (.v 13) (.mul (2) (.k 256))
private noncomputable def fg73r856:FQ.R:=.le (.sub (.v 13) (.mul (2) (.k 256))) (.v 11)
private noncomputable def fg73r857:FQ.R:=.le (.mul (2) (.k 256)) (.v 10)
private noncomputable def fg73r858:FQ.R:=.le (.v 13) (.mul (3) (.k 256))
private noncomputable def fg73r859:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 13))) (.v 12)
private noncomputable def fg73r860:FQ.R:=.le (.mul (-9) (.k 256)) (.v 12)
private noncomputable def fg73r861:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def fg73r862:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fg73r863:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def fg73r864:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def fg73r865:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def fg73r866:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def fg73r867:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r868:FQ.R:=.le (.sub (.v 13) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r869:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r870:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fg73r871:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def fg73r872:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def fg73r873:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r874:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def fg73r875:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul (2) (.v 7)))
private noncomputable def fg73r876:FQ.R:=.le (.add (.sub (.v 13) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r877:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 13))
private noncomputable def fg73r878:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1731899392) (.sub (.v 0) (.v 1))) (.mul (300099584) (.v 1))) (.mul (-4801593344) (.v 2))) (.mul (1074685472) (.v 3))) (.mul (1326111200) (.sub (.v 4) (.v 5)))) (.mul (-2400796672) (.v 6))) (.mul (-657213920) (.sub (.v 7) (.v 5)))) (.mul (44119437) (.v 8))) (.mul (1548093440) (.v 6))) (.mul (276301824) (.v 9))) (.mul (-701898516) (.v 10))) (.mul (65159508) (.v 11))) (.mul (2704682) (.v 12))) (.mul (48127382) (.v 13))) (.k 0)
private noncomputable def fg73r879:FQ.R:=.le (.mul (-2) (.k 256)) (.v 12)
private noncomputable def fg73r880:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r881:FQ.R:=.le (.k 256) (.v 10)
private noncomputable def fg73r882:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def fg73r883:FQ.R:=.le (.sub (.v 10) (.k 256)) (.v 8)
private noncomputable def fg73r884:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 13)
private noncomputable def fg73r885:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fg73r886:FQ.R:=.eq (.v 10) (.k 256)
private noncomputable def fg73r887:FQ.R:=.le (.mul (3) (.k 256)) (.v 12)
private noncomputable def fg73r888:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def fg73r889:FQ.R:=.le (.mul (9) (.k 256)) (.v 13)
private noncomputable def fg73r890:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r891:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def fg73r892:FQ.R:=.le (.mul (0) (.k 256)) (.v 13)
private noncomputable def fg73r893:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r894:FQ.R:=.le (.v 13) (.sub (.mul (4) (.v 9)) (.k 256))
private noncomputable def fg73r895:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 3)
private noncomputable def fg73r896:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r897:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def fg73r898:FQ.R:=.le (.mul (2) (.add (.k 256) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r899:FQ.R:=.le (.v 13) (.k 512)
private noncomputable def fg73r900:FQ.R:=.le (.sub (.v 13) (.k 512)) (.v 10)
private noncomputable def fg73r901:FQ.R:=.le (.v 13) (.mul (2) (.k 512))
private noncomputable def fg73r902:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 12)
private noncomputable def fg73r903:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 13))) (.v 11)
private noncomputable def fg73r904:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 0))
private noncomputable def fg73r905:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def fg73r906:FQ.R:=.le (.sub (.v 12) (.v 13)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r907:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def fg73r908:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fg73r909:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 13)
private noncomputable def fg73r910:FQ.R:=.le (.mul (-5) (.k 512)) (.v 12)
private noncomputable def fg73r911:FQ.R:=.le (.sub (.v 13) (.k 512)) (.v 11)
private noncomputable def fg73r912:FQ.R:=.le (.mul (2) (.k 512)) (.v 12)
private noncomputable def fg73r913:FQ.R:=.le (.v 13) (.mul (3) (.k 512))
private noncomputable def fg73r914:FQ.R:=.le (.v 13) (.sub (.mul (4) (.v 10)) (.k 512))
private noncomputable def fg73r915:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 13))) (.v 12)
private noncomputable def fg73r916:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 13)) (.v 4))
private noncomputable def fg73r917:FQ.R:=.le (.mul (-9) (.k 512)) (.v 12)
private noncomputable def fg73r918:FQ.R:=.le (.mul (-6) (.k 512)) (.v 12)
private noncomputable def fg73r919:FQ.R:=.le (.mul (-3) (.k 512)) (.v 12)
private noncomputable def fg73r920:FQ.R:=.le (.add (.k 332) (.k 1)) (.v 3)
private noncomputable def fg73r921:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fg73r922:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fg73r923:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r924:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fg73r925:FQ.R:=.le (.mul (-8) (.k 512)) (.v 12)
private noncomputable def fg73r926:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r927:FQ.R:=.eq (.v 10) (.mul (2) (.k 512))
private noncomputable def fg73r928:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r929:FQ.R:=.le (.add (.k 724) (.k 1)) (.v 3)
private noncomputable def fg73r930:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r931:FQ.R:=.eq (.v 10) (.mul (3) (.k 512))
private noncomputable def fg73r932:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 512))
private noncomputable def fg73r933:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def fg73r934:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fg73r935:FQ.R:=.le (.mul (2) (.v 5)) (.v 14)
private noncomputable def fg73r936:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r937:FQ.R:=.le (.v 14) (.k 256)
private noncomputable def fg73r938:FQ.R:=.le (.sub (.v 14) (.k 256)) (.v 10)
private noncomputable def fg73r939:FQ.R:=.le (.v 14) (.mul (2) (.k 256))
private noncomputable def fg73r940:FQ.R:=.le (.sub (.v 14) (.mul (2) (.k 256))) (.v 11)
private noncomputable def fg73r941:FQ.R:=.le (.v 14) (.mul (3) (.k 256))
private noncomputable def fg73r942:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 14))) (.v 12)
private noncomputable def fg73r943:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fg73r944:FQ.R:=.le (.sub (.v 14) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r945:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 14)) (.v 4))
private noncomputable def fg73r946:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r947:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fg73r948:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 13)
private noncomputable def fg73r949:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul (2) (.k 0))
private noncomputable def fg73r950:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fg73r951:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r952:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 14))
private noncomputable def fg73r953:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fg73r954:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r955:FQ.R:=.le (.v 3) (.k 114)
private noncomputable def fg73r956:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 3)
private noncomputable def fg73r957:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fg73r958:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r959:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fg73r960:FQ.R:=.le (.mul (-5) (.k 256)) (.v 13)
private noncomputable def fg73r961:FQ.R:=.le (.sub (.v 14) (.k 256)) (.v 11)
private noncomputable def fg73r962:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def fg73r963:FQ.R:=.le (.sub (.v 14) (.mul (2) (.k 256))) (.v 12)
private noncomputable def fg73r964:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def fg73r965:FQ.R:=.le (.v 14) (.sub (.mul (4) (.v 10)) (.k 256))
private noncomputable def fg73r966:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 14))) (.v 13)
private noncomputable def fg73r967:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fg73r968:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def fg73r969:FQ.R:=.le (.mul (-9) (.k 256)) (.v 13)
private noncomputable def fg73r970:FQ.R:=.le (.mul (-3) (.k 256)) (.v 13)
private noncomputable def fg73r971:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fg73r972:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fg73r973:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fg73r974:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fg73r975:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fg73r976:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def fg73r977:FQ.R:=.eq (.v 10) (.mul (2) (.k 256))
private noncomputable def fg73r978:FQ.R:=.eq (.v 10) (.mul (3) (.k 256))
private noncomputable def fg73r979:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 13) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r980:FQ.R:=.le (.v 14) (.k 512)
private noncomputable def fg73r981:FQ.R:=.le (.sub (.v 14) (.k 512)) (.v 11)
private noncomputable def fg73r982:FQ.R:=.le (.v 14) (.mul (2) (.k 512))
private noncomputable def fg73r983:FQ.R:=.le (.v 14) (.mul (3) (.k 512))
private noncomputable def fg73r984:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 14))) (.v 12)
private noncomputable def fg73r985:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 13)
private noncomputable def fg73r986:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fg73r987:FQ.R:=.le (.mul (2) (.v 5)) (.v 15)
private noncomputable def fg73r988:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r989:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def fg73r990:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 11)
private noncomputable def fg73r991:FQ.R:=.le (.v 15) (.mul (2) (.k 256))
private noncomputable def fg73r992:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 256))) (.v 12)
private noncomputable def fg73r993:FQ.R:=.le (.v 15) (.mul (3) (.k 256))
private noncomputable def fg73r994:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 15))) (.v 13)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r1,fg73r2,fg73r3],[1,2,1]⟩,⟨[fg73r4,fg73r1,fg73r5],[1,1,1]⟩,⟨[fg73r5,fg73r4,fg73r1],[1,1,1]⟩,⟨[fg73r1,fg73r6,fg73r5],[1,1,1]⟩,⟨[fg73r0,fg73r7,fg73r8],[1,1,1]⟩,⟨[fg73r9,fg73r10,fg73r11],[1,1,-1]⟩,⟨[fg73r9,fg73r10,fg73r12],[1,1,-1]⟩,⟨[fg73r13,fg73r14,fg73r15],[1,1,1]⟩,⟨[fg73r9,fg73r10,fg73r16],[1,1,1]⟩,⟨[fg73r3,fg73r1,fg73r2],[1,1,2]⟩,⟨[fg73r1,fg73r3,fg73r2],[1,1,2]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r17,fg73r18],[1,1]⟩,⟨[fg73r19,fg73r20],[1,1]⟩,⟨[fg73r21,fg73r6,fg73r22,fg73r23],[2,3,1,1]⟩,⟨[fg73r24,fg73r25,fg73r26,fg73r27],[-1,12,4,4]⟩,⟨[fg73r28,fg73r29],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r9,fg73r23,fg73r30,fg73r31,fg73r21],[2,1,3,1,2]⟩]
private theorem fg73k3:WidePrice73.allOkay73 4 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r25,fg73r32,fg73r33,fg73r34,fg73r35,fg73r36],[8,4,4,8,-4,1]⟩,⟨[fg73r37,fg73r38,fg73r39,fg73r40,fg73r41,fg73r42],[8,4,4,-4,8,1]⟩,⟨[fg73r43,fg73r44,fg73r45,fg73r46,fg73r47,fg73r48],[-4,4,1,4,8,8]⟩,⟨[fg73r49,fg73r50,fg73r51,fg73r52,fg73r53,fg73r54],[-6,-6,10,12,2,1]⟩,⟨[fg73r55,fg73r56,fg73r57,fg73r58,fg73r34,fg73r59],[2,4,-1,1,2,1]⟩,⟨[fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65],[1,2,2,4,-1,1]⟩,⟨[fg73r24,fg73r10,fg73r66,fg73r67,fg73r26,fg73r68],[1,10,-6,6,2,12]⟩,⟨[fg73r69,fg73r70,fg73r71,fg73r44,fg73r72,fg73r73],[8,-4,8,4,4,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 5 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r55,fg73r74,fg73r75,fg73r30,fg73r76,fg73r77],[1,1,1,2,-3,1]⟩,⟨[fg73r49,fg73r78,fg73r79,fg73r80,fg73r76],[-5,1,1,1,1]⟩,⟨[fg73r81,fg73r77,fg73r82,fg73r83,fg73r66],[1,-5,1,1,1]⟩,⟨[fg73r49,fg73r84,fg73r85,fg73r86,fg73r77],[-5,1,1,1,1]⟩,⟨[fg73r87,fg73r88,fg73r6,fg73r89,fg73r77,fg73r90,fg73r91],[10,1,10,2,-6,12,-6]⟩,⟨[fg73r92,fg73r34,fg73r93,fg73r94,fg73r95,fg73r96,fg73r97],[1,4,3,3,2,1,6]⟩,⟨[fg73r98,fg73r99,fg73r100,fg73r101,fg73r90,fg73r102,fg73r103],[4,8,1,4,8,-4,8]⟩,⟨[fg73r87,fg73r104,fg73r77,fg73r6,fg73r105,fg73r34,fg73r106],[10,-6,-6,10,2,12,1]⟩,⟨[fg73r55,fg73r107,fg73r108,fg73r61,fg73r109,fg73r110,fg73r111],[28,12,12,4,4,4,-1]⟩,⟨[fg73r37,fg73r32,fg73r112,fg73r113,fg73r114,fg73r30,fg73r115],[4,3,6,3,1,5,3]⟩,⟨[fg73r55,fg73r107,fg73r44,fg73r116,fg73r62,fg73r117,fg73r118],[3,3,3,1,4,5,6]⟩,⟨[fg73r119,fg73r115,fg73r82,fg73r103,fg73r77,fg73r66],[1,1,1,2,-3,1]⟩,⟨[fg73r37,fg73r94,fg73r120,fg73r61,fg73r121,fg73r117,fg73r122],[4,3,3,3,1,5,6]⟩,⟨[fg73r92,fg73r123,fg73r62,fg73r94,fg73r115,fg73r124,fg73r125],[3,1,4,3,3,8,2]⟩,⟨[fg73r37,fg73r70,fg73r126,fg73r127,fg73r128,fg73r129],[4,-2,2,2,4,1]⟩,⟨[fg73r130,fg73r131,fg73r132,fg73r133,fg73r62,fg73r134],[1,4,2,-2,4,2]⟩,⟨[fg73r37,fg73r94,fg73r120,fg73r61,fg73r122,fg73r121,fg73r117],[4,3,3,3,6,1,5]⟩,⟨[fg73r92,fg73r123,fg73r125,fg73r62,fg73r94,fg73r124,fg73r115],[3,1,2,4,3,8,3]⟩,⟨[fg73r135,fg73r136,fg73r44,fg73r115,fg73r48,fg73r137,fg73r138],[1,3,3,3,4,5,6]⟩,⟨[fg73r139,fg73r140,fg73r141,fg73r93,fg73r142,fg73r143,fg73r44],[5,3,6,3,1,-4,3]⟩,⟨[fg73r95,fg73r144,fg73r145,fg73r146,fg73r115,fg73r94,fg73r147],[12,-1,12,4,4,28,4]⟩,⟨[fg73r0,fg73r94,fg73r148,fg73r149,fg73r150,fg73r44,fg73r151],[12,16,4,12,4,4,-1]⟩,⟨[fg73r152,fg73r153,fg73r154,fg73r44,fg73r93,fg73r155,fg73r156],[12,4,4,28,4,12,-1]⟩,⟨[fg73r43,fg73r157,fg73r158,fg73r159,fg73r137,fg73r160,fg73r161],[-6,10,-6,2,10,12,1]⟩,⟨[fg73r43,fg73r137,fg73r39,fg73r162,fg73r160,fg73r163,fg73r164],[-4,8,4,8,8,4,1]⟩,⟨[fg73r49,fg73r50,fg73r53,fg73r117,fg73r165,fg73r166,fg73r73],[-6,-6,2,10,12,10,1]⟩,⟨[fg73r69,fg73r32,fg73r167,fg73r93,fg73r168,fg73r169,fg73r170],[4,3,2,3,3,1,8]⟩,⟨[fg73r69,fg73r171,fg73r172,fg73r137,fg73r173,fg73r44,fg73r174],[8,2,3,19,3,6,12]⟩,⟨[fg73r139,fg73r175,fg73r66,fg73r176,fg73r177,fg73r165,fg73r178],[10,-6,-6,10,2,12,1]⟩,⟨[fg73r55,fg73r107,fg73r44,fg73r116,fg73r179,fg73r117,fg73r180],[3,3,3,1,-4,5,6]⟩]
private theorem fg73k5:WidePrice73.allOkay73 6 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r0,fg73r94,fg73r181,fg73r182,fg73r61,fg73r183,fg73r184,fg73r185],[12,4,12,4,28,12,4,-1]⟩,⟨[fg73r92,fg73r186,fg73r23,fg73r187,fg73r188,fg73r189,fg73r94,fg73r190],[12,-1,12,12,4,4,28,4]⟩,⟨[fg73r55,fg73r107,fg73r191,fg73r192,fg73r193,fg73r194,fg73r195,fg73r115],[3,3,1,9,1,6,-1,5]⟩,⟨[fg73r55,fg73r196,fg73r197,fg73r198,fg73r44,fg73r199,fg73r200,fg73r201],[4,8,4,12,28,12,12,-1]⟩,⟨[fg73r43,fg73r202,fg73r203,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208],[12,12,12,4,8,4,4,-3]⟩,⟨[fg73r37,fg73r209,fg73r210,fg73r41,fg73r211,fg73r44,fg73r212,fg73r213],[4,3,1,8,3,3,2,3]⟩,⟨[fg73r92,fg73r123,fg73r62,fg73r214,fg73r211,fg73r215,fg73r94,fg73r213],[3,1,4,8,3,2,3,3]⟩,⟨[fg73r92,fg73r216,fg73r217,fg73r23,fg73r218,fg73r219,fg73r94,fg73r220],[20,4,20,12,16,4,20,-5]⟩,⟨[fg73r49,fg73r107,fg73r158,fg73r221,fg73r62,fg73r222,fg73r223,fg73r224],[-5,1,-1,-1,2,1,3,3]⟩,⟨[fg73r55,fg73r225,fg73r226,fg73r227,fg73r228,fg73r90,fg73r229,fg73r103],[3,6,3,1,3,4,3,5]⟩,⟨[fg73r230,fg73r231,fg73r232,fg73r62,fg73r233,fg73r189,fg73r234,fg73r235],[2,3,8,4,1,3,3,3]⟩,⟨[fg73r236,fg73r52,fg73r237,fg73r238,fg73r93,fg73r239,fg73r224,fg73r223],[3,4,3,1,3,3,5,6]⟩,⟨[fg73r92,fg73r215,fg73r214,fg73r62,fg73r94,fg73r213,fg73r123,fg73r211],[3,2,8,4,3,3,1,3]⟩,⟨[fg73r92,fg73r94,fg73r34,fg73r240,fg73r41,fg73r241,fg73r211,fg73r213],[3,3,4,1,8,2,3,3]⟩,⟨[fg73r135,fg73r136,fg73r242,fg73r63,fg73r115,fg73r48,fg73r243,fg73r44],[1,3,1,9,3,6,-1,5]⟩,⟨[fg73r43,fg73r113,fg73r158,fg73r76,fg73r48,fg73r244,fg73r204,fg73r224],[-1,1,-1,-5,2,1,3,3]⟩,⟨[fg73r55,fg73r245,fg73r246,fg73r117,fg73r247,fg73r52,fg73r248,fg73r249],[3,1,3,5,3,4,3,6]⟩,⟨[fg73r55,fg73r48,fg73r250,fg73r251,fg73r252,fg73r253,fg73r117,fg73r254],[3,4,3,1,3,3,5,6]⟩,⟨[fg73r95,fg73r255,fg73r94,fg73r92,fg73r93,fg73r256,fg73r257,fg73r258],[2,1,7,1,1,1,-1,3]⟩,⟨[fg73r55,fg73r48,fg73r259,fg73r260,fg73r261,fg73r86,fg73r262,fg73r253],[3,4,2,8,1,3,3,3]⟩,⟨[fg73r263,fg73r120,fg73r77,fg73r264,fg73r66,fg73r6,fg73r265,fg73r266],[3,1,-1,-1,-5,3,-2,1]⟩,⟨[fg73r92,fg73r267,fg73r47,fg73r94,fg73r188,fg73r189,fg73r268,fg73r269],[12,-1,12,28,4,4,8,12]⟩]
private theorem fg73k6:WidePrice73.allOkay73 7 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r55,fg73r270,fg73r271,fg73r189,fg73r247,fg73r115,fg73r272,fg73r273,fg73r274],[14,1,2,6,6,2,6,10,12]⟩,⟨[fg73r275,fg73r276,fg73r93,fg73r277,fg73r189,fg73r278,fg73r61,fg73r279,fg73r280],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r55,fg73r94,fg73r250,fg73r281,fg73r189,fg73r282,fg73r283,fg73r284,fg73r274],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r285,fg73r175,fg73r277,fg73r189,fg73r61,fg73r286,fg73r287,fg73r280,fg73r288],[20,-4,24,56,4,8,8,8,-1]⟩,⟨[fg73r55,fg73r175,fg73r289,fg73r290,fg73r291,fg73r292,fg73r293],[3,2,1,2,1,1,3]⟩,⟨[fg73r55,fg73r84,fg73r294,fg73r295,fg73r296,fg73r297,fg73r298],[3,2,1,2,1,3,1]⟩,⟨[fg73r55,fg73r175,fg73r289,fg73r293,fg73r290,fg73r292,fg73r291],[3,2,1,3,2,1,1]⟩,⟨[fg73r275,fg73r276,fg73r93,fg73r277,fg73r189,fg73r278,fg73r61,fg73r299,fg73r52],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r55,fg73r94,fg73r250,fg73r300,fg73r189,fg73r282,fg73r283,fg73r284,fg73r301],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r43,fg73r93,fg73r302,fg73r44,fg73r303,fg73r189,fg73r48,fg73r304,fg73r305],[-4,56,24,4,8,8,8,20,-1]⟩,⟨[fg73r55,fg73r2,fg73r306,fg73r307,fg73r308,fg73r309,fg73r310,fg73r311],[12,8,12,8,12,12,4,-3]⟩,⟨[fg73r55,fg73r312,fg73r221,fg73r313,fg73r220,fg73r314,fg73r315,fg73r316,fg73r62],[4,4,-4,8,1,6,4,6,8]⟩,⟨[fg73r81,fg73r317,fg73r318,fg73r189,fg73r319,fg73r320,fg73r321],[2,1,2,3,1,3,1]⟩,⟨[fg73r55,fg73r94,fg73r322,fg73r61,fg73r323,fg73r324,fg73r90,fg73r325,fg73r326],[2,14,6,6,-6,2,12,10,1]⟩,⟨[fg73r37,fg73r225,fg73r237,fg73r327,fg73r328,fg73r93,fg73r329,fg73r330,fg73r103],[8,12,6,9,6,12,2,9,10]⟩,⟨[fg73r331,fg73r175,fg73r332,fg73r277,fg73r333,fg73r334,fg73r189,fg73r335],[12,12,4,8,8,4,12,-3]⟩,⟨[fg73r135,fg73r172,fg73r205,fg73r137,fg73r173,fg73r217,fg73r336,fg73r337],[4,6,8,14,6,12,12,-3]⟩,⟨[fg73r55,fg73r2,fg73r306,fg73r307,fg73r308,fg73r338,fg73r310,fg73r339],[12,8,12,8,12,12,4,3]⟩,⟨[fg73r135,fg73r172,fg73r205,fg73r137,fg73r173,fg73r340,fg73r336,fg73r341],[4,6,8,14,6,12,12,3]⟩,⟨[fg73r95,fg73r306,fg73r342,fg73r101,fg73r189,fg73r94,fg73r343,fg73r34,fg73r344],[6,-6,2,6,2,14,10,12,1]⟩,⟨[fg73r37,fg73r140,fg73r345,fg73r346,fg73r44,fg73r347,fg73r348,fg73r349,fg73r117],[8,6,9,12,12,2,6,9,10]⟩,⟨[fg73r55,fg73r175,fg73r350,fg73r351,fg73r333,fg73r228,fg73r352,fg73r353],[12,12,12,4,8,8,4,-3]⟩,⟨[fg73r135,fg73r136,fg73r354,fg73r336,fg73r205,fg73r115,fg73r355,fg73r337],[4,8,12,12,8,12,4,-3]⟩,⟨[fg73r43,fg73r356,fg73r357,fg73r205,fg73r358,fg73r359,fg73r189,fg73r360],[12,4,4,8,12,8,12,-3]⟩,⟨[fg73r135,fg73r355,fg73r217,fg73r361,fg73r336,fg73r205,fg73r115,fg73r337],[4,4,12,8,12,8,4,-3]⟩,⟨[fg73r0,fg73r245,fg73r333,fg73r202,fg73r362,fg73r217,fg73r363,fg73r364],[4,12,24,28,4,36,36,-9]⟩,⟨[fg73r365,fg73r366,fg73r189,fg73r107,fg73r44,fg73r367,fg73r368,fg73r55,fg73r369],[2,1,6,6,2,10,6,14,12]⟩,⟨[fg73r275,fg73r276,fg73r93,fg73r277,fg73r189,fg73r278,fg73r61,fg73r370,fg73r165],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r55,fg73r94,fg73r250,fg73r371,fg73r189,fg73r282,fg73r283,fg73r284,fg73r369],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r69,fg73r140,fg73r209,fg73r372,fg73r373,fg73r374,fg73r375,fg73r44,fg73r376],[8,4,2,9,6,12,2,12,9]⟩,⟨[fg73r55,fg73r175,fg73r377,fg73r351,fg73r228,fg73r378,fg73r352,fg73r379],[12,12,12,4,8,8,4,3]⟩,⟨[fg73r11,fg73r140,fg73r380,fg73r381,fg73r382,fg73r44,fg73r383,fg73r384],[8,8,12,12,4,12,4,3]⟩]
private theorem fg73k7:WidePrice73.allOkay73 8 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r365,fg73r385,fg73r386,fg73r55,fg73r387,fg73r44,fg73r388,fg73r389,fg73r390,fg73r391],[2,1,6,14,6,2,-6,12,6,16]⟩,⟨[fg73r95,fg73r306,fg73r342,fg73r392,fg73r393,fg73r189,fg73r394,fg73r395,fg73r94,fg73r396],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[fg73r397,fg73r104,fg73r6,fg73r115,fg73r93,fg73r398,fg73r287,fg73r34,fg73r399,fg73r400],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[fg73r401,fg73r104,fg73r398,fg73r93,fg73r402,fg73r287,fg73r400,fg73r34,fg73r115,fg73r403],[6,-6,2,6,16,2,1,12,14,6]⟩,⟨[fg73r365,fg73r55,fg73r404,fg73r405,fg73r44,fg73r194,fg73r406,fg73r407,fg73r172,fg73r408],[8,56,24,20,8,8,4,-4,24,-1]⟩,⟨[fg73r43,fg73r303,fg73r93,fg73r409,fg73r189,fg73r51,fg73r48,fg73r410,fg73r411,fg73r305],[-6,2,14,6,2,16,12,6,6,1]⟩,⟨[fg73r365,fg73r55,fg73r412,fg73r392,fg73r413,fg73r107,fg73r44,fg73r414,fg73r90,fg73r415],[2,14,-6,10,6,6,2,10,12,1]⟩,⟨[fg73r139,fg73r175,fg73r416,fg73r417,fg73r61,fg73r418,fg73r115,fg73r419,fg73r52,fg73r420],[8,-6,10,2,4,8,4,8,12,1]⟩,⟨[fg73r421,fg73r104,fg73r115,fg73r101,fg73r189,fg73r422,fg73r423,fg73r34,fg73r6,fg73r424],[10,-6,14,6,2,6,2,12,10,1]⟩,⟨[fg73r43,fg73r303,fg73r409,fg73r189,fg73r51,fg73r48,fg73r411,fg73r410,fg73r93,fg73r305],[-6,2,6,2,16,12,6,6,14,1]⟩,⟨[fg73r55,fg73r6,fg73r425,fg73r426,fg73r93,fg73r427,fg73r428,fg73r429,fg73r430],[5,6,1,2,2,3,6,-3,1]⟩,⟨[fg73r92,fg73r431,fg73r432,fg73r287,fg73r433,fg73r94,fg73r62,fg73r434,fg73r435,fg73r436],[6,-6,2,2,6,14,12,6,16,1]⟩,⟨[fg73r4,fg73r437,fg73r332,fg73r438,fg73r307,fg73r439,fg73r440,fg73r189,fg73r441,fg73r442],[1,4,3,1,4,2,4,3,1,-1]⟩,⟨[fg73r92,fg73r431,fg73r443,fg73r444,fg73r445,fg73r218,fg73r446,fg73r440,fg73r94,fg73r447],[3,4,2,1,1,4,1,4,3,-1]⟩,⟨[fg73r55,fg73r448,fg73r449,fg73r450,fg73r451,fg73r452,fg73r453,fg73r454,fg73r455,fg73r456],[3,4,1,2,4,1,4,1,3,-1]⟩,⟨[fg73r43,fg73r457,fg73r115,fg73r458,fg73r205,fg73r459,fg73r460,fg73r461,fg73r462,fg73r463],[4,4,3,1,4,1,1,3,2,-1]⟩,⟨[fg73r92,fg73r94,fg73r215,fg73r294,fg73r464,fg73r465,fg73r466,fg73r467,fg73r468,fg73r469],[3,3,2,1,4,4,1,4,1,1]⟩,⟨[fg73r55,fg73r175,fg73r470,fg73r471,fg73r333,fg73r189,fg73r472,fg73r473,fg73r30,fg73r474],[14,2,2,8,4,2,6,6,2,-1]⟩,⟨[fg73r43,fg73r303,fg73r392,fg73r475,fg73r189,fg73r476,fg73r48,fg73r93,fg73r477],[-3,2,7,1,2,3,6,5,1]⟩,⟨[fg73r87,fg73r478,fg73r479,fg73r480,fg73r481,fg73r93,fg73r44,fg73r301,fg73r155,fg73r6],[10,2,-6,6,1,2,14,12,6,10]⟩,⟨[fg73r55,fg73r482,fg73r317,fg73r483,fg73r451,fg73r484,fg73r485,fg73r440,fg73r486,fg73r487],[3,2,1,4,4,3,1,4,1,-1]⟩,⟨[fg73r69,fg73r488,fg73r137,fg73r172,fg73r189,fg73r489,fg73r419,fg73r287,fg73r490,fg73r491],[12,1,10,6,6,2,2,8,6,10]⟩,⟨[fg73r69,fg73r488,fg73r101,fg73r115,fg73r189,fg73r492,fg73r493,fg73r494,fg73r495,fg73r496],[12,1,6,14,2,10,6,2,6,10]⟩,⟨[fg73r69,fg73r488,fg73r101,fg73r497,fg73r287,fg73r493,fg73r115,fg73r498,fg73r499,fg73r500],[12,1,6,2,2,6,14,6,16,6]⟩,⟨[fg73r501,fg73r104,fg73r6,fg73r115,fg73r93,fg73r398,fg73r287,fg73r502,fg73r399,fg73r503],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[fg73r69,fg73r94,fg73r504,fg73r61,fg73r505,fg73r506,fg73r507,fg73r508,fg73r287,fg73r509],[12,14,-6,6,1,2,6,16,2,6]⟩,⟨[fg73r55,fg73r6,fg73r510,fg73r386,fg73r250,fg73r61,fg73r511,fg73r369,fg73r512,fg73r513],[14,10,2,6,6,2,-6,12,10,1]⟩,⟨[fg73r139,fg73r175,fg73r514,fg73r115,fg73r287,fg73r515,fg73r165,fg73r516,fg73r517],[7,-3,2,5,2,3,6,1,1]⟩,⟨[fg73r95,fg73r148,fg73r518,fg73r94,fg73r151,fg73r44,fg73r406,fg73r519,fg73r520,fg73r224],[6,2,10,14,1,2,6,12,-6,10]⟩,⟨[fg73r95,fg73r94,fg73r148,fg73r117,fg73r189,fg73r521,fg73r44,fg73r369,fg73r522,fg73r523],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[fg73r43,fg73r162,fg73r115,fg73r39,fg73r160,fg73r524,fg73r287,fg73r137,fg73r399,fg73r525],[-6,10,14,6,12,2,2,10,6,1]⟩,⟨[fg73r55,fg73r175,fg73r526,fg73r165,fg73r61,fg73r527,fg73r528,fg73r529,fg73r287,fg73r530],[14,-6,6,12,6,2,16,6,2,1]⟩]
private theorem fg73k8:WidePrice73.allOkay73 9 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r365,fg73r531,fg73r532,fg73r533,fg73r480,fg73r492,fg73r107,fg73r55,fg73r44,fg73r534],[2,12,10,-6,6,10,6,14,2,1]⟩]
private theorem fg73k9:WidePrice73.allOkay73 9 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r535,fg73r536,fg73r537,fg73r538,fg73r419,fg73r115,fg73r539,fg73r540],[1,-119084,192256,77056,6590,77056,7963,5452]⟩,⟨[fg73r535,fg73r115,fg73r419,fg73r537,fg73r538,fg73r541,fg73r542,fg73r543],[1,77056,6590,192256,77056,7963,5452,-29771]⟩,⟨[fg73r535,fg73r115,fg73r419,fg73r537,fg73r538,fg73r541,fg73r544,fg73r545],[1,77056,6590,192256,77056,7963,5452,-29771]⟩,⟨[fg73r535,fg73r115,fg73r419,fg73r537,fg73r538,fg73r541,fg73r546,fg73r547],[1,77056,6590,192256,77056,7963,5452,29771]⟩,⟨[fg73r535,fg73r548,fg73r549,fg73r419,fg73r55,fg73r550,fg73r551,fg73r541,fg73r552,fg73r553,fg73r554],[3,807936,231168,19770,576768,384512,192256,23889,16356,38912,63603]⟩,⟨[fg73r555,fg73r536,fg73r537,fg73r538,fg73r419,fg73r115,fg73r539,fg73r540],[1,-645485036,1042786304,422641152,28936558,422641152,42053003,29829564]⟩,⟨[fg73r555,fg73r115,fg73r419,fg73r537,fg73r538,fg73r556,fg73r557,fg73r558],[1,422641152,28936558,1042786304,422641152,42053003,29829564,-161371259]⟩,⟨[fg73r555,fg73r115,fg73r419,fg73r537,fg73r538,fg73r556,fg73r559,fg73r560],[1,422641152,28936558,1042786304,422641152,42053003,29829564,-161371259]⟩,⟨[fg73r555,fg73r115,fg73r419,fg73r537,fg73r538,fg73r556,fg73r561,fg73r562],[1,422641152,28936558,1042786304,422641152,42053003,29829564,161371259]⟩,⟨[fg73r555,fg73r548,fg73r549,fg73r419,fg73r55,fg73r550,fg73r551,fg73r556,fg73r552,fg73r553,fg73r563],[3,4396282368,1267923456,86809674,3128358912,2085572608,1042786304,126159009,89488692,225137152,346490739]⟩]
private theorem fg73k10:WidePrice73.allOkay73 11 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r564,fg73r55,fg73r565,fg73r566,fg73r224,fg73r567,fg73r419,fg73r94,fg73r551,fg73r568,fg73r569,fg73r570,fg73r571],[1,422828,84804,507632,238320,7748,6590,7748,77056,7963,5452,91956,88688]⟩,⟨[fg73r564,fg73r567,fg73r543,fg73r55,fg73r419,fg73r94,fg73r566,fg73r565,fg73r553,fg73r568,fg73r572,fg73r189,fg73r571],[3,192256,6815,192256,19770,192256,615680,423424,231168,23889,16356,192256,604088]⟩,⟨[fg73r564,fg73r573,fg73r543,fg73r567,fg73r566,fg73r574,fg73r575,fg73r94,fg73r55,fg73r189,fg73r568,fg73r572,fg73r172],[3,19770,6815,192256,846848,423424,222990,192256,846848,384512,23889,16356,231168]⟩,⟨[fg73r564,fg73r567,fg73r566,fg73r576,fg73r577,fg73r94,fg73r189,fg73r55,fg73r419,fg73r540,fg73r578,fg73r117,fg73r579],[3,192256,846848,180664,242760,192256,141752,846848,19770,23889,16356,231168,42253]⟩,⟨[fg73r564,fg73r580,fg73r566,fg73r224,fg73r576,fg73r577,fg73r573,fg73r55,fg73r553,fg73r568,fg73r578,fg73r547],[1,192256,461568,189530,2726,74330,6590,653824,77056,7963,5452,46127]⟩,⟨[fg73r564,fg73r580,fg73r566,fg73r224,fg73r576,fg73r577,fg73r573,fg73r553,fg73r55,fg73r568,fg73r581,fg73r582],[1,192256,461568,189530,2726,74330,6590,77056,653824,7963,5452,29771]⟩,⟨[fg73r564,fg73r580,fg73r566,fg73r224,fg73r576,fg73r577,fg73r553,fg73r573,fg73r55,fg73r568,fg73r572,fg73r583],[1,192256,461568,189530,2726,74330,77056,6590,653824,7963,5452,29771]⟩,⟨[fg73r564,fg73r584,fg73r93,fg73r94,fg73r585,fg73r566,fg73r575,fg73r55,fg73r567,fg73r586,fg73r573,fg73r587,fg73r588],[3,38912,268928,192256,115584,846848,222990,731264,192256,27260,19770,23889,16356]⟩,⟨[fg73r564,fg73r172,fg73r589,fg73r590,fg73r575,fg73r573,fg73r567,fg73r44,fg73r94,fg73r568,fg73r591,fg73r566,fg73r592],[1,77056,615680,346368,74330,6590,269312,1154304,269312,7963,5452,615680,-49035]⟩,⟨[fg73r564,fg73r590,fg73r23,fg73r55,fg73r575,fg73r573,fg73r593,fg73r172,fg73r568,fg73r591,fg73r189,fg73r592],[1,77056,538624,192256,74330,6590,192256,77056,7963,5452,346368,18293]⟩,⟨[fg73r564,fg73r594,fg73r23,fg73r575,fg73r94,fg73r573,fg73r182,fg73r567,fg73r172,fg73r568,fg73r595,fg73r596],[3,807936,846848,222990,192256,19770,423424,192256,231168,23889,16356,6815]⟩,⟨[fg73r564,fg73r189,fg73r55,fg73r182,fg73r172,fg73r575,fg73r23,fg73r573,fg73r597,fg73r568,fg73r595,fg73r596],[1,269312,192256,77056,77056,74330,538624,6590,192256,7963,5452,18293]⟩,⟨[fg73r564,fg73r598,fg73r567,fg73r553,fg73r575,fg73r573,fg73r189,fg73r94,fg73r599,fg73r568,fg73r595,fg73r596],[3,423424,192256,846848,222990,19770,807936,192256,615680,23889,16356,6815]⟩,⟨[fg73r564,fg73r573,fg73r553,fg73r600,fg73r575,fg73r566,fg73r601,fg73r55,fg73r189,fg73r540,fg73r581,fg73r602],[5,32950,385280,192256,1140674,2307840,577536,2307840,768,39815,27260,-148855]⟩,⟨[fg73r564,fg73r603,fg73r55,fg73r189,fg73r602,fg73r573,fg73r575,fg73r23,fg73r604,fg73r172,fg73r540,fg73r581],[1,77056,192256,346368,18293,6590,74330,538624,192256,77056,7963,5452]⟩,⟨[fg73r564,fg73r601,fg73r573,fg73r600,fg73r55,fg73r575,fg73r566,fg73r23,fg73r117,fg73r540,fg73r581,fg73r602],[5,577536,32950,192256,2308608,1140674,2308608,384512,385280,39815,27260,-148855]⟩,⟨[fg73r564,fg73r573,fg73r553,fg73r600,fg73r575,fg73r566,fg73r601,fg73r55,fg73r189,fg73r568,fg73r605,fg73r583],[5,32950,385280,192256,1140674,2307840,577536,2307840,768,39815,27260,148855]⟩,⟨[fg73r564,fg73r606,fg73r189,fg73r607,fg73r573,fg73r575,fg73r23,fg73r603,fg73r172,fg73r568,fg73r605,fg73r55],[1,192256,346368,18293,6590,74330,538624,77056,77056,7963,5452,192256]⟩,⟨[fg73r564,fg73r601,fg73r573,fg73r600,fg73r55,fg73r575,fg73r566,fg73r23,fg73r117,fg73r568,fg73r605,fg73r583],[5,577536,32950,192256,2308608,1140674,2308608,384512,385280,39815,27260,148855]⟩,⟨[fg73r608,fg73r536,fg73r537,fg73r538,fg73r419,fg73r115,fg73r539,fg73r540,fg73r609],[1,-479792,773120,304128,24290,304128,30422,1349,21707]⟩,⟨[fg73r608,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r612,fg73r613],[1,304128,24290,773120,304128,30422,1349,21707,-119948]⟩,⟨[fg73r608,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r614,fg73r615],[1,304128,24290,773120,304128,30422,1349,21707,-119948]⟩,⟨[fg73r608,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r616,fg73r617],[1,304128,24290,773120,304128,30422,1349,21707,119948]⟩,⟨[fg73r608,fg73r548,fg73r549,fg73r419,fg73r55,fg73r550,fg73r551,fg73r610,fg73r611,fg73r618,fg73r553,fg73r619],[3,3231744,912384,72870,2319360,1546240,773120,91266,4047,65121,139264,252729]⟩,⟨[fg73r620,fg73r536,fg73r537,fg73r538,fg73r419,fg73r115,fg73r539,fg73r540,fg73r609],[1,-953496,1546240,617984,49390,617984,60996,1207,43741]⟩,⟨[fg73r620,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r612,fg73r613],[1,617984,49390,1546240,617984,60996,1207,43741,-238374]⟩,⟨[fg73r620,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r614,fg73r615],[1,617984,49390,1546240,617984,60996,1207,43741,-238374]⟩,⟨[fg73r620,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r616,fg73r617],[1,617984,49390,1546240,617984,60996,1207,43741,238374]⟩,⟨[fg73r620,fg73r548,fg73r549,fg73r419,fg73r55,fg73r550,fg73r551,fg73r610,fg73r611,fg73r618,fg73r553,fg73r619],[3,6492672,1853952,148170,4638720,3092480,1546240,182988,3621,131223,307712,514377]⟩,⟨[fg73r621,fg73r536,fg73r537,fg73r538,fg73r419,fg73r115,fg73r539,fg73r540,fg73r609],[1,-92387985840,149575262208,60361495552,4073727925,60361495552,5909514496,117893546,4237923718]⟩,⟨[fg73r621,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r612,fg73r613],[1,60361495552,4073727925,149575262208,60361495552,5909514496,117893546,4237923718,-23096996460]⟩,⟨[fg73r621,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r614,fg73r615],[1,60361495552,4073727925,149575262208,60361495552,5909514496,117893546,4237923718,-23096996460]⟩]
private theorem fg73k11:WidePrice73.allOkay73 12 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r621,fg73r115,fg73r419,fg73r537,fg73r538,fg73r610,fg73r611,fg73r616,fg73r617],[1,60361495552,4073727925,149575262208,60361495552,5909514496,117893546,4237923718,23096996460]⟩,⟨[fg73r621,fg73r548,fg73r549,fg73r419,fg73r55,fg73r550,fg73r551,fg73r610,fg73r611,fg73r618,fg73r553,fg73r619],[1,209936757760,60361495552,4073727925,149575262208,99716841472,49858420736,5909514496,117893546,4237923718,10503074816,16673421826]⟩,⟨[fg73r622,fg73r55,fg73r565,fg73r566,fg73r570,fg73r567,fg73r419,fg73r94,fg73r623,fg73r553,fg73r624,fg73r625,fg73r626],[1,1888840108,461987652,407117312,924746804,39346500,28936558,39346500,1943710448,422641152,42053003,29829564,487297216]⟩,⟨[fg73r622,fg73r567,fg73r558,fg73r623,fg73r55,fg73r419,fg73r94,fg73r566,fg73r565,fg73r553,fg73r624,fg73r627,fg73r626],[3,1042786304,37279375,2132144128,1042786304,86809674,1042786304,1221351936,2310709760,1267923456,126159009,89488692,3311385256]⟩,⟨[fg73r622,fg73r628,fg73r558,fg73r55,fg73r189,fg73r629,fg73r172,fg73r23,fg73r624,fg73r627,fg73r630,fg73r631],[1,28936558,99325317,1042786304,829758464,407741530,422641152,2930854912,42053003,29829564,1042786304,422641152]⟩,⟨[fg73r622,fg73r628,fg73r117,fg73r23,fg73r629,fg73r94,fg73r558,fg73r189,fg73r624,fg73r627,fg73r567,fg73r632],[3,86809674,1267923456,4621419520,1223224590,1042786304,37279375,1221351936,126159009,89488692,1042786304,2310709760]⟩,⟨[fg73r622,fg73r628,fg73r558,fg73r55,fg73r224,fg73r566,fg73r632,fg73r629,fg73r633,fg73r553,fg73r624,fg73r627],[1,28936558,99325317,3551000064,2101096448,2508213760,422641152,407741530,1042786304,422641152,42053003,29829564]⟩,⟨[fg73r622,fg73r567,fg73r566,fg73r224,fg73r634,fg73r577,fg73r94,fg73r628,fg73r55,fg73r553,fg73r540,fg73r635,fg73r636],[3,1042786304,3353496064,1044658958,1087485170,1223224590,1042786304,86809674,3353496064,1267923456,126159009,89488692,231186701]⟩,⟨[fg73r622,fg73r580,fg73r566,fg73r224,fg73r634,fg73r577,fg73r628,fg73r55,fg73r553,fg73r624,fg73r635,fg73r562],[1,1042786304,2508213760,2086196826,14899622,407741530,28936558,3551000064,422641152,42053003,29829564,250859951]⟩,⟨[fg73r622,fg73r580,fg73r566,fg73r224,fg73r634,fg73r577,fg73r628,fg73r553,fg73r55,fg73r624,fg73r637,fg73r638],[1,1042786304,2508213760,2086196826,14899622,407741530,28936558,422641152,3551000064,42053003,29829564,161371259]⟩,⟨[fg73r622,fg73r580,fg73r566,fg73r224,fg73r634,fg73r577,fg73r553,fg73r628,fg73r55,fg73r624,fg73r627,fg73r639],[1,1042786304,2508213760,2086196826,14899622,407741530,422641152,28936558,3551000064,42053003,29829564,161371259]⟩,⟨[fg73r622,fg73r566,fg73r640,fg73r189,fg73r23,fg73r629,fg73r586,fg73r585,fg73r628,fg73r641,fg73r93,fg73r642],[3,633961728,521393152,587390208,8158603008,1223224590,149117500,633961728,86809674,126159009,1155354880,89488692]⟩,⟨[fg73r622,fg73r567,fg73r586,fg73r553,fg73r629,fg73r94,fg73r55,fg73r566,fg73r158,fg73r628,fg73r641,fg73r643,fg73r642],[3,1042786304,149117500,1267923456,1223224590,1042786304,1221351936,1221351936,-2489275392,86809674,126159009,2310709760,89488692]⟩,⟨[fg73r622,fg73r172,fg73r21,fg73r628,fg73r566,fg73r629,fg73r644,fg73r623,fg73r624,fg73r645,fg73r646,fg73r647],[1,422641152,3973641216,28936558,407117312,407741530,422641152,2523737600,42053003,29829564,1042786304,99325317]⟩,⟨[fg73r622,fg73r189,fg73r648,fg73r172,fg73r647,fg73r629,fg73r94,fg73r23,fg73r624,fg73r645,fg73r567,fg73r628],[3,3532061696,2310709760,1267923456,37279375,1223224590,1042786304,4621419520,126159009,89488692,1042786304,86809674]⟩,⟨[fg73r622,fg73r44,fg73r567,fg73r566,fg73r629,fg73r94,fg73r649,fg73r628,fg73r650,fg73r172,fg73r624,fg73r651,fg73r652],[1,2580265472,936272384,1766030848,407741530,936272384,1766030848,28936558,1358913536,422641152,42053003,29829564,-134742779]⟩,⟨[fg73r622,fg73r567,fg73r653,fg73r629,fg73r94,fg73r23,fg73r628,fg73r654,fg73r172,fg73r624,fg73r651,fg73r652],[3,1042786304,3532061696,1223224590,1042786304,4621419520,86809674,1221351936,1267923456,126159009,89488692,37279375]⟩,⟨[fg73r622,fg73r655,fg73r23,fg73r172,fg73r629,fg73r189,fg73r94,fg73r628,fg73r624,fg73r651,fg73r567,fg73r652],[3,2310709760,4621419520,1267923456,1223224590,3532061696,1042786304,86809674,126159009,89488692,1042786304,37279375]⟩,⟨[fg73r622,fg73r628,fg73r656,fg73r600,fg73r657,fg73r629,fg73r117,fg73r540,fg73r637,fg73r23,fg73r658],[5,144682790,4121159168,1042786304,7277151232,6209852866,2113205760,210265015,149147820,14654274560,-806856295]⟩,⟨[fg73r622,fg73r659,fg73r189,fg73r658,fg73r628,fg73r629,fg73r23,fg73r660,fg73r172,fg73r540,fg73r637,fg73r55],[1,1042786304,829758464,99325317,28936558,407741530,2930854912,422641152,422641152,42053003,29829564,1042786304]⟩,⟨[fg73r622,fg73r661,fg73r628,fg73r23,fg73r600,fg73r629,fg73r55,fg73r566,fg73r117,fg73r540,fg73r637,fg73r658],[5,3155992064,144682790,7377123328,1042786304,6209852866,7277151232,7277151232,2113205760,210265015,149147820,-806856295]⟩,⟨[fg73r622,fg73r628,fg73r656,fg73r600,fg73r657,fg73r629,fg73r117,fg73r624,fg73r662,fg73r23,fg73r639],[5,144682790,4121159168,1042786304,7277151232,6209852866,2113205760,210265015,149147820,14654274560,806856295]⟩,⟨[fg73r622,fg73r663,fg73r189,fg73r664,fg73r628,fg73r629,fg73r23,fg73r660,fg73r172,fg73r624,fg73r662,fg73r55],[1,1042786304,829758464,99325317,28936558,407741530,2930854912,422641152,422641152,42053003,29829564,1042786304]⟩,⟨[fg73r622,fg73r661,fg73r628,fg73r23,fg73r600,fg73r629,fg73r55,fg73r117,fg73r566,fg73r624,fg73r662,fg73r639],[5,3155992064,144682790,7377123328,1042786304,6209852866,7277151232,2113205760,7277151232,210265015,149147820,806856295]⟩,⟨[fg73r665,fg73r567,fg73r419,fg73r14,fg73r44,fg73r538,fg73r666,fg73r536,fg73r540,fg73r609,fg73r548,fg73r667],[3,107527772848230400,8097615484273473,215055545696460800,215055545696460800,236865424151526400,172196598499878400,15378658845223400,12984287650369950,9076222129601700,215055545696460800,236865424151526400]⟩,⟨[fg73r665,fg73r536,fg73r548,fg73r584,fg73r538,fg73r419,fg73r14,fg73r567,fg73r115,fg73r540,fg73r609,fg73r668],[3,15378658845223400,215055545696460800,107527772848230400,129337651303296000,8097615484273473,215055545696460800,107527772848230400,258675302606592000,12984287650369950,9076222129601700,64668825651648000]⟩,⟨[fg73r665,fg73r623,fg73r584,fg73r419,fg73r567,fg73r44,fg73r536,fg73r669,fg73r540,fg73r609,fg73r670],[1,215055545696460800,150640323282662400,2699205161424491,107527772848230400,343885990524057600,-66558962283745800,21556275217216000,4328095883456650,3025407376533900,215055545696460800]⟩,⟨[fg73r665,fg73r536,fg73r23,fg73r538,fg73r419,fg73r14,fg73r202,fg73r671,fg73r539,fg73r584,fg73r540,fg73r609],[1,40968810564484600,258168096130892800,21556275217216000,2699205161424491,107527772848230400,107527772848230400,107527772848230400,21556275217216000,129084048065446400,4328095883456650,3025407376533900]⟩,⟨[fg73r665,fg73r671,fg73r672,fg73r536,fg73r419,fg73r14,fg73r23,fg73r673,fg73r669,fg73r540,fg73r609],[1,107527772848230400,150640323282662400,40968810564484600,2699205161424491,107527772848230400,301280646565324800,43112550434432000,21556275217216000,4328095883456650,3025407376533900]⟩,⟨[fg73r665,fg73r548,fg73r93,fg73r419,fg73r14,fg73r537,fg73r623,fg73r669,fg73r624,fg73r637,fg73r44,fg73r558],[1,43112550434432000,43112550434432000,2699205161424491,107527772848230400,107527772848230400,64415222413798400,21556275217216000,4328095883456650,3025407376533900,21302671979366400,-16639740570936450]⟩,⟨[fg73r665,fg73r548,fg73r93,fg73r419,fg73r14,fg73r537,fg73r623,fg73r669,fg73r624,fg73r662,fg73r44,fg73r560],[1,43112550434432000,43112550434432000,2699205161424491,107527772848230400,107527772848230400,64415222413798400,21556275217216000,4328095883456650,3025407376533900,21302671979366400,-16639740570936450]⟩,⟨[fg73r665,fg73r548,fg73r93,fg73r419,fg73r14,fg73r537,fg73r623,fg73r669,fg73r624,fg73r627,fg73r44,fg73r562],[1,43112550434432000,43112550434432000,2699205161424491,107527772848230400,107527772848230400,64415222413798400,21556275217216000,4328095883456650,3025407376533900,21302671979366400,16639740570936450]⟩]
private theorem fg73k12:WidePrice73.allOkay73 12 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r665,fg73r44,fg73r548,fg73r549,fg73r419,fg73r14,fg73r550,fg73r669,fg73r624,fg73r618,fg73r563],[1,64415222413798400,150640323282662400,43112550434432000,2699205161424491,107527772848230400,107527772848230400,21556275217216000,4328095883456650,3025407376533900,11944118120127450]⟩]
private theorem fg73k13:WidePrice73.allOkay73 12 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r564,fg73r674,fg73r675,fg73r566,fg73r567,fg73r676,fg73r419,fg73r94,fg73r189,fg73r55,fg73r677,fg73r568,fg73r569,fg73r571],[15,447,1270272,2155264,1384704,884992,98850,1384704,1884416,884992,385280,119445,81780,1326744]⟩,⟨[fg73r564,fg73r571,fg73r543,fg73r46,fg73r623,fg73r567,fg73r419,fg73r94,fg73r677,fg73r675,fg73r115,fg73r568,fg73r572,fg73r678],[5,442248,81929,1346560,423424,461568,32950,461568,423424,423424,884992,39815,27260,1346560]⟩,⟨[fg73r564,fg73r571,fg73r543,fg73r566,fg73r679,fg73r567,fg73r419,fg73r94,fg73r189,fg73r675,fg73r553,fg73r568,fg73r572,fg73r599],[5,442248,81929,423424,423424,461568,32950,461568,923136,423424,423424,39815,27260,38144]⟩,⟨[fg73r564,fg73r55,fg73r543,fg73r680,fg73r676,fg73r675,fg73r566,fg73r94,fg73r567,fg73r189,fg73r677,fg73r568,fg73r572,fg73r681],[15,884992,245787,-98850,884992,1270272,2155264,1384704,1384704,1884416,385280,119445,81780,-1425594]⟩,⟨[fg73r564,fg73r682,fg73r189,fg73r567,fg73r676,fg73r675,fg73r543,fg73r94,fg73r566,fg73r55,fg73r677,fg73r568,fg73r572,fg73r683],[15,32950,1884416,1384704,884992,1270272,245787,1384704,2155264,884992,385280,119445,81780,-1392644]⟩,⟨[fg73r564,fg73r543,fg73r189,fg73r567,fg73r676,fg73r684,fg73r675,fg73r94,fg73r566,fg73r55,fg73r677,fg73r568,fg73r572,fg73r685],[15,245787,1884416,1384704,884992,98850,1270272,1384704,2155264,884992,385280,119445,81780,1326744]⟩,⟨[fg73r564,fg73r567,fg73r586,fg73r55,fg73r686,fg73r419,fg73r94,fg73r566,fg73r553,fg73r687,fg73r688,fg73r689,fg73r189,fg73r571],[3,192256,27260,192256,211712,19770,192256,615680,231168,187823,16356,23889,192256,604088]⟩,⟨[fg73r564,fg73r567,fg73r586,fg73r55,fg73r686,fg73r419,fg73r94,fg73r566,fg73r553,fg73r690,fg73r691,fg73r571,fg73r189,fg73r692],[3,192256,27260,192256,211712,19770,192256,615680,231168,16356,211712,604088,192256,23889]⟩,⟨[fg73r564,fg73r567,fg73r586,fg73r55,fg73r693,fg73r419,fg73r94,fg73r566,fg73r553,fg73r571,fg73r686,fg73r689,fg73r189,fg73r588],[3,192256,27260,192256,187823,19770,192256,615680,231168,604088,211712,23889,192256,16356]⟩,⟨[fg73r564,fg73r567,fg73r586,fg73r55,fg73r686,fg73r566,fg73r94,fg73r189,fg73r573,fg73r694,fg73r695,fg73r689,fg73r93,fg73r696],[3,192256,27260,469766,72957,846848,192256,192256,19770,16356,231168,23889,46342,68838]⟩,⟨[fg73r564,fg73r697,fg73r677,fg73r115,fg73r566,fg73r567,fg73r419,fg73r94,fg73r44,fg73r571,fg73r698,fg73r540,fg73r699,fg73r545],[1,153856,115456,269312,269312,153856,6590,153856,461568,149992,-115456,7963,5452,47157]⟩,⟨[fg73r564,fg73r698,fg73r700,fg73r677,fg73r224,fg73r419,fg73r94,fg73r701,fg73r571,fg73r702,fg73r115,fg73r568,fg73r591,fg73r592],[1,-394432,48064,346368,346368,6590,96128,442496,707944,663744,962048,7963,5452,104885]⟩,⟨[fg73r564,fg73r590,fg73r698,fg73r55,fg73r703,fg73r575,fg73r592,fg73r566,fg73r189,fg73r568,fg73r591,fg73r172,fg73r573],[1,461568,192256,730880,192256,458842,-29771,538624,192256,7963,5452,77056,6590]⟩,⟨[fg73r564,fg73r704,fg73r566,fg73r172,fg73r567,fg73r592,fg73r575,fg73r94,fg73r698,fg73r573,fg73r568,fg73r591,fg73r55,fg73r705],[1,124928,269312,77056,67328,3893,54874,67328,-9728,6590,7963,5452,259584,9728]⟩,⟨[fg73r564,fg73r571,fg73r567,fg73r698,fg73r679,fg73r553,fg73r419,fg73r94,fg73r592,fg73r189,fg73r566,fg73r599,fg73r568,fg73r591],[5,442248,461568,-423424,423424,423424,32950,461568,81929,923136,423424,38144,39815,27260]⟩,⟨[fg73r564,fg73r94,fg73r698,fg73r567,fg73r189,fg73r419,fg73r566,fg73r571,fg73r677,fg73r115,fg73r540,fg73r706,fg73r707],[5,461568,-423424,461568,923136,32950,423424,442248,423424,884992,39815,27260,81929]⟩,⟨[fg73r564,fg73r44,fg73r567,fg73r708,fg73r676,fg73r698,fg73r419,fg73r94,fg73r571,fg73r566,fg73r677,fg73r568,fg73r595,fg73r596],[3,1115392,461568,923136,730880,-807936,19770,461568,1373112,807936,77056,23889,16356,141471]⟩,⟨[fg73r564,fg73r566,fg73r698,fg73r55,fg73r567,fg73r709,fg73r419,fg73r158,fg73r94,fg73r571,fg73r172,fg73r568,fg73r595,fg73r596],[5,1346560,-423424,923136,461568,-423424,32950,-499712,461568,442248,385280,39815,27260,81929]⟩,⟨[fg73r564,fg73r698,fg73r567,fg73r679,fg73r44,fg73r419,fg73r710,fg73r566,fg73r571,fg73r94,fg73r117,fg73r568,fg73r595,fg73r596],[1,-269312,153856,269312,346112,6590,307712,269312,457704,153856,77056,7963,5452,47157]⟩,⟨[fg73r564,fg73r419,fg73r623,fg73r676,fg73r571,fg73r711,fg73r712,fg73r44,fg73r713,fg73r677,fg73r540,fg73r581,fg73r602],[15,98850,1387008,1001728,635544,2883840,462336,5228288,4502016,385280,119445,81780,-446565]⟩,⟨[fg73r564,fg73r714,fg73r573,fg73r698,fg73r566,fg73r603,fg73r575,fg73r712,fg73r44,fg73r172,fg73r540,fg73r581,fg73r602],[1,615680,6590,807936,615680,77056,612954,269312,77056,77056,7963,5452,-183691]⟩,⟨[fg73r564,fg73r23,fg73r573,fg73r679,fg73r566,fg73r715,fg73r419,fg73r698,fg73r712,fg73r117,fg73r540,fg73r581,fg73r602],[1,384704,3864,153920,153920,230784,2726,192256,115392,77056,7963,5452,-29771]⟩,⟨[fg73r564,fg73r677,fg73r623,fg73r716,fg73r712,fg73r419,fg73r571,fg73r224,fg73r115,fg73r540,fg73r581,fg73r713,fg73r602],[3,1384704,231168,576768,269312,19770,834488,1460992,3922944,23889,16356,1961472,-89313]⟩,⟨[fg73r564,fg73r698,fg73r711,fg73r158,fg73r55,fg73r575,fg73r566,fg73r573,fg73r553,fg73r540,fg73r581,fg73r709,fg73r602],[1,38400,153856,-423168,307712,151130,269312,6590,77056,7963,5452,38400,-29771]⟩,⟨[fg73r564,fg73r419,fg73r623,fg73r676,fg73r571,fg73r711,fg73r713,fg73r712,fg73r44,fg73r677,fg73r568,fg73r605,fg73r583],[15,98850,1387008,1001728,635544,2883840,4502016,462336,5228288,385280,119445,81780,446565]⟩,⟨[fg73r564,fg73r717,fg73r573,fg73r698,fg73r566,fg73r603,fg73r575,fg73r712,fg73r44,fg73r172,fg73r568,fg73r605,fg73r583],[1,615680,6590,807936,615680,77056,612954,269312,77056,77056,7963,5452,183691]⟩,⟨[fg73r564,fg73r23,fg73r573,fg73r679,fg73r566,fg73r715,fg73r419,fg73r698,fg73r712,fg73r117,fg73r568,fg73r605,fg73r583],[1,384704,3864,153920,153920,230784,2726,192256,115392,77056,7963,5452,29771]⟩,⟨[fg73r564,fg73r712,fg73r623,fg73r716,fg73r677,fg73r419,fg73r571,fg73r224,fg73r115,fg73r568,fg73r605,fg73r713,fg73r583],[3,269312,231168,576768,1384704,19770,834488,1460992,3922944,23889,16356,1961472,89313]⟩,⟨[fg73r564,fg73r566,fg73r711,fg73r573,fg73r158,fg73r575,fg73r55,fg73r698,fg73r553,fg73r568,fg73r605,fg73r709,fg73r583],[1,269312,153856,6590,-423168,151130,307712,38400,77056,7963,5452,38400,29771]⟩,⟨[fg73r564,fg73r718,fg73r698,fg73r712,fg73r55,fg73r566,fg73r575,fg73r573,fg73r711,fg73r677,fg73r568,fg73r572,fg73r553],[1,29771,149504,55552,307712,324864,151130,6590,42752,17152,7963,5452,25600]⟩,⟨[fg73r564,fg73r55,fg73r698,fg73r189,fg73r680,fg73r676,fg73r719,fg73r94,fg73r566,fg73r567,fg73r677,fg73r568,fg73r706,fg73r681],[15,884992,-1270272,1884416,-98850,884992,245787,1384704,2155264,1384704,385280,119445,81780,-1425594]⟩,⟨[fg73r564,fg73r567,fg73r677,fg73r680,fg73r698,fg73r189,fg73r94,fg73r681,fg73r566,fg73r115,fg73r540,fg73r706,fg73r720],[5,461568,423424,-32950,-423424,923136,461568,-475198,423424,884992,39815,27260,81929]⟩]
private theorem fg73k14:WidePrice73.allOkay73 13 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r564,fg73r721,fg73r55,fg73r712,fg73r680,fg73r566,fg73r698,fg73r681,fg73r711,fg73r677,fg73r568,fg73r706,fg73r553],[1,29771,307712,55552,-6590,324864,149504,151130,42752,17152,7963,5452,25600]⟩,⟨[fg73r564,fg73r55,fg73r682,fg73r189,fg73r722,fg73r676,fg73r698,fg73r94,fg73r566,fg73r567,fg73r677,fg73r568,fg73r706,fg73r683],[15,884992,32950,1884416,245787,884992,-1270272,1384704,2155264,1384704,385280,119445,81780,-1392644]⟩,⟨[fg73r564,fg73r682,fg73r55,fg73r677,fg73r189,fg73r698,fg73r711,fg73r94,fg73r566,fg73r676,fg73r567,fg73r540,fg73r706,fg73r683],[3,6590,45912,77056,639056,-122968,163858,178626,168880,45912,178626,23889,16356,-16356]⟩,⟨[fg73r564,fg73r723,fg73r683,fg73r55,fg73r712,fg73r698,fg73r566,fg73r573,fg73r711,fg73r677,fg73r568,fg73r706,fg73r553],[1,29771,151130,307712,55552,149504,324864,6590,42752,17152,7963,5452,25600]⟩,⟨[fg73r564,fg73r677,fg73r698,fg73r189,fg73r55,fg73r684,fg73r712,fg73r94,fg73r566,fg73r567,fg73r115,fg73r568,fg73r706,fg73r685],[3,204897,40890,193394,491574,19770,81929,178626,696471,178626,383523,23889,16356,3176]⟩,⟨[fg73r724,fg73r55,fg73r565,fg73r566,fg73r224,fg73r567,fg73r419,fg73r94,fg73r551,fg73r725,fg73r726,fg73r727,fg73r570,fg73r728],[1,1686148,336972,2023120,945872,32844,24290,32844,304128,30422,1349,21707,370460,352846]⟩,⟨[fg73r724,fg73r567,fg73r613,fg73r55,fg73r419,fg73r94,fg73r566,fg73r565,fg73r553,fg73r725,fg73r726,fg73r729,fg73r189,fg73r728],[3,773120,26716,773120,72870,773120,2458624,1685504,912384,91266,4047,65121,773120,2407714]⟩,⟨[fg73r724,fg73r594,fg73r730,fg73r567,fg73r731,fg73r94,fg73r23,fg73r172,fg73r725,fg73r609,fg73r729,fg73r613,fg73r190],[3,3231744,72870,773120,890424,773120,3371008,912384,91266,4047,65121,26716,1685504]⟩,⟨[fg73r724,fg73r730,fg73r613,fg73r23,fg73r55,fg73r566,fg73r190,fg73r731,fg73r732,fg73r172,fg73r725,fg73r609,fg73r729],[1,24290,73332,1077248,1850368,1077248,304128,296808,773120,304128,30422,1349,21707]⟩,⟨[fg73r724,fg73r730,fg73r613,fg73r189,fg73r733,fg73r731,fg73r94,fg73r553,fg73r567,fg73r725,fg73r609,fg73r729,fg73r599],[3,72870,26716,3231744,1685504,890424,773120,3371008,773120,91266,4047,65121,2458624]⟩,⟨[fg73r724,fg73r567,fg73r566,fg73r734,fg73r577,fg73r94,fg73r189,fg73r55,fg73r419,fg73r540,fg73r726,fg73r735,fg73r117,fg73r736],[3,773120,3371008,722210,963294,773120,582946,3371008,72870,91266,4047,65121,912384,168647]⟩,⟨[fg73r724,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r730,fg73r55,fg73r553,fg73r725,fg73r726,fg73r735,fg73r617],[1,773120,1850368,765800,7320,296808,24290,2623488,304128,30422,1349,21707,185069]⟩,⟨[fg73r724,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r730,fg73r553,fg73r55,fg73r725,fg73r726,fg73r737,fg73r738],[1,773120,1850368,765800,7320,296808,24290,304128,2623488,30422,1349,21707,119948]⟩,⟨[fg73r724,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r553,fg73r730,fg73r55,fg73r725,fg73r726,fg73r729,fg73r739],[1,773120,1850368,765800,7320,296808,304128,24290,2623488,30422,1349,21707,119948]⟩,⟨[fg73r724,fg73r584,fg73r93,fg73r94,fg73r585,fg73r566,fg73r731,fg73r55,fg73r567,fg73r586,fg73r740,fg73r730,fg73r741,fg73r742],[3,139264,1090048,773120,456192,3371008,890424,2914816,773120,106864,4047,72870,91266,65121]⟩,⟨[fg73r724,fg73r743,fg73r172,fg73r744,fg73r745,fg73r731,fg73r94,fg73r23,fg73r567,fg73r730,fg73r725,fg73r726,fg73r746],[3,3231744,912384,4917248,26716,890424,773120,3371008,773120,72870,91266,4047,65121]⟩,⟨[fg73r724,fg73r747,fg73r730,fg73r172,fg73r405,fg73r566,fg73r731,fg73r94,fg73r567,fg73r725,fg73r726,fg73r746,fg73r44,fg73r745],[1,1381376,24290,304128,2458624,2458624,296808,1077248,1077248,30422,1349,21707,4613120,-195980]⟩,⟨[fg73r724,fg73r189,fg73r747,fg73r745,fg73r55,fg73r731,fg73r23,fg73r172,fg73r730,fg73r725,fg73r726,fg73r746,fg73r748],[1,1381376,304128,73332,773120,296808,2154496,304128,24290,30422,1349,21707,773120]⟩,⟨[fg73r724,fg73r55,fg73r748,fg73r553,fg73r730,fg73r731,fg73r189,fg73r749,fg73r725,fg73r726,fg73r746,fg73r599,fg73r745],[1,773120,773120,2154496,24290,296808,1077248,304128,30422,1349,21707,1850368,73332]⟩,⟨[fg73r724,fg73r172,fg73r94,fg73r567,fg73r750,fg73r731,fg73r730,fg73r44,fg73r751,fg73r725,fg73r609,fg73r752,fg73r566,fg73r753],[1,304128,1077248,1077248,1381376,296808,24290,4613120,2458624,30422,1349,21707,2458624,-195980]⟩,⟨[fg73r724,fg73r750,fg73r730,fg73r731,fg73r23,fg73r754,fg73r172,fg73r55,fg73r725,fg73r609,fg73r752,fg73r189,fg73r753],[1,304128,24290,296808,2154496,773120,304128,773120,30422,1349,21707,1381376,73332]⟩,⟨[fg73r724,fg73r189,fg73r55,fg73r755,fg73r731,fg73r23,fg73r756,fg73r172,fg73r540,fg73r726,fg73r737,fg73r757,fg73r730],[1,1381376,773120,73332,296808,2154496,773120,304128,30422,1349,21707,304128,24290]⟩,⟨[fg73r724,fg73r189,fg73r55,fg73r755,fg73r758,fg73r553,fg73r756,fg73r731,fg73r599,fg73r540,fg73r726,fg73r737,fg73r730],[1,1077248,773120,73332,304128,2154496,773120,296808,1850368,30422,1349,21707,24290]⟩,⟨[fg73r759,fg73r55,fg73r565,fg73r566,fg73r570,fg73r567,fg73r419,fg73r94,fg73r623,fg73r553,fg73r725,fg73r726,fg73r727,fg73r728],[1,2753220,685836,617984,1342684,67852,49390,67852,2821072,617984,60996,1207,43741,730398]⟩,⟨[fg73r759,fg73r567,fg73r613,fg73r623,fg73r55,fg73r419,fg73r94,fg73r566,fg73r565,fg73r553,fg73r725,fg73r726,fg73r729,fg73r728],[3,1546240,57998,3092480,1546240,148170,1546240,1853952,3400192,1853952,182988,3621,131223,4876562]⟩,⟨[fg73r759,fg73r567,fg73r566,fg73r224,fg73r734,fg73r577,fg73r94,fg73r730,fg73r55,fg73r553,fg73r540,fg73r726,fg73r735,fg73r736],[3,1546240,4946432,1467940,1624540,1775652,1546240,148170,4946432,1853952,182988,3621,131223,335671]⟩,⟨[fg73r759,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r730,fg73r55,fg73r553,fg73r725,fg73r726,fg73r735,fg73r617],[1,1546240,3710464,3066380,26100,591884,49390,5256704,617984,60996,1207,43741,369597]⟩,⟨[fg73r759,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r730,fg73r553,fg73r55,fg73r725,fg73r726,fg73r737,fg73r738],[1,1546240,3710464,3066380,26100,591884,49390,617984,5256704,60996,1207,43741,238374]⟩,⟨[fg73r759,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r553,fg73r730,fg73r55,fg73r725,fg73r726,fg73r729,fg73r739],[1,1546240,3710464,3066380,26100,591884,617984,49390,5256704,60996,1207,43741,238374]⟩,⟨[fg73r759,fg73r585,fg73r586,fg73r94,fg73r643,fg73r566,fg73r731,fg73r55,fg73r567,fg73r740,fg73r730,fg73r741,fg73r742],[3,926976,231992,1546240,2473216,1853952,1775652,926976,1546240,3621,148170,182988,131223]⟩,⟨[fg73r759,fg73r44,fg73r567,fg73r760,fg73r731,fg73r94,fg73r761,fg73r730,fg73r566,fg73r172,fg73r725,fg73r726,fg73r746,fg73r745],[1,3863040,1391104,2627072,591884,1391104,2009088,49390,2627072,617984,60996,1207,43741,-199590]⟩,⟨[fg73r759,fg73r743,fg73r172,fg73r744,fg73r745,fg73r731,fg73r94,fg73r23,fg73r567,fg73r730,fg73r725,fg73r726,fg73r746],[3,1853952,1853952,5254144,57998,1775652,1546240,6800384,1546240,148170,182988,3621,131223]⟩]
private theorem fg73k15:WidePrice73.allOkay73 13 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r759,fg73r189,fg73r747,fg73r172,fg73r745,fg73r731,fg73r94,fg73r23,fg73r725,fg73r726,fg73r746,fg73r567,fg73r730],[3,5254144,3400192,1853952,57998,1775652,1546240,6800384,182988,3621,131223,1546240,148170]⟩,⟨[fg73r759,fg73r23,fg73r750,fg73r731,fg73r172,fg73r754,fg73r730,fg73r189,fg73r725,fg73r609,fg73r752,fg73r55,fg73r753],[1,4328448,617984,591884,617984,1546240,49390,1235968,60996,1207,43741,1546240,148186]⟩,⟨[fg73r759,fg73r189,fg73r117,fg73r762,fg73r731,fg73r94,fg73r23,fg73r730,fg73r725,fg73r609,fg73r752,fg73r567,fg73r753],[3,1853952,1853952,3400192,1775652,1546240,6800384,148170,182988,3621,131223,1546240,57998]⟩,⟨[fg73r759,fg73r730,fg73r117,fg73r600,fg73r731,fg73r594,fg73r757,fg73r540,fg73r726,fg73r737,fg73r23,fg73r755],[1,49390,617984,309248,1828876,2163712,927232,60996,1207,43741,4328448,-238374]⟩,⟨[fg73r759,fg73r566,fg73r731,fg73r755,fg73r730,fg73r763,fg73r23,fg73r21,fg73r764,fg73r172,fg73r540,fg73r726,fg73r737],[1,617984,591884,148186,49390,617984,3710464,2164224,1546240,617984,60996,1207,43741]⟩,⟨[fg73r759,fg73r758,fg73r730,fg73r600,fg73r566,fg73r731,fg73r23,fg73r172,fg73r540,fg73r726,fg73r737,fg73r765,fg73r755],[1,1339392,49390,721408,2060800,3477516,2267648,617984,60996,1207,43741,2060800,-753574]⟩,⟨[fg73r759,fg73r189,fg73r55,fg73r755,fg73r731,fg73r23,fg73r756,fg73r172,fg73r540,fg73r726,fg73r737,fg73r757,fg73r730],[1,1235968,1546240,148186,591884,4328448,1546240,617984,60996,1207,43741,617984,49390]⟩,⟨[fg73r759,fg73r730,fg73r600,fg73r758,fg73r731,fg73r594,fg73r117,fg73r540,fg73r726,fg73r737,fg73r23,fg73r755],[1,49390,309248,927232,1828876,1236480,617984,60996,1207,43741,4328448,-238374]⟩,⟨[fg73r759,fg73r189,fg73r55,fg73r755,fg73r758,fg73r553,fg73r756,fg73r731,fg73r599,fg73r540,fg73r726,fg73r737,fg73r730],[1,617984,1546240,148186,617984,4328448,1546240,591884,3710464,60996,1207,43741,49390]⟩,⟨[fg73r759,fg73r730,fg73r117,fg73r600,fg73r731,fg73r594,fg73r757,fg73r725,fg73r726,fg73r766,fg73r23,fg73r739],[1,49390,617984,309248,1828876,2163712,927232,60996,1207,43741,4328448,238374]⟩,⟨[fg73r759,fg73r189,fg73r767,fg73r768,fg73r731,fg73r23,fg73r757,fg73r172,fg73r725,fg73r726,fg73r766,fg73r55,fg73r730],[1,1235968,1546240,148186,591884,4328448,617984,617984,60996,1207,43741,1546240,49390]⟩,⟨[fg73r759,fg73r566,fg73r730,fg73r23,fg73r600,fg73r769,fg73r731,fg73r758,fg73r117,fg73r725,fg73r726,fg73r766,fg73r739],[1,2060800,49390,2267648,721408,2060800,3477516,1339392,617984,60996,1207,43741,753574]⟩,⟨[fg73r770,fg73r537,fg73r567,fg73r419,fg73r14,fg73r44,fg73r538,fg73r666,fg73r224,fg73r540,fg73r609,fg73r676,fg73r548,fg73r667],[1,119871184,537342736,44119437,894457072,894457072,1206240016,871791376,180228400,65159508,2704682,48127382,894457072,1148093200]⟩,⟨[fg73r770,fg73r548,fg73r536,fg73r584,fg73r537,fg73r538,fg73r419,fg73r14,fg73r567,fg73r115,fg73r540,fg73r609,fg73r676,fg73r668],[3,2863599616,-360456800,1431799808,900298752,2006691840,132358311,2863599616,1431799808,3664502784,195478524,8114046,144382146,828905472]⟩,⟨[fg73r770,fg73r640,fg73r623,fg73r584,fg73r419,fg73r567,fg73r44,fg73r536,fg73r551,fg73r669,fg73r540,fg73r609,fg73r676,fg73r670],[1,300099584,4480391168,2400796672,44119437,1431799808,5405997056,-1374785056,116293632,276301824,65159508,2704682,48127382,4480391168]⟩,⟨[fg73r770,fg73r536,fg73r23,fg73r537,fg73r538,fg73r419,fg73r14,fg73r202,fg73r671,fg73r539,fg73r584,fg73r540,fg73r609,fg73r676],[1,357114336,3532496896,300099584,334448640,44119437,1431799808,1431799808,1431799808,276301824,1766248448,65159508,2704682,48127382]⟩,⟨[fg73r770,fg73r671,fg73r672,fg73r567,fg73r536,fg73r419,fg73r14,fg73r23,fg73r673,fg73r771,fg73r669,fg73r540,fg73r609,fg73r676],[1,1281750016,2400796672,150049792,507164128,44119437,1281750016,4201394176,818947072,58146816,334448640,65159508,2704682,48127382]⟩,⟨[fg73r770,fg73r548,fg73r44,fg73r538,fg73r419,fg73r14,fg73r537,fg73r623,fg73r93,fg73r669,fg73r725,fg73r726,fg73r737,fg73r613],[1,610750464,210298880,58146816,44119437,1431799808,1731899392,821049344,610750464,276301824,65159508,2704682,48127382,-268671368]⟩,⟨[fg73r770,fg73r548,fg73r93,fg73r538,fg73r419,fg73r14,fg73r537,fg73r623,fg73r669,fg73r725,fg73r726,fg73r766,fg73r44,fg73r615],[1,610750464,610750464,58146816,44119437,1431799808,1731899392,821049344,276301824,65159508,2704682,48127382,210298880,-268671368]⟩,⟨[fg73r770,fg73r548,fg73r93,fg73r538,fg73r419,fg73r14,fg73r537,fg73r623,fg73r669,fg73r725,fg73r726,fg73r729,fg73r44,fg73r617],[1,610750464,610750464,58146816,44119437,1431799808,1731899392,821049344,276301824,65159508,2704682,48127382,210298880,268671368]⟩,⟨[fg73r770,fg73r224,fg73r548,fg73r549,fg73r419,fg73r14,fg73r44,fg73r550,fg73r551,fg73r669,fg73r725,fg73r726,fg73r772,fg73r619],[1,300099584,2100697088,668897280,44119437,1431799808,530315264,1615605760,116293632,276301824,65159508,2704682,48127382,187145654]⟩,⟨[fg73r773,fg73r55,fg73r565,fg73r224,fg73r570,fg73r567,fg73r419,fg73r94,fg73r623,fg73r553,fg73r725,fg73r726,fg73r727,fg73r728],[1,267489565656,66693687304,64951010304,130578686952,6332191752,4073727925,6332191752,334183252960,60361495552,5909514496,117893546,4237923718,71254322524]⟩,⟨[fg73r773,fg73r567,fg73r613,fg73r623,fg73r55,fg73r419,fg73r94,fg73r224,fg73r565,fg73r553,fg73r725,fg73r726,fg73r729,fg73r728],[1,49858420736,1832213908,160078337024,49858420736,4073727925,49858420736,64951010304,110219916288,60361495552,5909514496,117893546,4237923718,158306780492]⟩,⟨[fg73r773,fg73r567,fg73r566,fg73r224,fg73r734,fg73r577,fg73r94,fg73r730,fg73r55,fg73r553,fg73r540,fg73r726,fg73r735,fg73r736],[1,49858420736,160078337024,172868755199,52160592129,58059324159,49858420736,4073727925,160078337024,60361495552,5909514496,117893546,4237923718,10881557246]⟩,⟨[fg73r773,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r730,fg73r55,fg73r553,fg73r725,fg73r726,fg73r735,fg73r617],[1,149575262208,359512019968,422160858879,2302171393,58059324159,4073727925,509087282176,60361495552,5909514496,117893546,4237923718,35810767614]⟩,⟨[fg73r773,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r730,fg73r553,fg73r55,fg73r725,fg73r726,fg73r737,fg73r738],[1,149575262208,359512019968,422160858879,2302171393,58059324159,4073727925,60361495552,509087282176,5909514496,117893546,4237923718,23096996460]⟩,⟨[fg73r773,fg73r580,fg73r566,fg73r224,fg73r734,fg73r577,fg73r553,fg73r730,fg73r55,fg73r725,fg73r726,fg73r729,fg73r739],[1,149575262208,359512019968,422160858879,2302171393,58059324159,60361495552,4073727925,509087282176,5909514496,117893546,4237923718,23096996460]⟩,⟨[fg73r773,fg73r23,fg73r586,fg73r567,fg73r695,fg73r731,fg73r94,fg73r551,fg73r566,fg73r740,fg73r730,fg73r741,fg73r584,fg73r742],[1,212902400512,14875150416,42312125952,37722611200,58059324159,42312125952,22638884352,37722611200,117893546,4073727925,5909514496,64951010304,4237923718]⟩,⟨[fg73r773,fg73r252,fg73r566,fg73r55,fg73r224,fg73r731,fg73r94,fg73r567,fg73r553,fg73r740,fg73r730,fg73r741,fg73r586,fg73r742],[1,110219916288,160078337024,160078337024,114809431040,58059324159,49858420736,49858420736,60361495552,117893546,4073727925,5909514496,7328855632,4237923718]⟩,⟨[fg73r773,fg73r224,fg73r567,fg73r760,fg73r731,fg73r94,fg73r761,fg73r730,fg73r566,fg73r172,fg73r725,fg73r726,fg73r746,fg73r745],[7,123997323264,569448777728,661319497728,406415269113,569448777728,991979246592,28516095475,661319497728,422530468864,41366601472,825254822,29665466026,-42284460788]⟩,⟨[fg73r773,fg73r747,fg73r567,fg73r55,fg73r730,fg73r731,fg73r94,fg73r745,fg73r553,fg73r725,fg73r726,fg73r746,fg73r623,fg73r566],[1,110219916288,49858420736,160078337024,4073727925,58059324159,49858420736,1832213908,60361495552,5909514496,117893546,4237923718,114809431040,45268905984]⟩,⟨[fg73r773,fg73r730,fg73r172,fg73r750,fg73r731,fg73r94,fg73r23,fg73r189,fg73r725,fg73r609,fg73r752,fg73r567,fg73r753],[1,4073727925,60361495552,110219916288,58059324159,49858420736,220439832576,45268905984,5909514496,117893546,4237923718,49858420736,1832213908]⟩]
private theorem fg73k16:WidePrice73.allOkay73 13 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r773,fg73r224,fg73r117,fg73r762,fg73r731,fg73r94,fg73r23,fg73r730,fg73r725,fg73r609,fg73r752,fg73r567,fg73r753],[1,64951010304,60361495552,110219916288,58059324159,49858420736,220439832576,4073727925,5909514496,117893546,4237923718,49858420736,1832213908]⟩,⟨[fg73r773,fg73r21,fg73r730,fg73r23,fg73r224,fg73r774,fg73r731,fg73r755,fg73r764,fg73r172,fg73r540,fg73r726,fg73r737],[1,149575262208,4073727925,419873515520,4589514752,60361495552,58059324159,14296819092,149575262208,60361495552,5909514496,117893546,4237923718]⟩,⟨[fg73r773,fg73r224,fg73r730,fg73r600,fg73r731,fg73r758,fg73r23,fg73r117,fg73r540,fg73r726,fg73r737,fg73r755],[5,25604527104,20368639625,149575262208,888597669627,451382739968,2099367577600,301807477760,29547572480,589467730,21189618590,-115484982300]⟩,⟨[fg73r773,fg73r730,fg73r55,fg73r755,fg73r731,fg73r553,fg73r756,fg73r224,fg73r599,fg73r540,fg73r726,fg73r737,fg73r757],[1,4073727925,149575262208,14296819092,58059324159,419873515520,149575262208,4589514752,359512019968,5909514496,117893546,4237923718,60361495552]⟩,⟨[fg73r773,fg73r775,fg73r623,fg73r55,fg73r731,fg73r224,fg73r730,fg73r711,fg73r600,fg73r725,fg73r726,fg73r729,fg73r553],[3,69290989380,175770579968,175770579968,352605505789,105639264256,12221183775,225691369984,44606883328,17728543488,353680638,12713771154,181084486656]⟩,⟨[fg73r773,fg73r776,fg73r777,fg73r55,fg73r623,fg73r224,fg73r600,fg73r730,fg73r711,fg73r725,fg73r726,fg73r778,fg73r553],[3,69290989380,352605505789,175770579968,175770579968,105639264256,44606883328,12221183775,225691369984,17728543488,353680638,12713771154,181084486656]⟩,⟨[fg73r622,fg73r570,fg73r675,fg73r566,fg73r567,fg73r55,fg73r419,fg73r94,fg73r623,fg73r677,fg73r115,fg73r624,fg73r625,fg73r626],[1,771500,461987652,407117312,501334152,1543000,28936558,501334152,56413340,461987652,963321804,42053003,29829564,487297216]⟩,⟨[fg73r622,fg73r628,fg73r558,fg73r566,fg73r21,fg73r779,fg73r629,fg73r623,fg73r675,fg73r677,fg73r624,fg73r627,fg73r780],[1,28936558,134545413,407117312,3832760832,1183666688,125980762,2382857216,140880384,140880384,42053003,29829564,140880384]⟩,⟨[fg73r622,fg73r677,fg73r558,fg73r680,fg73r675,fg73r566,fg73r94,fg73r567,fg73r623,fg73r115,fg73r624,fg73r627,fg73r781],[1,462141952,89450117,-28936558,462141952,407117312,501642752,501642752,55024640,963784704,42053003,29829564,-516542374]⟩,⟨[fg73r622,fg73r682,fg73r623,fg73r567,fg73r675,fg73r558,fg73r94,fg73r566,fg73r677,fg73r115,fg73r624,fg73r627,fg73r782],[3,28936558,165073920,1504928256,1386425856,268350351,1504928256,1221351936,1386425856,2891354112,126159009,89488692,-1520690564]⟩,⟨[fg73r622,fg73r558,fg73r623,fg73r567,fg73r783,fg73r675,fg73r94,fg73r566,fg73r677,fg73r115,fg73r624,fg73r627,fg73r784],[1,89450117,55024640,501642752,28936558,462141952,501642752,407117312,462141952,963784704,42053003,29829564,487605816]⟩,⟨[fg73r622,fg73r567,fg73r586,fg73r623,fg73r55,fg73r686,fg73r419,fg73r94,fg73r566,fg73r553,fg73r785,fg73r786,fg73r787,fg73r626],[3,1042786304,149117500,2132144128,1042786304,1155354880,86809674,1042786304,1221351936,1267923456,1029195871,89488692,126159009,3311385256]⟩,⟨[fg73r622,fg73r567,fg73r586,fg73r623,fg73r55,fg73r686,fg73r419,fg73r94,fg73r566,fg73r553,fg73r788,fg73r789,fg73r626,fg73r790],[3,1042786304,149117500,2132144128,1042786304,1155354880,86809674,1042786304,1221351936,1267923456,89488692,1155354880,3311385256,126159009]⟩,⟨[fg73r622,fg73r567,fg73r586,fg73r623,fg73r55,fg73r791,fg73r419,fg73r94,fg73r566,fg73r553,fg73r626,fg73r686,fg73r787,fg73r642],[3,1042786304,149117500,2132144128,1042786304,1029195871,86809674,1042786304,1221351936,1267923456,3311385256,1155354880,126159009,89488692]⟩,⟨[fg73r622,fg73r567,fg73r586,fg73r55,fg73r686,fg73r566,fg73r94,fg73r628,fg73r553,fg73r792,fg73r643,fg73r787,fg73r585,fg73r793],[3,1042786304,149117500,204408003,394625085,1221351936,1042786304,86809674,812535930,89488692,1293765827,126159009,227693763,355275750]⟩,⟨[fg73r622,fg73r677,fg73r115,fg73r566,fg73r567,fg73r419,fg73r94,fg73r623,fg73r626,fg73r698,fg73r540,fg73r794,fg73r560],[1,462141952,963784704,407117312,501642752,28936558,501642752,55024640,487605816,-462141952,42053003,29829564,89450117]⟩,⟨[fg73r622,fg73r623,fg73r21,fg73r172,fg73r628,fg73r644,fg73r629,fg73r566,fg73r698,fg73r624,fg73r645,fg73r703,fg73r647],[1,2523737600,3973641216,422641152,28936558,2508213760,2493314138,407117312,1042786304,42053003,29829564,1042786304,-161371259]⟩,⟨[fg73r622,fg73r795,fg73r677,fg73r700,fg73r647,fg73r419,fg73r94,fg73r23,fg73r796,fg73r55,fg73r698,fg73r624,fg73r645,fg73r644],[1,484575972,140880384,77458660,134545413,28936558,154917320,2480139888,1028749368,732951664,-218339044,42053003,29829564,547997696]⟩,⟨[fg73r622,fg73r648,fg73r567,fg73r698,fg73r679,fg73r647,fg73r419,fg73r94,fg73r23,fg73r626,fg73r117,fg73r624,fg73r645,fg73r566],[1,34390400,494764672,-441507712,441507712,86011077,28936558,494764672,510288512,446337336,422641152,42053003,29829564,441507712]⟩,⟨[fg73r622,fg73r677,fg73r648,fg73r698,fg73r55,fg73r647,fg73r629,fg73r566,fg73r158,fg73r624,fg73r645,fg73r709,fg73r628],[1,140880384,2508213760,1042786304,3958117376,-161371259,2493314138,2915331072,-125356544,42053003,29829564,1183666688,28936558]⟩,⟨[fg73r622,fg73r94,fg73r698,fg73r567,fg73r623,fg73r419,fg73r566,fg73r626,fg73r677,fg73r115,fg73r540,fg73r797,fg73r798],[1,501642752,-462141952,501642752,55024640,28936558,407117312,487605816,462141952,963784704,42053003,29829564,89450117]⟩,⟨[fg73r622,fg73r698,fg73r567,fg73r679,fg73r94,fg73r419,fg73r655,fg73r117,fg73r566,fg73r23,fg73r624,fg73r651,fg73r626,fg73r652],[1,-441507712,494764672,441507712,494764672,28936558,34390400,422641152,441507712,510288512,42053003,29829564,446337336,86011077]⟩,⟨[fg73r622,fg73r566,fg73r628,fg73r629,fg73r655,fg73r55,fg73r158,fg73r677,fg73r698,fg73r624,fg73r651,fg73r709,fg73r652],[1,2915331072,28936558,2493314138,2508213760,3958117376,-125356544,140880384,1042786304,42053003,29829564,1183666688,-161371259]⟩,⟨[fg73r622,fg73r628,fg73r553,fg73r600,fg73r629,fg73r189,fg73r661,fg73r705,fg73r799,fg73r540,fg73r637,fg73r658],[5,144682790,14654274560,1042786304,6209852866,7277151232,3155992064,6270534400,6270534400,210265015,149147820,-806856295]⟩,⟨[fg73r622,fg73r419,fg73r623,fg73r676,fg73r44,fg73r711,fg73r800,fg73r712,fg73r224,fg73r677,fg73r540,fg73r637,fg73r658],[1,28936558,327508566,186628182,1708679254,1042786304,1275162284,109169522,758875450,140880384,42053003,29829564,-161371259]⟩,⟨[fg73r622,fg73r801,fg73r628,fg73r566,fg73r698,fg73r629,fg73r660,fg73r224,fg73r712,fg73r172,fg73r540,fg73r637,fg73r658],[1,2930854912,28936558,2930854912,3973641216,3056835674,422641152,776549376,1324547072,422641152,42053003,29829564,-894084987]⟩,⟨[fg73r622,fg73r23,fg73r628,fg73r657,fg73r656,fg73r629,fg73r698,fg73r712,fg73r117,fg73r540,fg73r637,fg73r658],[3,8792564736,86809674,3532061696,2264138240,3308797198,3128358912,1042786304,1267923456,126159009,89488692,-484113777]⟩,⟨[fg73r622,fg73r677,fg73r623,fg73r716,fg73r712,fg73r419,fg73r626,fg73r224,fg73r115,fg73r540,fg73r637,fg73r800,fg73r658],[3,7524641280,1267923456,3128358912,1465427456,86809674,4551675560,11094579712,21306000384,126159009,89488692,10653000192,-484113777]⟩,⟨[fg73r622,fg73r158,fg73r711,fg73r55,fg73r698,fg73r629,fg73r628,fg73r566,fg73r553,fg73r540,fg73r637,fg73r709,fg73r658],[3,-3729565696,2508213760,1841497088,620145152,2463514894,86809674,1221351936,1267923456,126159009,89488692,620145152,-484113777]⟩,⟨[fg73r622,fg73r628,fg73r553,fg73r600,fg73r629,fg73r189,fg73r661,fg73r705,fg73r799,fg73r624,fg73r662,fg73r639],[5,144682790,14654274560,1042786304,6209852866,7277151232,3155992064,6270534400,6270534400,210265015,149147820,806856295]⟩,⟨[fg73r622,fg73r419,fg73r623,fg73r676,fg73r44,fg73r711,fg73r800,fg73r712,fg73r677,fg73r224,fg73r624,fg73r662,fg73r639],[1,28936558,327508566,186628182,1708679254,1042786304,1275162284,109169522,140880384,758875450,42053003,29829564,161371259]⟩,⟨[fg73r622,fg73r802,fg73r628,fg73r566,fg73r698,fg73r629,fg73r660,fg73r224,fg73r172,fg73r712,fg73r624,fg73r662,fg73r639],[1,2930854912,28936558,2930854912,3973641216,3056835674,422641152,776549376,422641152,1324547072,42053003,29829564,894084987]⟩]
private theorem fg73k17:WidePrice73.allOkay73 13 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r622,fg73r23,fg73r628,fg73r657,fg73r656,fg73r629,fg73r698,fg73r712,fg73r117,fg73r624,fg73r662,fg73r639],[3,8792564736,86809674,3532061696,2264138240,3308797198,3128358912,1042786304,1267923456,126159009,89488692,484113777]⟩,⟨[fg73r622,fg73r712,fg73r623,fg73r716,fg73r677,fg73r419,fg73r626,fg73r224,fg73r115,fg73r624,fg73r662,fg73r800,fg73r639],[3,1465427456,1267923456,3128358912,7524641280,86809674,4551675560,11094579712,21306000384,126159009,89488692,10653000192,484113777]⟩,⟨[fg73r622,fg73r698,fg73r711,fg73r55,fg73r158,fg73r629,fg73r628,fg73r566,fg73r553,fg73r624,fg73r662,fg73r709,fg73r639],[3,620145152,2508213760,1841497088,-3729565696,2463514894,86809674,1221351936,1267923456,126159009,89488692,620145152,484113777]⟩,⟨[fg73r622,fg73r803,fg73r712,fg73r55,fg73r600,fg73r629,fg73r698,fg73r628,fg73r711,fg73r566,fg73r624,fg73r627,fg73r553],[3,484113777,314419968,1841497088,152862592,2463514894,943259904,86809674,1420786048,1841497088,126159009,89488692,1267923456]⟩,⟨[fg73r622,fg73r677,fg73r698,fg73r623,fg73r680,fg73r804,fg73r94,fg73r566,fg73r567,fg73r115,fg73r624,fg73r797,fg73r781],[1,462141952,-462141952,55024640,-28936558,89450117,501642752,407117312,501642752,963784704,42053003,29829564,-516542374]⟩,⟨[fg73r622,fg73r567,fg73r677,fg73r680,fg73r698,fg73r623,fg73r94,fg73r781,fg73r566,fg73r115,fg73r540,fg73r797,fg73r805],[1,501642752,462141952,-28936558,-462141952,55024640,501642752,-516542374,407117312,963784704,42053003,29829564,89450117]⟩,⟨[fg73r622,fg73r806,fg73r55,fg73r712,fg73r680,fg73r566,fg73r698,fg73r781,fg73r711,fg73r600,fg73r624,fg73r797,fg73r553],[3,484113777,1841497088,314419968,-86809674,1841497088,943259904,2463514894,1420786048,152862592,126159009,89488692,1267923456]⟩,⟨[fg73r622,fg73r677,fg73r682,fg73r623,fg73r807,fg73r698,fg73r94,fg73r566,fg73r567,fg73r115,fg73r624,fg73r797,fg73r782],[3,1386425856,28936558,165073920,268350351,-1386425856,1504928256,1221351936,1504928256,2891354112,126159009,89488692,-1520690564]⟩,⟨[fg73r622,fg73r782,fg73r55,fg73r677,fg73r189,fg73r698,fg73r711,fg73r94,fg73r566,fg73r628,fg73r567,fg73r540,fg73r797,fg73r676],[3,-118425250,248183768,422641152,302343248,-670824920,894501170,968227554,919008688,86809674,968227554,126159009,89488692,248183768]⟩,⟨[fg73r622,fg73r808,fg73r782,fg73r55,fg73r712,fg73r698,fg73r566,fg73r628,fg73r711,fg73r600,fg73r624,fg73r797,fg73r553],[3,484113777,2463514894,1841497088,314419968,943259904,1841497088,86809674,1420786048,152862592,126159009,89488692,1267923456]⟩,⟨[fg73r622,fg73r677,fg73r698,fg73r189,fg73r711,fg73r783,fg73r94,fg73r566,fg73r567,fg73r115,fg73r624,fg73r797,fg73r784],[3,670824920,-670824920,550527016,894501170,86809674,968227554,670824920,968227554,744551304,126159009,89488692,31615576]⟩,⟨[fg73r665,fg73r536,fg73r809,fg73r548,fg73r372,fg73r623,fg73r419,fg73r14,fg73r55,fg73r669,fg73r540,fg73r609,fg73r709],[1,-174086735131976200,107527772848230400,150640323282662400,258168096130892800,150640323282662400,2699205161424491,107527772848230400,301280646565324800,21556275217216000,4328095883456650,3025407376533900,107527772848230400]⟩,⟨[fg73r665,fg73r567,fg73r810,fg73r548,fg73r536,fg73r419,fg73r14,fg73r55,fg73r811,fg73r539,fg73r669,fg73r540,fg73r609,fg73r538],[3,107527772848230400,430111091392921600,430111091392921600,445489750238145000,8097615484273473,215055545696460800,215055545696460800,215055545696460800,21809878455065600,42858947196582400,12984287650369950,9076222129601700,21809878455065600]⟩,⟨[fg73r665,fg73r811,fg73r548,fg73r536,fg73r669,fg73r419,fg73r14,fg73r55,fg73r189,fg73r567,fg73r540,fg73r609,fg73r810],[3,236865424151526400,473730848303052800,489109507148276200,64668825651648000,8097615484273473,215055545696460800,258675302606592000,21809878455065600,107527772848230400,12984287650369950,9076222129601700,473730848303052800]⟩,⟨[fg73r665,fg73r811,fg73r548,fg73r536,fg73r419,fg73r14,fg73r537,fg73r189,fg73r669,fg73r540,fg73r609,fg73r567,fg73r810],[1,50213441094220800,100426882188441600,48069701224273400,2699205161424491,100426882188441600,86225100868864000,36011659774643200,21556275217216000,4328095883456650,3025407376533900,7100890659788800,100426882188441600]⟩,⟨[fg73r665,fg73r811,fg73r548,fg73r536,fg73r419,fg73r14,fg73r567,fg73r189,fg73r537,fg73r669,fg73r540,fg73r609,fg73r810],[1,50213441094220800,100426882188441600,48069701224273400,2699205161424491,100426882188441600,7100890659788800,36011659774643200,86225100868864000,21556275217216000,4328095883456650,3025407376533900,100426882188441600]⟩,⟨[fg73r812,fg73r55,fg73r813,fg73r224,fg73r570,fg73r567,fg73r419,fg73r14,fg73r623,fg73r669,fg73r814,fg73r815,fg73r816],[1,131984635098351200,47776472480509800,75862972141142016,93536006709997000,4663922046077800,2699205161424491,102863850802152600,282624958381013600,21556275217216000,4328095883456650,3025407376533900,51075860705783818]⟩,⟨[fg73r812,fg73r567,fg73r558,fg73r623,fg73r55,fg73r419,fg73r14,fg73r224,fg73r813,fg73r669,fg73r814,fg73r817,fg73r816],[3,107527772848230400,3844664711305850,473730848303052800,21809878455065600,8097615484273473,215055545696460800,227588916423426048,236865424151526400,64668825651648000,12984287650369950,9076222129601700,340299595537345454]⟩,⟨[fg73r812,fg73r567,fg73r566,fg73r224,fg73r634,fg73r818,fg73r14,fg73r819,fg73r55,fg73r669,fg73r609,fg73r820,fg73r636],[3,107527772848230400,473730848303052800,589787977856386321,111531786870092527,125333637281433873,215055545696460800,8097615484273473,258675302606592000,64668825651648000,12984287650369950,9076222129601700,23384001677499250]⟩,⟨[fg73r812,fg73r580,fg73r566,fg73r224,fg73r634,fg73r818,fg73r14,fg73r819,fg73r55,fg73r669,fg73r814,fg73r820,fg73r562],[1,107527772848230400,301280646565324800,375808947365846107,1334671340620709,41777879093811291,107527772848230400,2699205161424491,301280646565324800,21556275217216000,4328095883456650,3025407376533900,25715962700538150]⟩,⟨[fg73r812,fg73r580,fg73r566,fg73r224,fg73r634,fg73r818,fg73r14,fg73r669,fg73r819,fg73r55,fg73r814,fg73r821,fg73r638],[1,107527772848230400,301280646565324800,375808947365846107,1334671340620709,41777879093811291,107527772848230400,21556275217216000,2699205161424491,301280646565324800,4328095883456650,3025407376533900,16639740570936450]⟩,⟨[fg73r812,fg73r580,fg73r566,fg73r224,fg73r634,fg73r818,fg73r14,fg73r819,fg73r55,fg73r669,fg73r814,fg73r817,fg73r639],[1,107527772848230400,301280646565324800,375808947365846107,1334671340620709,41777879093811291,107527772848230400,2699205161424491,301280646565324800,21556275217216000,4328095883456650,3025407376533900,16639740570936450]⟩,⟨[fg73r812,fg73r584,fg73r23,fg73r224,fg73r586,fg73r822,fg73r14,fg73r671,fg73r669,fg73r819,fg73r823,fg73r824],[1,43112550434432000,301280646565324800,32750421706710016,40968810564484600,41777879093811291,107527772848230400,107527772848230400,21556275217216000,2699205161424491,4328095883456650,3025407376533900]⟩,⟨[fg73r812,fg73r551,fg73r586,fg73r224,fg73r667,fg73r822,fg73r14,fg73r553,fg73r623,fg73r819,fg73r823,fg73r585,fg73r599,fg73r824],[1,107527772848230400,40968810564484600,75862972141142016,21556275217216000,41777879093811291,107527772848230400,150640323282662400,150640323282662400,2699205161424491,4328095883456650,43112550434432000,301280646565324800,3025407376533900]⟩,⟨[fg73r812,fg73r252,fg73r566,fg73r55,fg73r224,fg73r822,fg73r14,fg73r567,fg73r669,fg73r819,fg73r823,fg73r586,fg73r824],[3,236865424151526400,473730848303052800,258675302606592000,464454340574952448,125333637281433873,215055545696460800,107527772848230400,64668825651648000,8097615484273473,12984287650369950,15378658845223400,9076222129601700]⟩,⟨[fg73r812,fg73r653,fg73r668,fg73r567,fg73r23,fg73r822,fg73r14,fg73r224,fg73r819,fg73r814,fg73r825,fg73r623,fg73r652],[3,236865424151526400,64668825651648000,107527772848230400,258675302606592000,125333637281433873,215055545696460800,227588916423426048,8097615484273473,12984287650369950,9076222129601700,215055545696460800,3844664711305850]⟩,⟨[fg73r812,fg73r655,fg73r567,fg73r819,fg73r667,fg73r822,fg73r14,fg73r553,fg73r224,fg73r599,fg73r566,fg73r814,fg73r825,fg73r652],[3,236865424151526400,107527772848230400,8097615484273473,64668825651648000,125333637281433873,215055545696460800,258675302606592000,205779037968360448,129337651303296000,215055545696460800,12984287650369950,9076222129601700,3844664711305850]⟩]
private theorem fg73k18:WidePrice73.allOkay73 13 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r564,fg73r586,fg73r189,fg73r567,fg73r676,fg73r826,fg73r419,fg73r94,fg73r566,fg73r55,fg73r677,fg73r827,fg73r688,fg73r828,fg73r571],[15,983148,1884416,1384704,884992,317568,98850,1384704,2155264,884992,385280,198123,81780,119445,1326744]⟩,⟨[fg73r564,fg73r586,fg73r189,fg73r567,fg73r676,fg73r826,fg73r419,fg73r94,fg73r566,fg73r55,fg73r677,fg73r690,fg73r829,fg73r571,fg73r692],[15,983148,1884416,1384704,884992,317568,98850,1384704,2155264,884992,385280,81780,317568,1326744,119445]⟩,⟨[fg73r564,fg73r586,fg73r189,fg73r567,fg73r676,fg73r830,fg73r419,fg73r94,fg73r566,fg73r55,fg73r677,fg73r571,fg73r826,fg73r828,fg73r588],[15,983148,1884416,1384704,884992,198123,98850,1384704,2155264,884992,385280,1326744,317568,119445,81780]⟩,⟨[fg73r564,fg73r586,fg73r189,fg73r567,fg73r676,fg73r826,fg73r55,fg73r94,fg73r566,fg73r573,fg73r677,fg73r831,fg73r540,fg73r828,fg73r696],[15,983148,1884416,1384704,884992,317568,884992,1384704,2155264,98850,385280,81780,47217,72228,1425594]⟩,⟨[fg73r564,fg73r553,fg73r573,fg73r715,fg73r566,fg73r705,fg73r832,fg73r833,fg73r834,fg73r799,fg73r540,fg73r581,fg73r419,fg73r602],[1,230784,3864,230784,153920,307744,153920,115392,192256,307744,7963,5452,2726,-29771]⟩,⟨[fg73r564,fg73r698,fg73r23,fg73r189,fg73r55,fg73r575,fg73r716,fg73r573,fg73r835,fg73r836,fg73r540,fg73r581,fg73r603,fg73r602],[1,96128,538624,346368,192256,266586,96128,6590,38528,38528,7963,5452,173184,-29771]⟩,⟨[fg73r564,fg73r573,fg73r676,fg73r712,fg73r575,fg73r55,fg73r837,fg73r23,fg73r835,fg73r836,fg73r540,fg73r581,fg73r698,fg73r602],[3,19770,115584,230784,453390,576896,346240,1962112,115584,115584,23889,16356,576768,-89313]⟩,⟨[fg73r564,fg73r189,fg73r571,fg73r838,fg73r23,fg73r55,fg73r419,fg73r698,fg73r604,fg73r835,fg73r836,fg73r540,fg73r581,fg73r602],[1,346368,73192,77056,538624,192256,6590,-77056,346368,38528,38528,7963,5452,56821]⟩,⟨[fg73r564,fg73r604,fg73r698,fg73r566,fg73r838,fg73r602,fg73r419,fg73r23,fg73r835,fg73r836,fg73r540,fg73r581,fg73r55,fg73r571],[1,346368,-77056,346368,77056,56821,6590,192256,38528,38528,7963,5452,538624,73192]⟩,⟨[fg73r564,fg73r553,fg73r573,fg73r715,fg73r566,fg73r705,fg73r832,fg73r833,fg73r834,fg73r799,fg73r568,fg73r605,fg73r419,fg73r583],[1,230784,3864,230784,153920,307744,153920,115392,192256,307744,7963,5452,2726,29771]⟩,⟨[fg73r564,fg73r716,fg73r23,fg73r573,fg73r189,fg73r575,fg73r55,fg73r698,fg73r835,fg73r836,fg73r568,fg73r605,fg73r603,fg73r583],[1,96128,538624,6590,346368,266586,192256,96128,38528,38528,7963,5452,173184,29771]⟩,⟨[fg73r564,fg73r573,fg73r676,fg73r712,fg73r575,fg73r55,fg73r837,fg73r23,fg73r835,fg73r836,fg73r568,fg73r605,fg73r698,fg73r583],[3,19770,115584,230784,453390,576896,346240,1962112,115584,115584,23889,16356,576768,89313]⟩,⟨[fg73r564,fg73r189,fg73r571,fg73r838,fg73r55,fg73r419,fg73r698,fg73r606,fg73r835,fg73r836,fg73r568,fg73r605,fg73r23,fg73r607],[1,346368,73192,77056,192256,6590,-77056,346368,38528,38528,7963,5452,538624,56821]⟩,⟨[fg73r564,fg73r698,fg73r566,fg73r838,fg73r606,fg73r419,fg73r607,fg73r23,fg73r835,fg73r836,fg73r568,fg73r605,fg73r55,fg73r571],[1,-77056,346368,77056,346368,6590,56821,192256,38528,38528,7963,5452,538624,73192]⟩,⟨[fg73r724,fg73r570,fg73r839,fg73r566,fg73r567,fg73r840,fg73r419,fg73r94,fg73r189,fg73r55,fg73r832,fg73r725,fg73r726,fg73r727,fg73r728],[1,644,336972,573856,369816,235596,24290,369816,503392,236884,101376,30422,1349,21707,352846]⟩,⟨[fg73r724,fg73r44,fg73r613,fg73r566,fg73r567,fg73r840,fg73r419,fg73r94,fg73r832,fg73r839,fg73r841,fg73r725,fg73r609,fg73r729,fg73r728],[3,4473856,565340,3231744,1850368,2927616,72870,1850368,304128,3231744,3700736,91266,4047,65121,5500194]⟩,⟨[fg73r724,fg73r728,fg73r613,fg73r158,fg73r55,fg73r567,fg73r419,fg73r94,fg73r842,fg73r839,fg73r172,fg73r725,fg73r609,fg73r729,fg73r566],[5,1765518,325444,-2015232,3700736,1850368,121450,1850368,-1685504,1685504,1520640,152110,6745,108535,5386240]⟩,⟨[fg73r724,fg73r728,fg73r613,fg73r566,fg73r843,fg73r567,fg73r419,fg73r94,fg73r44,fg73r839,fg73r844,fg73r725,fg73r609,fg73r729,fg73r117],[3,5500194,565340,3231744,3231744,1850368,72870,1850368,4169728,3231744,3700736,91266,4047,65121,912384]⟩,⟨[fg73r724,fg73r55,fg73r613,fg73r680,fg73r840,fg73r839,fg73r566,fg73r94,fg73r567,fg73r189,fg73r832,fg73r725,fg73r609,fg73r729,fg73r845],[5,1178624,325444,-121450,1178624,1685504,2864128,1850368,1850368,2522112,506880,152110,6745,108535,-1886968]⟩,⟨[fg73r724,fg73r682,fg73r189,fg73r567,fg73r840,fg73r839,fg73r613,fg73r94,fg73r566,fg73r55,fg73r832,fg73r725,fg73r609,fg73r729,fg73r777],[15,121450,7566336,5551104,3535872,5056512,976332,5551104,8592384,3535872,1520640,456330,20235,325605,-5539454]⟩,⟨[fg73r724,fg73r613,fg73r189,fg73r567,fg73r840,fg73r846,fg73r839,fg73r94,fg73r566,fg73r55,fg73r832,fg73r725,fg73r609,fg73r729,fg73r847],[5,325444,2522112,1850368,1178624,121450,1685504,1850368,2864128,1178624,506880,152110,6745,108535,1765518]⟩,⟨[fg73r724,fg73r55,fg73r613,fg73r730,fg73r566,fg73r840,fg73r839,fg73r94,fg73r567,fg73r189,fg73r832,fg73r725,fg73r726,fg73r729,fg73r848],[5,1178624,325444,121450,2864128,1178624,1685504,1850368,1850368,2522112,506880,152110,6745,108535,1886968]⟩,⟨[fg73r724,fg73r567,fg73r586,fg73r55,fg73r849,fg73r419,fg73r94,fg73r566,fg73r553,fg73r850,fg73r851,fg73r852,fg73r853,fg73r189,fg73r728],[3,773120,106864,773120,842752,72870,773120,2458624,912384,751486,4047,65121,91266,773120,2407714]⟩,⟨[fg73r724,fg73r567,fg73r586,fg73r55,fg73r849,fg73r419,fg73r94,fg73r566,fg73r553,fg73r854,fg73r855,fg73r728,fg73r856,fg73r189,fg73r857],[3,773120,106864,773120,842752,72870,773120,2458624,912384,65121,838705,2407714,4047,773120,91266]⟩,⟨[fg73r724,fg73r567,fg73r586,fg73r55,fg73r858,fg73r419,fg73r94,fg73r566,fg73r553,fg73r728,fg73r849,fg73r856,fg73r853,fg73r189,fg73r742],[3,773120,106864,773120,747439,72870,773120,2458624,912384,2407714,842752,4047,91266,773120,65121]⟩,⟨[fg73r724,fg73r567,fg73r586,fg73r55,fg73r849,fg73r566,fg73r94,fg73r189,fg73r730,fg73r859,fg73r695,fg73r856,fg73r853,fg73r93,fg73r848],[3,773120,106864,1877272,290676,3371008,773120,773120,72870,65121,912384,4047,91266,191768,272280]⟩,⟨[fg73r724,fg73r697,fg73r832,fg73r115,fg73r566,fg73r567,fg73r419,fg73r94,fg73r44,fg73r728,fg73r834,fg73r540,fg73r726,fg73r860,fg73r615],[3,1850368,1381376,3231744,3231744,1850368,72870,1850368,5551104,1799458,-1381376,91266,4047,65121,565340]⟩,⟨[fg73r724,fg73r747,fg73r745,fg73r553,fg73r158,fg73r55,fg73r731,fg73r730,fg73r834,fg73r725,fg73r726,fg73r746,fg73r842,fg73r566],[1,1850368,-119948,304128,-1077248,3700736,1843048,24290,773120,30422,1349,21707,773120,2927616]⟩,⟨[fg73r724,fg73r728,fg73r553,fg73r623,fg73r567,fg73r419,fg73r94,fg73r594,fg73r843,fg73r834,fg73r599,fg73r725,fg73r726,fg73r746,fg73r745],[5,1765518,1685504,1685504,1850368,121450,1850368,5386240,1685504,-1685504,164864,152110,6745,108535,325444]⟩,⟨[fg73r724,fg73r94,fg73r834,fg73r567,fg73r189,fg73r419,fg73r566,fg73r728,fg73r832,fg73r115,fg73r540,fg73r851,fg73r778,fg73r861],[5,1850368,-1685504,1850368,3700736,121450,1685504,1765518,1685504,3535872,152110,6745,108535,325444]⟩,⟨[fg73r724,fg73r862,fg73r94,fg73r832,fg73r863,fg73r834,fg73r419,fg73r224,fg73r728,fg73r864,fg73r115,fg73r725,fg73r609,fg73r752,fg73r753],[1,193280,386560,1381376,1767936,-1574656,24290,1381376,2828214,2651904,3840000,30422,1349,21707,418676]⟩,⟨[fg73r724,fg73r566,fg73r834,fg73r750,fg73r865,fg73r730,fg73r731,fg73r189,fg73r55,fg73r725,fg73r609,fg73r752,fg73r172,fg73r753],[1,2154496,773120,1850368,773120,24290,1843048,773120,2927616,30422,1349,21707,304128,-119948]⟩]
private theorem fg73k19:WidePrice73.allOkay73 14 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r724,fg73r834,fg73r172,fg73r567,fg73r566,fg73r731,fg73r94,fg73r762,fg73r730,fg73r866,fg73r725,fg73r609,fg73r752,fg73r55,fg73r753],[1,-34816,304128,269312,1077248,227176,269312,503808,24290,34816,30422,1349,21707,1042432,14708]⟩,⟨[fg73r724,fg73r224,fg73r834,fg73r567,fg73r419,fg73r94,fg73r867,fg73r728,fg73r172,fg73r725,fg73r609,fg73r752,fg73r44,fg73r753],[1,2293760,-1685504,1381376,24290,1381376,1685504,3049910,304128,30422,1349,21707,1685504,570740]⟩,⟨[fg73r724,fg73r94,fg73r834,fg73r567,fg73r843,fg73r566,fg73r419,fg73r189,fg73r728,fg73r599,fg73r725,fg73r609,fg73r752,fg73r553,fg73r753],[5,1850368,-1685504,1850368,1685504,1685504,121450,3700736,1765518,164864,152110,6745,108535,1685504,325444]⟩,⟨[fg73r724,fg73r866,fg73r730,fg73r189,fg73r553,fg73r55,fg73r731,fg73r756,fg73r868,fg73r540,fg73r726,fg73r737,fg73r755,fg73r758],[1,925184,24290,1077248,2154496,773120,296808,773120,925184,30422,1349,21707,73332,304128]⟩,⟨[fg73r724,fg73r834,fg73r730,fg73r23,fg73r763,fg73r869,fg73r731,fg73r833,fg73r832,fg73r540,fg73r726,fg73r737,fg73r623,fg73r755],[3,2319360,72870,5855232,4410368,4106240,2031160,874496,304128,91266,4047,65121,304128,-359844]⟩,⟨[fg73r724,fg73r730,fg73r834,fg73r566,fg73r731,fg73r757,fg73r765,fg73r44,fg73r172,fg73r540,fg73r726,fg73r737,fg73r833,fg73r755],[1,24290,3231744,2458624,2451304,304128,2458624,304128,304128,30422,1349,21707,1077248,-734604]⟩,⟨[fg73r724,fg73r566,fg73r730,fg73r834,fg73r757,fg73r833,fg73r731,fg73r765,fg73r44,fg73r117,fg73r540,fg73r726,fg73r737,fg73r755],[1,2458624,24290,3231744,304128,1077248,2451304,2458624,304128,304128,30422,1349,21707,-734604]⟩,⟨[fg73r724,fg73r566,fg73r158,fg73r834,fg73r731,fg73r55,fg73r730,fg73r757,fg73r553,fg73r540,fg73r726,fg73r737,fg73r842,fg73r755],[1,2927616,-1077248,773120,1843048,3700736,24290,1850368,304128,30422,1349,21707,773120,-119948]⟩,⟨[fg73r724,fg73r834,fg73r730,fg73r840,fg73r23,fg73r869,fg73r419,fg73r566,fg73r833,fg73r832,fg73r725,fg73r726,fg73r766,fg73r739],[1,773120,16970,513280,1438464,925184,7320,614656,462592,101376,30422,1349,21707,119948]⟩,⟨[fg73r724,fg73r730,fg73r23,fg73r189,fg73r834,fg73r731,fg73r757,fg73r172,fg73r725,fg73r726,fg73r766,fg73r833,fg73r739],[3,72870,6463488,4917248,2319360,2436664,912384,912384,91266,4047,65121,773120,359844]⟩,⟨[fg73r724,fg73r566,fg73r730,fg73r44,fg73r757,fg73r834,fg73r731,fg73r833,fg73r769,fg73r117,fg73r725,fg73r726,fg73r766,fg73r739],[1,2458624,24290,304128,304128,3231744,2451304,1077248,2458624,304128,30422,1349,21707,734604]⟩,⟨[fg73r724,fg73r419,fg73r767,fg73r768,fg73r834,fg73r23,fg73r189,fg73r832,fg73r599,fg73r725,fg73r726,fg73r766,fg73r55,fg73r730],[1,7320,925184,111348,-152064,2002432,1077248,152064,152064,30422,1349,21707,773120,16970]⟩,⟨[fg73r724,fg73r840,fg73r711,fg73r870,fg73r833,fg73r44,fg73r419,fg73r730,fg73r832,fg73r725,fg73r726,fg73r766,fg73r869,fg73r739],[1,354816,545024,228096,76032,126976,7320,16970,101376,30422,1349,21707,925184,119948]⟩,⟨[fg73r724,fg73r775,fg73r833,fg73r55,fg73r832,fg73r731,fg73r834,fg73r730,fg73r711,fg73r566,fg73r725,fg73r726,fg73r729,fg73r553],[27,3238596,6020096,33306624,1799168,16455672,16261120,655830,4613120,35105792,821394,36423,586089,2813952]⟩,⟨[fg73r724,fg73r55,fg73r834,fg73r189,fg73r680,fg73r840,fg73r871,fg73r94,fg73r566,fg73r567,fg73r832,fg73r725,fg73r726,fg73r778,fg73r845],[5,1178624,-1685504,2522112,-121450,1178624,325444,1850368,2864128,1850368,506880,152110,6745,108535,-1886968]⟩,⟨[fg73r724,fg73r567,fg73r832,fg73r680,fg73r834,fg73r189,fg73r94,fg73r845,fg73r566,fg73r115,fg73r540,fg73r726,fg73r778,fg73r872],[5,1850368,1685504,-121450,-1685504,3700736,1850368,-1886968,1685504,3535872,152110,6745,108535,325444]⟩,⟨[fg73r724,fg73r873,fg73r55,fg73r833,fg73r680,fg73r566,fg73r834,fg73r845,fg73r711,fg73r832,fg73r725,fg73r726,fg73r778,fg73r553],[27,3238596,33306624,6020096,-655830,35105792,16261120,16455672,4613120,1799168,821394,36423,586089,2813952]⟩,⟨[fg73r724,fg73r55,fg73r682,fg73r189,fg73r874,fg73r840,fg73r834,fg73r94,fg73r566,fg73r567,fg73r832,fg73r725,fg73r726,fg73r778,fg73r777],[15,3535872,121450,7566336,976332,3535872,-5056512,5551104,8592384,5551104,1520640,456330,20235,325605,-5539454]⟩,⟨[fg73r724,fg73r682,fg73r55,fg73r832,fg73r189,fg73r834,fg73r711,fg73r94,fg73r566,fg73r840,fg73r567,fg73r540,fg73r851,fg73r778,fg73r777],[3,24290,186464,304128,2554688,-490592,650888,719688,677056,186464,719688,91266,4047,65121,-66470]⟩,⟨[fg73r724,fg73r776,fg73r777,fg73r55,fg73r833,fg73r834,fg73r566,fg73r730,fg73r711,fg73r832,fg73r725,fg73r726,fg73r778,fg73r553],[27,3238596,16455672,33306624,6020096,16261120,35105792,655830,4613120,1799168,821394,36423,586089,2813952]⟩,⟨[fg73r724,fg73r832,fg73r834,fg73r189,fg73r55,fg73r846,fg73r833,fg73r94,fg73r566,fg73r567,fg73r115,fg73r725,fg73r726,fg73r778,fg73r847],[3,816036,160296,788488,1952664,72870,325444,719688,2768700,719688,1535724,91266,4047,65121,17890]⟩,⟨[fg73r759,fg73r674,fg73r839,fg73r566,fg73r567,fg73r419,fg73r94,fg73r623,fg73r832,fg73r115,fg73r725,fg73r726,fg73r727,fg73r728],[5,7247,3400192,3089920,3710464,246950,3710464,310272,3400192,7110656,304980,6035,218705,3594014]⟩,⟨[fg73r759,fg73r567,fg73r613,fg73r566,fg73r623,fg73r419,fg73r94,fg73r832,fg73r839,fg73r115,fg73r725,fg73r609,fg73r729,fg73r728],[5,3710464,663362,3089920,310272,246950,3710464,3400192,3400192,7110656,304980,6035,218705,3594014]⟩,⟨[fg73r759,fg73r832,fg73r613,fg73r730,fg73r566,fg73r839,fg73r94,fg73r567,fg73r623,fg73r115,fg73r725,fg73r726,fg73r729,fg73r848],[5,3400192,663362,246950,3089920,3400192,3710464,3710464,310272,7110656,304980,6035,218705,3840964]⟩,⟨[fg73r759,fg73r567,fg73r586,fg73r623,fg73r55,fg73r849,fg73r419,fg73r94,fg73r566,fg73r553,fg73r850,fg73r851,fg73r852,fg73r853,fg73r728],[3,1546240,231992,3092480,1546240,1700096,148170,1546240,1853952,1853952,1517108,3621,131223,182988,4876562]⟩,⟨[fg73r759,fg73r567,fg73r586,fg73r623,fg73r55,fg73r849,fg73r419,fg73r94,fg73r566,fg73r553,fg73r854,fg73r855,fg73r728,fg73r856,fg73r857],[3,1546240,231992,3092480,1546240,1700096,148170,1546240,1853952,1853952,131223,1696475,4876562,3621,182988]⟩,⟨[fg73r759,fg73r567,fg73r586,fg73r623,fg73r55,fg73r858,fg73r419,fg73r94,fg73r566,fg73r553,fg73r728,fg73r849,fg73r856,fg73r853,fg73r742],[3,1546240,231992,3092480,1546240,1513487,148170,1546240,1853952,1853952,4876562,1700096,3621,182988,131223]⟩,⟨[fg73r759,fg73r567,fg73r586,fg73r55,fg73r849,fg73r566,fg73r94,fg73r730,fg73r553,fg73r859,fg73r643,fg73r856,fg73r853,fg73r585,fg73r848],[3,1546240,231992,346698,580278,1853952,1546240,148170,1160556,131223,1892938,3621,182988,346698,545460]⟩,⟨[fg73r759,fg73r832,fg73r115,fg73r566,fg73r567,fg73r419,fg73r94,fg73r623,fg73r728,fg73r834,fg73r540,fg73r726,fg73r860,fg73r615],[5,3400192,7110656,3089920,3710464,246950,3710464,310272,3594014,-3400192,304980,6035,218705,663362]⟩,⟨[fg73r759,fg73r747,fg73r567,fg73r834,fg73r843,fg73r745,fg73r419,fg73r94,fg73r23,fg73r728,fg73r117,fg73r725,fg73r726,fg73r746,fg73r566],[1,38784,734336,-656768,656768,128794,49390,734336,734336,672262,617984,60996,1207,43741,656768]⟩,⟨[fg73r759,fg73r747,fg73r158,fg73r55,fg73r745,fg73r731,fg73r730,fg73r566,fg73r553,fg73r725,fg73r726,fg73r746,fg73r842,fg73r834],[1,3710464,-617984,5874688,-238374,3684364,49390,4328448,617984,60996,1207,43741,1546240,1546240]⟩,⟨[fg73r759,fg73r94,fg73r834,fg73r567,fg73r623,fg73r419,fg73r566,fg73r728,fg73r832,fg73r115,fg73r540,fg73r851,fg73r778,fg73r861],[5,3710464,-3400192,3710464,310272,246950,3089920,3594014,3400192,7110656,304980,6035,218705,663362]⟩]
private theorem fg73k20:WidePrice73.allOkay73 14 fg73c20=true:=by decide +kernel
@[reducible] private noncomputable def fg73c21:List FQ.C:=[⟨[fg73r759,fg73r730,fg73r834,fg73r21,fg73r863,fg73r566,fg73r731,fg73r109,fg73r23,fg73r832,fg73r725,fg73r609,fg73r752,fg73r753],[3,148170,-617984,6492672,5256704,1853952,539684,617984,10513408,617984,182988,3621,131223,599054]⟩,⟨[fg73r759,fg73r730,fg73r834,fg73r172,fg73r55,fg73r750,fg73r731,fg73r23,fg73r189,fg73r725,fg73r609,fg73r752,fg73r865,fg73r753],[1,49390,1546240,617984,1546240,3710464,3684364,4328448,4328448,60996,1207,43741,1546240,-238374]⟩,⟨[fg73r759,fg73r566,fg73r834,fg73r55,fg73r762,fg73r731,fg73r158,fg73r730,fg73r553,fg73r725,fg73r609,fg73r752,fg73r842,fg73r753],[1,617984,1546240,2164224,3710464,3684364,3092480,49390,617984,60996,1207,43741,1546240,-238374]⟩,⟨[fg73r759,fg73r866,fg73r730,fg73r189,fg73r553,fg73r55,fg73r731,fg73r756,fg73r868,fg73r540,fg73r726,fg73r737,fg73r755,fg73r758],[1,1855232,49390,617984,4328448,1546240,591884,1546240,1855232,60996,1207,43741,148186,617984]⟩,⟨[fg73r759,fg73r763,fg73r840,fg73r869,fg73r755,fg73r23,fg73r419,fg73r55,fg73r834,fg73r756,fg73r832,fg73r540,fg73r726,fg73r737],[12,7136328,1375708,7415808,2740143,49469440,592680,18554880,-3847644,22402524,2471936,731952,14484,524892]⟩,⟨[fg73r759,fg73r566,fg73r158,fg73r834,fg73r731,fg73r55,fg73r730,fg73r757,fg73r553,fg73r540,fg73r726,fg73r737,fg73r842,fg73r755],[1,4328448,-617984,1546240,3684364,5874688,49390,3710464,617984,60996,1207,43741,1546240,-238374]⟩,⟨[fg73r759,fg73r730,fg73r765,fg73r600,fg73r731,fg73r758,fg73r23,fg73r835,fg73r836,fg73r540,fg73r726,fg73r737,fg73r566,fg73r755],[1,49390,2060800,721408,3477516,1339392,2267648,308992,308992,60996,1207,43741,2060800,-753574]⟩,⟨[fg73r759,fg73r600,fg73r758,fg73r730,fg73r731,fg73r23,fg73r765,fg73r835,fg73r836,fg73r540,fg73r726,fg73r737,fg73r566,fg73r755],[1,721408,1339392,49390,3477516,2267648,2060800,308992,308992,60996,1207,43741,2060800,-753574]⟩,⟨[fg73r759,fg73r834,fg73r730,fg73r23,fg73r763,fg73r869,fg73r731,fg73r833,fg73r172,fg73r725,fg73r726,fg73r766,fg73r739],[3,4638720,148170,12985344,5254144,3400192,4868132,1546240,1853952,182988,3621,131223,715122]⟩,⟨[fg73r759,fg73r730,fg73r23,fg73r566,fg73r834,fg73r731,fg73r769,fg73r757,fg73r172,fg73r725,fg73r726,fg73r766,fg73r833,fg73r739],[1,49390,1701376,2627072,4173312,3374092,2627072,617984,617984,60996,1207,43741,1391104,895142]⟩,⟨[fg73r759,fg73r419,fg73r767,fg73r768,fg73r834,fg73r23,fg73r189,fg73r832,fg73r599,fg73r725,fg73r726,fg73r766,fg73r55,fg73r730],[1,26100,1855232,225434,-308992,4019456,617984,308992,308992,60996,1207,43741,1546240,23290]⟩,⟨[fg73r759,fg73r55,fg73r730,fg73r158,fg73r731,fg73r566,fg73r834,fg73r757,fg73r553,fg73r725,fg73r726,fg73r766,fg73r842,fg73r739],[1,5874688,49390,-617984,3684364,4328448,1546240,3710464,617984,60996,1207,43741,1546240,238374]⟩,⟨[fg73r759,fg73r775,fg73r833,fg73r55,fg73r600,fg73r731,fg73r834,fg73r730,fg73r711,fg73r566,fg73r725,fg73r726,fg73r729,fg73r553],[3,715122,461568,2782208,233344,3632164,1384704,148170,2087296,2782208,182988,3621,131223,1853952]⟩,⟨[fg73r759,fg73r832,fg73r834,fg73r623,fg73r680,fg73r871,fg73r94,fg73r566,fg73r567,fg73r115,fg73r725,fg73r726,fg73r778,fg73r845],[5,3400192,-3400192,310272,-246950,663362,3710464,3089920,3710464,7110656,304980,6035,218705,-3840964]⟩,⟨[fg73r759,fg73r567,fg73r832,fg73r680,fg73r834,fg73r623,fg73r94,fg73r845,fg73r566,fg73r115,fg73r540,fg73r726,fg73r778,fg73r872],[5,3710464,3400192,-246950,-3400192,310272,3710464,-3840964,3089920,7110656,304980,6035,218705,663362]⟩,⟨[fg73r759,fg73r873,fg73r55,fg73r833,fg73r680,fg73r566,fg73r834,fg73r845,fg73r711,fg73r600,fg73r725,fg73r726,fg73r778,fg73r553],[3,715122,2782208,461568,-148170,2782208,1384704,3632164,2087296,233344,182988,3621,131223,1853952]⟩,⟨[fg73r759,fg73r832,fg73r682,fg73r623,fg73r874,fg73r834,fg73r94,fg73r566,fg73r567,fg73r115,fg73r725,fg73r726,fg73r778,fg73r777],[15,10200576,246950,930816,1990086,-10200576,11131392,9269760,11131392,21331968,914940,18105,656115,-11275942]⟩,⟨[fg73r759,fg73r777,fg73r55,fg73r832,fg73r189,fg73r834,fg73r711,fg73r94,fg73r566,fg73r730,fg73r567,fg73r540,fg73r851,fg73r778,fg73r840],[3,-181820,360752,617984,514464,-978736,1326724,1430244,1339488,148170,1430244,182988,3621,131223,360752]⟩,⟨[fg73r759,fg73r776,fg73r777,fg73r55,fg73r833,fg73r834,fg73r566,fg73r730,fg73r711,fg73r600,fg73r725,fg73r726,fg73r778,fg73r553],[3,715122,3632164,2782208,461568,1384704,2782208,148170,2087296,233344,182988,3621,131223,1853952]⟩,⟨[fg73r759,fg73r832,fg73r834,fg73r189,fg73r711,fg73r846,fg73r94,fg73r566,fg73r567,fg73r115,fg73r725,fg73r726,fg73r778,fg73r847],[3,978736,-978736,875216,1326724,148170,1430244,978736,1430244,1082256,182988,3621,131223,33650]⟩,⟨[fg73r770,fg73r536,fg73r875,fg73r548,fg73r372,fg73r623,fg73r419,fg73r14,fg73r55,fg73r553,fg73r669,fg73r540,fg73r609,fg73r676,fg73r842],[1,-2806584864,1731899392,2400796672,4132696064,2284503040,44119437,1431799808,4985399296,116293632,276301824,65159508,2704682,48127382,1731899392]⟩,⟨[fg73r770,fg73r567,fg73r876,fg73r548,fg73r536,fg73r419,fg73r14,fg73r537,fg73r877,fg73r539,fg73r115,fg73r540,fg73r609,fg73r676,fg73r538],[5,1431799808,5727199232,5727199232,3217371488,220597185,5727199232,4364097536,2863599616,1381509120,480886784,325797540,13523410,240636910,1912686592]⟩,⟨[fg73r770,fg73r877,fg73r548,fg73r536,fg73r669,fg73r419,fg73r14,fg73r832,fg73r55,fg73r189,fg73r567,fg73r540,fg73r609,fg73r676,fg73r876],[1,1181589504,2401943552,2507700704,276301824,44119437,841578496,38764544,1521600512,1146880,590221312,65159508,2704682,48127382,2401943552]⟩,⟨[fg73r770,fg73r877,fg73r548,fg73r536,fg73r419,fg73r14,fg73r537,fg73r189,fg73r771,fg73r669,fg73r540,fg73r609,fg73r676,fg73r567,fg73r876],[3,2100697088,4201394176,1165348256,132358311,4201394176,4913682432,1912686592,174440448,1003345920,195478524,8114046,144382146,94005248,4201394176]⟩,⟨[fg73r770,fg73r877,fg73r548,fg73r536,fg73r419,fg73r189,fg73r567,fg73r14,fg73r537,fg73r771,fg73r669,fg73r540,fg73r609,fg73r676,fg73r876],[3,2100697088,4201394176,1165348256,132358311,1912686592,94005248,4201394176,4913682432,174440448,1003345920,195478524,8114046,144382146,4201394176]⟩,⟨[fg73r878,fg73r55,fg73r813,fg73r224,fg73r570,fg73r567,fg73r419,fg73r14,fg73r623,fg73r553,fg73r669,fg73r851,fg73r879,fg73r880,fg73r881],[1,2265861280,748582616,852703232,1492843384,79685336,44119437,1352114472,4366558368,116293632,276301824,65159508,2704682,48127382,795266716]⟩,⟨[fg73r878,fg73r567,fg73r613,fg73r623,fg73r55,fg73r419,fg73r14,fg73r224,fg73r813,fg73r553,fg73r669,fg73r851,fg73r879,fg73r882,fg73r881],[3,1731899392,59935592,7128301568,826210304,132358311,2563500032,2558109696,3738591232,348880896,828905472,195478524,8114046,144382146,5371486916]⟩,⟨[fg73r878,fg73r567,fg73r566,fg73r224,fg73r734,fg73r818,fg73r14,fg73r883,fg73r55,fg73r553,fg73r669,fg73r609,fg73r879,fg73r884,fg73r736],[3,1731899392,7128301568,7921157269,1765253995,1973337237,2563500032,132358311,4564801536,348880896,828905472,195478524,8114046,144382146,373210846]⟩,⟨[fg73r878,fg73r580,fg73r566,fg73r224,fg73r734,fg73r818,fg73r14,fg73r883,fg73r55,fg73r553,fg73r669,fg73r851,fg73r879,fg73r884,fg73r617],[1,1731899392,4685299712,5526884743,11118201,657779079,1431799808,44119437,4985399296,116293632,276301824,65159508,2704682,48127382,413053514]⟩,⟨[fg73r878,fg73r580,fg73r566,fg73r224,fg73r734,fg73r818,fg73r14,fg73r669,fg73r883,fg73r553,fg73r55,fg73r851,fg73r879,fg73r885,fg73r738],[1,1731899392,4685299712,5526884743,11118201,657779079,1431799808,276301824,44119437,116293632,4985399296,65159508,2704682,48127382,268671368]⟩,⟨[fg73r878,fg73r580,fg73r566,fg73r224,fg73r734,fg73r818,fg73r14,fg73r553,fg73r883,fg73r55,fg73r669,fg73r851,fg73r879,fg73r882,fg73r739],[1,1731899392,4685299712,5526884743,11118201,657779079,1431799808,116293632,44119437,4985399296,276301824,65159508,2704682,48127382,268671368]⟩,⟨[fg73r878,fg73r584,fg73r23,fg73r2,fg73r586,fg73r886,fg73r14,fg73r567,fg73r671,fg73r551,fg73r669,fg73r887,fg73r883,fg73r888,fg73r889],[1,852703232,4066369536,183805952,473407968,657779079,1064187904,183805952,1064187904,116293632,276301824,2704682,44119437,65159508,48127382]⟩]
private theorem fg73k21:WidePrice73.allOkay73 14 fg73c21=true:=by decide +kernel
@[reducible] private noncomputable def fg73c22:List FQ.C:=[⟨[fg73r878,fg73r584,fg73r671,fg73r172,fg73r566,fg73r886,fg73r14,fg73r224,fg73r586,fg73r669,fg73r887,fg73r883,fg73r888,fg73r890,fg73r889],[1,668897280,1731899392,116293632,4801593344,657779079,6533492736,4985399296,657213920,276301824,2704682,44119437,65159508,5101692928,48127382]⟩,⟨[fg73r878,fg73r551,fg73r586,fg73r224,fg73r667,fg73r886,fg73r14,fg73r553,fg73r623,fg73r887,fg73r883,fg73r888,fg73r585,fg73r599,fg73r889],[1,1731899392,657213920,852703232,276301824,657779079,1431799808,2700896256,2100697088,2704682,44119437,65159508,668897280,5101692928,48127382]⟩,⟨[fg73r878,fg73r252,fg73r566,fg73r55,fg73r224,fg73r886,fg73r14,fg73r567,fg73r553,fg73r669,fg73r887,fg73r883,fg73r888,fg73r586,fg73r889],[3,3738591232,7128301568,4564801536,5947820032,1973337237,2563500032,1731899392,348880896,828905472,8114046,132358311,195478524,239742368,144382146]⟩,⟨[fg73r878,fg73r668,fg73r567,fg73r224,fg73r23,fg73r886,fg73r172,fg73r14,fg73r883,fg73r761,fg73r566,fg73r851,fg73r879,fg73r891,fg73r745],[3,828905472,1731899392,1383018496,4913682432,1973337237,348880896,2563500032,132358311,3738591232,2563500032,195478524,8114046,144382146,59935592]⟩,⟨[fg73r878,fg73r747,fg73r567,fg73r55,fg73r883,fg73r886,fg73r14,fg73r745,fg73r553,fg73r669,fg73r851,fg73r879,fg73r891,fg73r623,fg73r566],[3,3738591232,1731899392,4564801536,132358311,1973337237,2563500032,59935592,348880896,828905472,195478524,8114046,144382146,5947820032,1180481536]⟩,⟨[fg73r878,fg73r224,fg73r623,fg73r762,fg73r55,fg73r886,fg73r14,fg73r883,fg73r553,fg73r669,fg73r851,fg73r676,fg73r892,fg73r567,fg73r753],[3,2558109696,7128301568,3738591232,4564801536,1973337237,2563500032,132358311,348880896,828905472,195478524,8114046,144382146,1731899392,59935592]⟩,⟨[fg73r878,fg73r566,fg73r883,fg73r667,fg73r886,fg73r14,fg73r757,fg73r893,fg73r553,fg73r666,fg73r609,fg73r879,fg73r885,fg73r224,fg73r755],[5,7158999040,220597185,8133749760,10216492963,7158999040,5076385792,1731899392,16848967680,6752240640,325797540,13523410,240636910,2882330624,-1343356840]⟩,⟨[fg73r773,fg73r674,fg73r839,fg73r224,fg73r567,fg73r419,fg73r94,fg73r623,fg73r832,fg73r115,fg73r725,fg73r726,fg73r727,fg73r728],[5,702171914,330659748864,324755051520,359512019968,20368639625,359512019968,330659748864,330659748864,690171768832,29547572480,589467730,21189618590,350654237308]⟩,⟨[fg73r773,fg73r567,fg73r613,fg73r224,fg73r623,fg73r419,fg73r94,fg73r832,fg73r839,fg73r115,fg73r725,fg73r609,fg73r729,fg73r728],[5,359512019968,64271027684,324755051520,330659748864,20368639625,359512019968,330659748864,330659748864,690171768832,29547572480,589467730,21189618590,350654237308]⟩,⟨[fg73r773,fg73r832,fg73r613,fg73r730,fg73r224,fg73r839,fg73r94,fg73r567,fg73r623,fg73r115,fg73r725,fg73r726,fg73r729,fg73r848],[5,330659748864,64271027684,20368639625,324755051520,330659748864,359512019968,359512019968,330659748864,690171768832,29547572480,589467730,21189618590,371022876933]⟩,⟨[fg73r773,fg73r567,fg73r586,fg73r623,fg73r55,fg73r849,fg73r419,fg73r94,fg73r224,fg73r553,fg73r850,fg73r851,fg73r852,fg73r853,fg73r728],[1,49858420736,7328855632,160078337024,49858420736,55109958144,4073727925,49858420736,64951010304,60361495552,49200443648,117893546,4237923718,5909514496,158306780492]⟩,⟨[fg73r773,fg73r567,fg73r586,fg73r623,fg73r55,fg73r849,fg73r419,fg73r94,fg73r224,fg73r553,fg73r854,fg73r855,fg73r728,fg73r856,fg73r857],[1,49858420736,7328855632,160078337024,49858420736,55109958144,4073727925,49858420736,64951010304,60361495552,4237923718,54992064598,158306780492,117893546,5909514496]⟩,⟨[fg73r773,fg73r567,fg73r586,fg73r623,fg73r55,fg73r858,fg73r419,fg73r94,fg73r224,fg73r553,fg73r728,fg73r849,fg73r856,fg73r853,fg73r742],[1,49858420736,7328855632,160078337024,49858420736,49082550102,4073727925,49858420736,64951010304,60361495552,158306780492,55109958144,117893546,5909514496,4237923718]⟩,⟨[fg73r773,fg73r567,fg73r586,fg73r623,fg73r849,fg73r731,fg73r94,fg73r55,fg73r224,fg73r553,fg73r740,fg73r730,fg73r741,fg73r894,fg73r742],[1,49858420736,7328855632,160078337024,55109958144,58059324159,49858420736,49858420736,64951010304,60361495552,117893546,4073727925,5909514496,55109958144,4237923718]⟩,⟨[fg73r773,fg73r567,fg73r586,fg73r623,fg73r849,fg73r224,fg73r94,fg73r730,fg73r553,fg73r859,fg73r643,fg73r856,fg73r853,fg73r584,fg73r848],[1,49858420736,7328855632,37482358392,18741179196,53511441724,49858420736,4073727925,60361495552,4237923718,61297989316,117893546,5909514496,11439568580,16905392625]⟩,⟨[fg73r773,fg73r832,fg73r567,fg73r862,fg73r224,fg73r419,fg73r94,fg73r623,fg73r728,fg73r834,fg73r540,fg73r726,fg73r860,fg73r615],[15,301807477760,388364291072,690171768832,284093385728,61105918875,1768707828736,1682151015424,1051962711924,-991979246592,88642717440,1768403190,63568855770,192813083052]⟩,⟨[fg73r773,fg73r834,fg73r895,fg73r172,fg73r745,fg73r419,fg73r94,fg73r23,fg73r862,fg73r55,fg73r224,fg73r725,fg73r726,fg73r746,fg73r761],[1,-31066526042,87442210124,60361495552,14296819092,4073727925,62133052084,295607411352,31066526042,25309158040,4589514752,5909514496,117893546,4237923718,29294969510]⟩,⟨[fg73r773,fg73r94,fg73r834,fg73r567,fg73r623,fg73r419,fg73r224,fg73r728,fg73r832,fg73r115,fg73r540,fg73r851,fg73r778,fg73r861],[5,359512019968,-330659748864,359512019968,330659748864,20368639625,324755051520,350654237308,330659748864,690171768832,29547572480,589467730,21189618590,64271027684]⟩,⟨[fg73r773,fg73r730,fg73r834,fg73r21,fg73r863,fg73r224,fg73r731,fg73r109,fg73r23,fg73r832,fg73r725,fg73r609,fg73r752,fg73r753],[3,12221183775,-60361495552,448725786624,509087282176,194853030912,53454981373,60361495552,1199259051008,60361495552,17728543488,353680638,12713771154,57980831164]⟩,⟨[fg73r773,fg73r224,fg73r834,fg73r55,fg73r762,fg73r731,fg73r158,fg73r730,fg73r553,fg73r725,fg73r609,fg73r752,fg73r842,fg73r753],[1,64951010304,149575262208,149575262208,359512019968,357209848575,359512019968,4073727925,60361495552,5909514496,117893546,4237923718,149575262208,-23096996460]⟩,⟨[fg73r773,fg73r553,fg73r730,fg73r600,fg73r758,fg73r731,fg73r224,fg73r866,fg73r868,fg73r540,fg73r726,fg73r737,fg73r755],[5,2099367577600,20368639625,149575262208,451382739968,888597669627,25604527104,898780049920,898780049920,29547572480,589467730,21189618590,-115484982300]⟩,⟨[fg73r773,fg73r866,fg73r757,fg73r731,fg73r553,fg73r55,fg73r224,fg73r756,fg73r868,fg73r540,fg73r726,fg73r737,fg73r755,fg73r730],[1,179756009984,60361495552,58059324159,419873515520,149575262208,4589514752,149575262208,179756009984,5909514496,117893546,4237923718,14296819092,4073727925]⟩,⟨[fg73r773,fg73r224,fg73r55,fg73r755,fg73r840,fg73r834,fg73r419,fg73r23,fg73r756,fg73r172,fg73r540,fg73r726,fg73r737,fg73r730],[1,64951010304,149575262208,21842006036,30180747776,-30180747776,2302171393,419873515520,179756009984,60361495552,5909514496,117893546,4237923718,1771556532]⟩,⟨[fg73r773,fg73r566,fg73r224,fg73r834,fg73r731,fg73r55,fg73r730,fg73r757,fg73r553,fg73r540,fg73r726,fg73r737,fg73r842,fg73r755],[1,359512019968,64951010304,149575262208,357209848575,509087282176,4073727925,359512019968,60361495552,5909514496,117893546,4237923718,149575262208,-23096996460]⟩,⟨[fg73r773,fg73r763,fg73r730,fg73r23,fg73r834,fg73r731,fg73r833,fg73r172,fg73r725,fg73r726,fg73r766,fg73r224,fg73r739],[1,60361495552,4073727925,419873515520,149575262208,157776165631,49858420736,60361495552,5909514496,117893546,4237923718,15092589568,23096996460]⟩,⟨[fg73r773,fg73r566,fg73r730,fg73r23,fg73r834,fg73r731,fg73r224,fg73r833,fg73r843,fg73r117,fg73r725,fg73r726,fg73r766,fg73r739],[3,90542243328,12221183775,1169078303232,448725786624,352605505789,105639264256,179756009984,90542243328,181084486656,17728543488,353680638,12713771154,69290989380]⟩,⟨[fg73r773,fg73r55,fg73r730,fg73r224,fg73r731,fg73r566,fg73r834,fg73r757,fg73r553,fg73r725,fg73r726,fg73r766,fg73r842,fg73r739],[1,509087282176,4073727925,64951010304,357209848575,359512019968,149575262208,359512019968,60361495552,5909514496,117893546,4237923718,149575262208,23096996460]⟩,⟨[fg73r773,fg73r832,fg73r834,fg73r623,fg73r680,fg73r871,fg73r94,fg73r224,fg73r567,fg73r115,fg73r725,fg73r726,fg73r778,fg73r845],[5,330659748864,-330659748864,330659748864,-20368639625,64271027684,359512019968,324755051520,359512019968,690171768832,29547572480,589467730,21189618590,-371022876933]⟩,⟨[fg73r773,fg73r567,fg73r832,fg73r680,fg73r834,fg73r623,fg73r94,fg73r845,fg73r224,fg73r115,fg73r540,fg73r726,fg73r778,fg73r872],[5,359512019968,330659748864,-20368639625,-330659748864,330659748864,359512019968,-371022876933,324755051520,690171768832,29547572480,589467730,21189618590,64271027684]⟩,⟨[fg73r773,fg73r623,fg73r680,fg73r834,fg73r23,fg73r845,fg73r833,fg73r224,fg73r115,fg73r832,fg73r725,fg73r726,fg73r778,fg73r873],[3,90542243328,-12221183775,448725786624,1078536059904,352605505789,179756009984,15097020928,90542243328,90542243328,17728543488,353680638,12713771154,69290989380]⟩,⟨[fg73r773,fg73r158,fg73r711,fg73r680,fg73r834,fg73r55,fg73r845,fg73r224,fg73r553,fg73r725,fg73r726,fg73r778,fg73r842,fg73r873],[3,-359512019968,359512019968,-12221183775,89213766656,89213766656,352605505789,194853030912,181084486656,17728543488,353680638,12713771154,89213766656,69290989380]⟩,⟨[fg73r773,fg73r832,fg73r682,fg73r623,fg73r874,fg73r834,fg73r94,fg73r224,fg73r567,fg73r115,fg73r725,fg73r726,fg73r778,fg73r777],[15,991979246592,20368639625,991979246592,192813083052,-991979246592,1078536059904,974265154560,1078536059904,2070515306496,88642717440,1768403190,63568855770,-1092699991174]⟩]
private theorem fg73k22:WidePrice73.allOkay73 14 fg73c22=true:=by decide +kernel
@[reducible] private noncomputable def fg73c23:List FQ.C:=[⟨[fg73r773,fg73r777,fg73r567,fg73r23,fg73r566,fg73r834,fg73r896,fg73r94,fg73r730,fg73r832,fg73r540,fg73r851,fg73r778,fg73r224,fg73r897],[9,160364944119,509087282176,1380343537664,181084486656,-181084486656,690171768832,509087282176,36663551325,181084486656,53185630464,1061041914,38141313462,75471810560,46670672948]⟩,⟨[fg73r773,fg73r898,fg73r682,fg73r623,fg73r834,fg73r777,fg73r566,fg73r55,fg73r553,fg73r540,fg73r851,fg73r778,fg73r842,fg73r897],[3,1078536059904,4073727925,194853030912,448725786624,1075703273650,883683028992,1527261846528,181084486656,17728543488,353680638,12713771154,448725786624,-69290989380]⟩,⟨[fg73r773,fg73r832,fg73r834,fg73r623,fg73r711,fg73r846,fg73r94,fg73r224,fg73r567,fg73r115,fg73r725,fg73r726,fg73r778,fg73r847],[3,95562205024,-95562205024,95562205024,128542055368,12221183775,138581978760,194853030912,138581978760,105602128416,17728543488,353680638,12713771154,4725253796]⟩,⟨[fg73r622,fg73r586,fg73r623,fg73r567,fg73r826,fg73r419,fg73r94,fg73r566,fg73r677,fg73r115,fg73r899,fg73r786,fg73r900,fg73r626],[1,357800468,55024640,501642752,115535488,28936558,501642752,407117312,462141952,963784704,73482485,29829564,42053003,487605816]⟩,⟨[fg73r622,fg73r586,fg73r623,fg73r567,fg73r826,fg73r419,fg73r94,fg73r566,fg73r677,fg73r115,fg73r788,fg73r901,fg73r626,fg73r790],[1,357800468,55024640,501642752,115535488,28936558,501642752,407117312,462141952,963784704,29829564,115535488,487605816,42053003]⟩,⟨[fg73r622,fg73r586,fg73r623,fg73r567,fg73r791,fg73r419,fg73r94,fg73r566,fg73r832,fg73r115,fg73r626,fg73r902,fg73r787,fg73r642],[1,357800468,55024640,501642752,73482485,28936558,501642752,407117312,462141952,963784704,487605816,115535488,42053003,29829564]⟩,⟨[fg73r622,fg73r586,fg73r189,fg73r567,fg73r643,fg73r826,fg73r629,fg73r94,fg73r566,fg73r677,fg73r115,fg73r628,fg73r900,fg73r642],[3,485541524,716715900,1210998316,1469649700,126159009,213952518,1210998316,504636036,504636036,245984652,86809674,126159009,89488692]⟩,⟨[fg73r622,fg73r586,fg73r623,fg73r567,fg73r826,fg73r677,fg73r94,fg73r566,fg73r628,fg73r115,fg73r903,fg73r540,fg73r900,fg73r793],[1,357800468,55024640,501642752,115535488,462141952,501642752,407117312,28936558,963784704,29829564,16006207,26046796,516542374]⟩,⟨[fg73r622,fg73r55,fg73r23,fg73r189,fg73r698,fg73r629,fg73r716,fg73r628,fg73r835,fg73r836,fg73r540,fg73r637,fg73r660,fg73r658],[1,1042786304,2930854912,829758464,521393152,1450527834,521393152,28936558,211320576,211320576,42053003,29829564,944034304,-161371259]⟩,⟨[fg73r622,fg73r698,fg73r660,fg73r628,fg73r629,fg73r55,fg73r837,fg73r23,fg73r835,fg73r836,fg73r540,fg73r637,fg73r712,fg73r658],[9,9385076736,3803770368,260429022,9926391594,7064123392,3532061696,29909755904,1901885184,1901885184,378477027,268466076,3128358912,-1452341331]⟩,⟨[fg73r622,fg73r189,fg73r626,fg73r838,fg73r55,fg73r419,fg73r698,fg73r659,fg73r835,fg73r836,fg73r540,fg73r637,fg73r23,fg73r658],[1,829758464,408604216,422641152,1042786304,28936558,-422641152,1888068608,211320576,211320576,42053003,29829564,2930854912,310645893]⟩,⟨[fg73r622,fg73r659,fg73r698,fg73r566,fg73r838,fg73r658,fg73r419,fg73r23,fg73r835,fg73r836,fg73r540,fg73r637,fg73r55,fg73r626],[1,1888068608,-422641152,829758464,422641152,310645893,28936558,2101096448,211320576,211320576,42053003,29829564,1872544768,408604216]⟩,⟨[fg73r622,fg73r716,fg73r23,fg73r628,fg73r189,fg73r629,fg73r55,fg73r698,fg73r835,fg73r836,fg73r624,fg73r662,fg73r660,fg73r639],[1,521393152,2930854912,28936558,829758464,1450527834,1042786304,521393152,211320576,211320576,42053003,29829564,944034304,161371259]⟩,⟨[fg73r622,fg73r698,fg73r660,fg73r628,fg73r629,fg73r55,fg73r837,fg73r23,fg73r835,fg73r836,fg73r624,fg73r662,fg73r712,fg73r639],[9,9385076736,3803770368,260429022,9926391594,7064123392,3532061696,29909755904,1901885184,1901885184,378477027,268466076,3128358912,1452341331]⟩,⟨[fg73r622,fg73r189,fg73r626,fg73r838,fg73r55,fg73r419,fg73r698,fg73r663,fg73r835,fg73r836,fg73r624,fg73r662,fg73r23,fg73r664],[1,829758464,408604216,422641152,1042786304,28936558,-422641152,1888068608,211320576,211320576,42053003,29829564,2930854912,310645893]⟩,⟨[fg73r622,fg73r698,fg73r566,fg73r838,fg73r663,fg73r419,fg73r664,fg73r23,fg73r835,fg73r836,fg73r624,fg73r662,fg73r55,fg73r626],[1,-422641152,829758464,422641152,1888068608,28936558,310645893,2101096448,211320576,211320576,42053003,29829564,1872544768,408604216]⟩,⟨[fg73r665,fg73r809,fg73r536,fg73r904,fg73r23,fg73r419,fg73r14,fg73r905,fg73r548,fg73r669,fg73r540,fg73r609,fg73r537,fg73r673],[1,32207611206899200,-98766573490645000,32207611206899200,75320161641331200,2699205161424491,107527772848230400,32207611206899200,75320161641331200,21556275217216000,4328095883456650,3025407376533900,75320161641331200,107527772848230400]⟩,⟨[fg73r665,fg73r536,fg73r537,fg73r594,fg73r419,fg73r14,fg73r548,fg73r44,fg73r669,fg73r540,fg73r609,fg73r906,fg73r907],[1,-66558962283745800,107527772848230400,107527772848230400,2699205161424491,107527772848230400,150640323282662400,64415222413798400,21556275217216000,4328095883456650,3025407376533900,21556275217216000,21556275217216000]⟩,⟨[fg73r812,fg73r674,fg73r908,fg73r224,fg73r567,fg73r840,fg73r419,fg73r14,fg73r623,fg73r44,fg73r669,fg73r814,fg73r815,fg73r816],[1,100846912551130,47373084830305280,75862972141142016,51633619226178560,47373084830305280,2699205161424491,55894153622051840,103267238452357120,8521068791746560,21556275217216000,4328095883456650,3025407376533900,50269085405374778]⟩,⟨[fg73r812,fg73r567,fg73r558,fg73r224,fg73r623,fg73r44,fg73r419,fg73r14,fg73r832,fg73r908,fg73r539,fg73r115,fg73r814,fg73r817,fg73r816],[1,51633619226178560,9177069042152830,75862972141142016,103267238452357120,55894153622051840,2699205161424491,55894153622051840,47373084830305280,47373084830305280,21556275217216000,99006704056483840,4328095883456650,3025407376533900,50269085405374778]⟩,⟨[fg73r812,fg73r567,fg73r586,fg73r623,fg73r55,fg73r909,fg73r419,fg73r14,fg73r224,fg73r669,fg73r899,fg73r910,fg73r911,fg73r816],[3,107527772848230400,15378658845223400,473730848303052800,21809878455065600,118432712075763200,8097615484273473,215055545696460800,227588916423426048,64668825651648000,105448424425393250,9076222129601700,12984287650369950,340299595537345454]⟩,⟨[fg73r812,fg73r567,fg73r586,fg73r623,fg73r55,fg73r909,fg73r419,fg73r14,fg73r224,fg73r669,fg73r912,fg73r901,fg73r816,fg73r788],[3,107527772848230400,15378658845223400,473730848303052800,21809878455065600,118432712075763200,8097615484273473,215055545696460800,227588916423426048,64668825651648000,9076222129601700,118432712075763200,340299595537345454,12984287650369950]⟩,⟨[fg73r812,fg73r567,fg73r586,fg73r623,fg73r55,fg73r913,fg73r419,fg73r14,fg73r224,fg73r669,fg73r816,fg73r909,fg73r911,fg73r824],[3,107527772848230400,15378658845223400,473730848303052800,21809878455065600,105448424425393250,8097615484273473,215055545696460800,227588916423426048,64668825651648000,340299595537345454,118432712075763200,12984287650369950,9076222129601700]⟩,⟨[fg73r812,fg73r567,fg73r586,fg73r224,fg73r23,fg73r909,fg73r822,fg73r14,fg73r623,fg73r669,fg73r819,fg73r823,fg73r914,fg73r824],[3,107527772848230400,15378658845223400,227588916423426048,21809878455065600,118432712075763200,125333637281433873,215055545696460800,451920969847987200,64668825651648000,8097615484273473,12984287650369950,118432712075763200,9076222129601700]⟩,⟨[fg73r812,fg73r567,fg73r586,fg73r623,fg73r909,fg73r822,fg73r14,fg73r55,fg73r224,fg73r669,fg73r819,fg73r823,fg73r914,fg73r824],[3,107527772848230400,15378658845223400,473730848303052800,118432712075763200,125333637281433873,215055545696460800,21809878455065600,227588916423426048,64668825651648000,8097615484273473,12984287650369950,118432712075763200,9076222129601700]⟩,⟨[fg73r812,fg73r567,fg73r586,fg73r623,fg73r909,fg73r224,fg73r14,fg73r819,fg73r584,fg73r669,fg73r915,fg73r643,fg73r911,fg73r790],[3,107527772848230400,15378658845223400,295481453774810900,40212954039175050,160274097614370698,215055545696460800,8097615484273473,67314818809055350,64668825651648000,9076222129601700,89124697264120950,12984287650369950,35518178875266327]⟩,⟨[fg73r812,fg73r697,fg73r567,fg73r44,fg73r862,fg73r224,fg73r419,fg73r669,fg73r623,fg73r816,fg73r916,fg73r609,fg73r917,fg73r560],[1,14201781319577600,7100890659788800,42605343958732800,50213441094220800,25649531046921216,2699205161424491,21556275217216000,114628663508019200,55949797933205818,-50213441094220800,4328095883456650,3025407376533900,12017425306068350]⟩,⟨[fg73r812,fg73r224,fg73r916,fg73r567,fg73r623,fg73r862,fg73r419,fg73r14,fg73r816,fg73r44,fg73r669,fg73r814,fg73r918,fg73r647],[1,28489887310836736,-47373084830305280,4260534395873280,103267238452357120,47373084830305280,2699205161424491,8521068791746560,50269085405374778,8521068791746560,21556275217216000,4328095883456650,3025407376533900,9177069042152830]⟩,⟨[fg73r812,fg73r14,fg73r916,fg73r567,fg73r623,fg73r862,fg73r419,fg73r224,fg73r816,fg73r44,fg73r669,fg73r609,fg73r919,fg73r798],[1,8521068791746560,-47373084830305280,4260534395873280,103267238452357120,47373084830305280,2699205161424491,28489887310836736,50269085405374778,8521068791746560,21556275217216000,4328095883456650,3025407376533900,9177069042152830]⟩,⟨[fg73r812,fg73r224,fg73r916,fg73r653,fg73r822,fg73r14,fg73r23,fg73r819,fg73r669,fg73r814,fg73r825,fg73r865,fg73r652],[1,75862972141142016,107527772848230400,258168096130892800,256833424790272091,107527772848230400,301280646565324800,2699205161424491,21556275217216000,4328095883456650,3025407376533900,107527772848230400,-16639740570936450]⟩,⟨[fg73r812,fg73r916,fg73r623,fg73r649,fg73r866,fg73r419,fg73r224,fg73r653,fg73r44,fg73r669,fg73r814,fg73r825,fg73r567,fg73r816],[1,-66558962283745800,215055545696460800,148496583412715000,66558962283745800,2699205161424491,75862972141142016,17522398715170800,343885990524057600,21556275217216000,4328095883456650,3025407376533900,107527772848230400,88640840312255818]⟩,⟨[fg73r812,fg73r669,fg73r916,fg73r224,fg73r920,fg73r419,fg73r14,fg73r23,fg73r819,fg73r866,fg73r814,fg73r825,fg73r652],[1,21556275217216000,-21556275217216000,75862972141142016,129084048065446400,1334671340620709,107527772848230400,301280646565324800,1364533820803782,21556275217216000,4328095883456650,3025407376533900,15631271445425150]⟩]
private theorem fg73k23:WidePrice73.allOkay73 14 fg73c23=true:=by decide +kernel
@[reducible] private noncomputable def fg73c24:List FQ.C:=[⟨[fg73r812,fg73r567,fg73r224,fg73r94,fg73r419,fg73r44,fg73r867,fg73r816,fg73r669,fg73r814,fg73r825,fg73r916,fg73r652],[1,193752873717094400,549593820444194816,86225100868864000,2699205161424491,236865424151526400,236865424151526400,429253764047817018,21556275217216000,4328095883456650,3025407376533900,-236865424151526400,80236696287610750]⟩,⟨[fg73r812,fg73r916,fg73r655,fg73r623,fg73r822,fg73r14,fg73r55,fg73r566,fg73r819,fg73r669,fg73r814,fg73r825,fg73r842,fg73r652],[1,107527772848230400,258168096130892800,118975522575574016,256833424790272091,107527772848230400,301280646565324800,182305123989750784,2699205161424491,21556275217216000,4328095883456650,3025407376533900,107527772848230400,-16639740570936450]⟩,⟨[fg73r812,fg73r832,fg73r623,fg73r711,fg73r921,fg73r822,fg73r14,fg73r224,fg73r819,fg73r916,fg73r667,fg73r609,fg73r821,fg73r553,fg73r658],[9,21809878455065600,989559834089139200,344393196999756800,215055545696460800,762492246327092019,967749955634073600,467711203573817344,24292846452820419,623356758634316800,194006476954944000,38952862951109850,27228666388805100,322583318544691200,-149757665138428050]⟩,⟨[fg73r812,fg73r922,fg73r224,fg73r44,fg73r916,fg73r822,fg73r14,fg73r819,fg73r566,fg73r669,fg73r609,fg73r821,fg73r711,fg73r658],[3,64415222413798400,421341790140520448,258168096130892800,64415222413798400,254164082109030673,322583318544691200,8097615484273473,322583318544691200,64668825651648000,12984287650369950,9076222129601700,193752873717094400,-49919221712809350]⟩,⟨[fg73r812,fg73r819,fg73r840,fg73r921,fg73r822,fg73r14,fg73r224,fg73r837,fg73r23,fg73r669,fg73r609,fg73r821,fg73r916,fg73r658],[3,8097615484273473,64668825651648000,129084048065446400,254164082109030673,322583318544691200,679383084652488448,193626072098169600,1097468011794144000,64668825651648000,12984287650369950,9076222129601700,322583318544691200,-49919221712809350]⟩,⟨[fg73r812,fg73r224,fg73r923,fg73r916,fg73r921,fg73r822,fg73r14,fg73r924,fg73r819,fg73r669,fg73r609,fg73r821,fg73r566,fg73r658],[3,378229239706088448,107527772848230400,451920969847987200,193752873717094400,254164082109030673,322583318544691200,129337651303296000,8097615484273473,64668825651648000,12984287650369950,9076222129601700,796314166847744000,-49919221712809350]⟩,⟨[fg73r812,fg73r923,fg73r819,fg73r924,fg73r916,fg73r822,fg73r14,fg73r224,fg73r921,fg73r669,fg73r609,fg73r821,fg73r566,fg73r658],[3,107527772848230400,8097615484273473,129337651303296000,451920969847987200,254164082109030673,322583318544691200,378229239706088448,193752873717094400,64668825651648000,12984287650369950,9076222129601700,796314166847744000,-49919221712809350]⟩,⟨[fg73r812,fg73r921,fg73r623,fg73r916,fg73r822,fg73r14,fg73r224,fg73r819,fg73r711,fg73r669,fg73r814,fg73r925,fg73r893,fg73r639],[3,32461214444748800,322583318544691200,97383643334246400,254164082109030673,322583318544691200,163173694009627648,8097615484273473,145314655287820800,64668825651648000,12984287650369950,9076222129601700,15977003984524800,49919221712809350]⟩,⟨[fg73r812,fg73r803,fg73r921,fg73r669,fg73r623,fg73r822,fg73r14,fg73r224,fg73r819,fg73r711,fg73r893,fg73r916,fg73r814,fg73r817],[3,49919221712809350,32461214444748800,64668825651648000,322583318544691200,254164082109030673,322583318544691200,163173694009627648,8097615484273473,145314655287820800,15977003984524800,97383643334246400,12984287650369950,9076222129601700]⟩,⟨[fg73r812,fg73r44,fg73r916,fg73r623,fg73r926,fg73r14,fg73r804,fg73r862,fg73r224,fg73r567,fg73r669,fg73r814,fg73r919,fg73r927],[1,8521068791746560,-47373084830305280,103267238452357120,-2699205161424491,8521068791746560,9177069042152830,47373084830305280,28489887310836736,4260534395873280,21556275217216000,4328095883456650,3025407376533900,-52968290566799269]⟩,⟨[fg73r812,fg73r567,fg73r862,fg73r926,fg73r916,fg73r623,fg73r14,fg73r927,fg73r224,fg73r44,fg73r669,fg73r609,fg73r919,fg73r805],[1,4260534395873280,47373084830305280,-2699205161424491,-47373084830305280,103267238452357120,8521068791746560,-52968290566799269,28489887310836736,8521068791746560,21556275217216000,4328095883456650,3025407376533900,9177069042152830]⟩,⟨[fg73r812,fg73r623,fg73r926,fg73r667,fg73r916,fg73r927,fg73r14,fg73r224,fg73r832,fg73r553,fg73r666,fg73r814,fg73r919,fg73r921,fg73r806],[3,387252144196339200,-8097615484273473,322963723401465600,322583318544691200,254164082109030673,322583318544691200,98504868357979648,64668825651648000,451920969847987200,258294897749817600,12984287650369950,9076222129601700,129084048065446400,49919221712809350]⟩,⟨[fg73r812,fg73r926,fg73r623,fg73r668,fg73r916,fg73r23,fg73r927,fg73r14,fg73r921,fg73r711,fg73r224,fg73r814,fg73r919,fg73r806],[3,-8097615484273473,322583318544691200,64668825651648000,193245667241395200,63908015938099200,254164082109030673,322583318544691200,64415222413798400,129337651303296000,163173694009627648,12984287650369950,9076222129601700,49919221712809350]⟩,⟨[fg73r812,fg73r224,fg73r23,fg73r926,fg73r928,fg73r916,fg73r14,fg73r870,fg73r927,fg73r669,fg73r814,fg73r919,fg73r806],[1,32750421706710016,301280646565324800,-2699205161424491,96876436858547200,53763886424115200,107527772848230400,53763886424115200,149305651942041691,21556275217216000,4328095883456650,3025407376533900,16639740570936450]⟩,⟨[fg73r812,fg73r224,fg73r711,fg73r926,fg73r916,fg73r158,fg73r14,fg73r623,fg73r927,fg73r669,fg73r814,fg73r919,fg73r842,fg73r806],[3,227588916423426048,258168096130892800,-8097615484273473,64415222413798400,-386998540958489600,322583318544691200,258168096130892800,254164082109030673,64668825651648000,12984287650369950,9076222129601700,64415222413798400,49919221712809350]⟩,⟨[fg73r812,fg73r926,fg73r927,fg73r840,fg73r921,fg73r2,fg73r224,fg73r837,fg73r23,fg73r669,fg73r814,fg73r919,fg73r916,fg73r806],[3,-8097615484273473,254164082109030673,64668825651648000,129084048065446400,322583318544691200,195508106835451648,32334412825824000,936176352521798400,64668825651648000,12984287650369950,9076222129601700,322583318544691200,49919221712809350]⟩,⟨[fg73r812,fg73r929,fg73r927,fg73r923,fg73r916,fg73r566,fg73r921,fg73r14,fg73r926,fg73r669,fg73r814,fg73r919,fg73r924,fg73r224],[3,199676886851237400,121046157541539073,174086735131976200,252244082996749800,729755204563998200,127193911433348600,322583318544691200,-8097615484273473,64668825651648000,12984287650369950,9076222129601700,129337651303296000,178552352854851048]⟩,⟨[fg73r812,fg73r926,fg73r916,fg73r224,fg73r921,fg73r566,fg73r14,fg73r924,fg73r923,fg73r669,fg73r814,fg73r919,fg73r929,fg73r927],[3,-8097615484273473,252244082996749800,178552352854851048,127193911433348600,729755204563998200,322583318544691200,129337651303296000,174086735131976200,64668825651648000,12984287650369950,9076222129601700,199676886851237400,121046157541539073]⟩,⟨[fg73r812,fg73r44,fg73r930,fg73r623,fg73r807,fg73r14,fg73r916,fg73r862,fg73r224,fg73r567,fg73r669,fg73r814,fg73r919,fg73r931],[3,25563206375239680,2699205161424491,309801715357071360,27531207126458490,25563206375239680,-142119254490915840,142119254490915840,85469661932510208,12781603187619840,64668825651648000,12984287650369950,9076222129601700,-156205666538973316]⟩,⟨[fg73r812,fg73r930,fg73r862,fg73r623,fg73r916,fg73r44,fg73r14,fg73r224,fg73r931,fg73r567,fg73r669,fg73r609,fg73r919,fg73r932],[3,2699205161424491,142119254490915840,309801715357071360,-142119254490915840,25563206375239680,25563206375239680,85469661932510208,-156205666538973316,12781603187619840,64668825651648000,12984287650369950,9076222129601700,27531207126458490]⟩,⟨[fg73r812,fg73r808,fg73r931,fg73r921,fg73r224,fg73r916,fg73r14,fg73r893,fg73r819,fg73r711,fg73r623,fg73r669,fg73r814,fg73r919],[3,49919221712809350,254164082109030673,32461214444748800,163173694009627648,97383643334246400,322583318544691200,15977003984524800,8097615484273473,145314655287820800,322583318544691200,64668825651648000,12984287650369950,9076222129601700]⟩,⟨[fg73r812,fg73r916,fg73r623,fg73r711,fg73r783,fg73r921,fg73r862,fg73r224,fg73r567,fg73r14,fg73r669,fg73r814,fg73r919,fg73r641],[3,-24690652735013400,313453601982105600,47758641002848500,8097615484273473,22006024709339900,90708726863033100,114874164851053048,9129716562585600,132036148256039400,64668825651648000,12984287650369950,9076222129601700,3974151541679054]⟩]
private theorem fg73k24:WidePrice73.allOkay73 14 fg73c24=true:=by decide +kernel
@[reducible] private noncomputable def fg73c25:List FQ.C:=[⟨[fg73r564,fg73r224,fg73r573,fg73r933,fg73r712,fg73r714,fg73r575,fg73r907,fg73r698,fg73r934,fg73r935,fg73r540,fg73r581,fg73r566,fg73r602],[3,77056,19770,115584,730880,1500288,1453582,115584,2077056,115584,115584,23889,16356,1615872,-464385]⟩,⟨[fg73r564,fg73r224,fg73r714,fg73r712,fg73r698,fg73r575,fg73r573,fg73r933,fg73r907,fg73r934,fg73r935,fg73r540,fg73r581,fg73r566,fg73r602],[3,77056,1500288,730880,2077056,1453582,19770,115584,115584,115584,115584,23889,16356,1615872,-464385]⟩,⟨[fg73r564,fg73r224,fg73r933,fg73r698,fg73r712,fg73r575,fg73r717,fg73r573,fg73r907,fg73r934,fg73r935,fg73r568,fg73r605,fg73r566,fg73r583],[3,77056,115584,2077056,730880,1453582,1500288,19770,115584,115584,115584,23889,16356,1615872,464385]⟩,⟨[fg73r564,fg73r224,fg73r573,fg73r717,fg73r712,fg73r575,fg73r698,fg73r933,fg73r907,fg73r934,fg73r935,fg73r568,fg73r605,fg73r566,fg73r583],[3,77056,19770,1500288,730880,1453582,2077056,115584,115584,115584,115584,23889,16356,1615872,464385]⟩,⟨[fg73r724,fg73r586,fg73r189,fg73r567,fg73r840,fg73r936,fg73r419,fg73r94,fg73r566,fg73r55,fg73r832,fg73r937,fg73r851,fg73r852,fg73r938,fg73r728],[5,1301776,2522112,1850368,1178624,421376,121450,1850368,2864128,1178624,506880,269266,6745,108535,152110,1765518]⟩,⟨[fg73r724,fg73r586,fg73r189,fg73r567,fg73r840,fg73r936,fg73r419,fg73r94,fg73r566,fg73r55,fg73r832,fg73r854,fg73r939,fg73r728,fg73r940,fg73r857],[5,1301776,2522112,1850368,1178624,421376,121450,1850368,2864128,1178624,506880,108535,414631,1765518,6745,152110]⟩,⟨[fg73r724,fg73r586,fg73r189,fg73r567,fg73r840,fg73r941,fg73r419,fg73r94,fg73r566,fg73r55,fg73r832,fg73r728,fg73r936,fg73r940,fg73r938,fg73r742],[5,1301776,2522112,1850368,1178624,262521,121450,1850368,2864128,1178624,506880,1765518,421376,6745,152110,108535]⟩,⟨[fg73r724,fg73r586,fg73r189,fg73r567,fg73r840,fg73r936,fg73r55,fg73r94,fg73r566,fg73r730,fg73r832,fg73r942,fg73r851,fg73r540,fg73r938,fg73r848],[5,1301776,2522112,1850368,1178624,421376,1178624,1850368,2864128,121450,506880,108535,6745,56339,95771,1886968]⟩,⟨[fg73r724,fg73r834,fg73r730,fg73r943,fg73r833,fg73r731,fg73r594,fg73r623,fg73r832,fg73r944,fg73r540,fg73r726,fg73r737,fg73r553,fg73r755],[3,2319360,72870,3003648,925184,1828408,4156928,456192,456192,3003648,91266,4047,65121,5551104,-359844]⟩,⟨[fg73r724,fg73r834,fg73r763,fg73r922,fg73r730,fg73r731,fg73r711,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r869,fg73r755],[7,937984,8947712,937984,170030,3953624,3535872,1064448,1064448,212954,9443,151949,9416704,-839636]⟩,⟨[fg73r724,fg73r834,fg73r23,fg73r189,fg73r55,fg73r731,fg73r870,fg73r730,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r757,fg73r755],[1,386560,2154496,1381376,773120,1069928,386560,24290,152064,152064,30422,1349,21707,690688,-119948]⟩,⟨[fg73r724,fg73r730,fg73r840,fg73r833,fg73r731,fg73r55,fg73r837,fg73r23,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r834,fg73r755],[9,218610,1368576,2775552,5485224,6945280,4156928,23547392,1368576,1368576,273798,12141,195363,6958080,-1079532]⟩,⟨[fg73r724,fg73r189,fg73r728,fg73r924,fg73r55,fg73r419,fg73r834,fg73r756,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r23,fg73r755],[1,1381376,287158,304128,773120,24290,-304128,1381376,152064,152064,30422,1349,21707,2154496,225396]⟩,⟨[fg73r724,fg73r756,fg73r834,fg73r566,fg73r924,fg73r755,fg73r419,fg73r23,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r55,fg73r728],[1,1381376,-304128,1381376,304128,225396,24290,773120,152064,152064,30422,1349,21707,2154496,287158]⟩,⟨[fg73r724,fg73r730,fg73r866,fg73r945,fg73r731,fg73r566,fg73r946,fg73r769,fg73r868,fg73r725,fg73r726,fg73r766,fg73r947,fg73r739],[1,24290,76032,2623488,1843048,2002432,152064,1850368,76032,30422,1349,21707,925184,582540]⟩,⟨[fg73r724,fg73r832,fg73r189,fg73r834,fg73r419,fg73r553,fg73r55,fg73r943,fg73r767,fg73r944,fg73r725,fg73r726,fg73r766,fg73r768,fg73r730],[1,152064,1077248,-152064,7320,2002432,773120,1077248,925184,1077248,30422,1349,21707,111348,16970]⟩,⟨[fg73r724,fg73r870,fg73r55,fg73r730,fg73r922,fg73r731,fg73r566,fg73r834,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r757,fg73r739],[1,193280,2347776,24290,193280,1069928,1961216,386560,152064,152064,30422,1349,21707,690688,119948]⟩,⟨[fg73r724,fg73r730,fg73r840,fg73r833,fg73r731,fg73r55,fg73r837,fg73r23,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r834,fg73r739],[9,218610,1368576,2775552,5485224,6945280,4156928,23547392,1368576,1368576,273798,12141,195363,6958080,1079532]⟩,⟨[fg73r724,fg73r55,fg73r23,fg73r834,fg73r833,fg73r731,fg73r924,fg73r730,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r566,fg73r739],[3,3700736,937984,3231744,1381376,1828408,912384,72870,456192,456192,91266,4047,65121,5525504,359844]⟩,⟨[fg73r724,fg73r55,fg73r730,fg73r924,fg73r23,fg73r731,fg73r834,fg73r833,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r566,fg73r739],[3,3700736,72870,912384,937984,1828408,3231744,1381376,456192,456192,91266,4047,65121,5525504,359844]⟩,⟨[fg73r759,fg73r586,fg73r623,fg73r567,fg73r936,fg73r419,fg73r94,fg73r566,fg73r832,fg73r115,fg73r937,fg73r851,fg73r852,fg73r938,fg73r728],[5,2653448,310272,3710464,850048,246950,3710464,3089920,3400192,7110656,545068,6035,218705,304980,3594014]⟩,⟨[fg73r759,fg73r586,fg73r623,fg73r567,fg73r936,fg73r419,fg73r94,fg73r566,fg73r832,fg73r115,fg73r854,fg73r939,fg73r728,fg73r940,fg73r857],[5,2653448,310272,3710464,850048,246950,3710464,3089920,3400192,7110656,218705,844013,3594014,6035,304980]⟩,⟨[fg73r759,fg73r586,fg73r623,fg73r567,fg73r858,fg73r419,fg73r94,fg73r566,fg73r946,fg73r115,fg73r728,fg73r948,fg73r856,fg73r853,fg73r742],[5,2653448,310272,3710464,539033,246950,3710464,3089920,3400192,7110656,3594014,850048,6035,304980,218705]⟩,⟨[fg73r759,fg73r586,fg73r623,fg73r567,fg73r936,fg73r832,fg73r94,fg73r566,fg73r730,fg73r115,fg73r942,fg73r851,fg73r540,fg73r938,fg73r848],[5,2653448,310272,3710464,850048,3400192,3710464,3089920,246950,7110656,218705,6035,111047,193933,3840964]⟩,⟨[fg73r759,fg73r834,fg73r23,fg73r922,fg73r763,fg73r730,fg73r731,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r869,fg73r755],[1,773120,3555328,773120,3555328,49390,2138124,308992,308992,60996,1207,43741,2164224,-238374]⟩,⟨[fg73r759,fg73r834,fg73r23,fg73r189,fg73r55,fg73r731,fg73r870,fg73r730,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r757,fg73r755],[1,773120,4328448,1235968,1546240,2138124,773120,49390,308992,308992,60996,1207,43741,1391104,-238374]⟩,⟨[fg73r759,fg73r834,fg73r867,fg73r224,fg73r728,fg73r419,fg73r756,fg73r23,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r55,fg73r755],[1,-617984,617984,617984,594694,49390,2782208,4946432,308992,308992,60996,1207,43741,2782208,457178]⟩,⟨[fg73r759,fg73r189,fg73r728,fg73r924,fg73r55,fg73r419,fg73r834,fg73r756,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r23,fg73r755],[1,1235968,594694,617984,1546240,49390,-617984,2782208,308992,308992,60996,1207,43741,4328448,457178]⟩,⟨[fg73r759,fg73r756,fg73r834,fg73r566,fg73r924,fg73r755,fg73r419,fg73r23,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r55,fg73r728],[1,2782208,-617984,1235968,617984,457178,49390,3092480,308992,308992,60996,1207,43741,2782208,594694]⟩,⟨[fg73r759,fg73r832,fg73r189,fg73r834,fg73r419,fg73r553,fg73r55,fg73r943,fg73r767,fg73r944,fg73r725,fg73r726,fg73r766,fg73r768,fg73r730],[1,308992,617984,-308992,26100,4019456,1546240,2164224,1855232,2164224,60996,1207,43741,225434,23290]⟩,⟨[fg73r759,fg73r23,fg73r834,fg73r763,fg73r922,fg73r731,fg73r730,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r869,fg73r739],[1,3555328,773120,3555328,773120,2138124,49390,308992,308992,60996,1207,43741,2164224,238374]⟩,⟨[fg73r759,fg73r870,fg73r23,fg73r730,fg73r189,fg73r731,fg73r55,fg73r834,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r757,fg73r739],[1,773120,4328448,49390,1235968,2138124,1546240,773120,308992,308992,60996,1207,43741,1391104,238374]⟩]
private theorem fg73k25:WidePrice73.allOkay73 15 fg73c25=true:=by decide +kernel
@[reducible] private noncomputable def fg73c26:List FQ.C:=[⟨[fg73r759,fg73r834,fg73r867,fg73r224,fg73r728,fg73r419,fg73r767,fg73r23,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r55,fg73r768],[1,-617984,617984,617984,594694,49390,2782208,4946432,308992,308992,60996,1207,43741,2782208,457178]⟩,⟨[fg73r759,fg73r833,fg73r834,fg73r757,fg73r600,fg73r731,fg73r730,fg73r769,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r566,fg73r739],[1,540416,1621248,1468672,850688,5075468,49390,4328448,308992,308992,60996,1207,43741,4328448,1320486]⟩,⟨[fg73r759,fg73r189,fg73r728,fg73r924,fg73r55,fg73r419,fg73r834,fg73r767,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r23,fg73r768],[1,1235968,594694,617984,1546240,49390,-617984,2782208,308992,308992,60996,1207,43741,4328448,457178]⟩,⟨[fg73r759,fg73r769,fg73r833,fg73r600,fg73r757,fg73r730,fg73r731,fg73r834,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r566,fg73r739],[1,4328448,540416,850688,1468672,49390,5075468,1621248,308992,308992,60996,1207,43741,4328448,1320486]⟩,⟨[fg73r759,fg73r834,fg73r23,fg73r566,fg73r924,fg73r767,fg73r419,fg73r768,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r55,fg73r728],[1,-617984,3092480,1235968,617984,2782208,49390,457178,308992,308992,60996,1207,43741,2782208,594694]⟩,⟨[fg73r770,fg73r875,fg73r536,fg73r949,fg73r23,fg73r419,fg73r14,fg73r950,fg73r548,fg73r771,fg73r669,fg73r540,fg73r609,fg73r676,fg73r537,fg73r673],[1,381451264,-1456136736,381451264,1050348544,44119437,1431799808,381451264,1050348544,58146816,334448640,65159508,2704682,48127382,1350448128,1431799808]⟩,⟨[fg73r770,fg73r536,fg73r537,fg73r594,fg73r419,fg73r14,fg73r548,fg73r44,fg73r695,fg73r669,fg73r540,fg73r609,fg73r676,fg73r951,fg73r952],[1,-1074685472,1731899392,1548093440,44119437,1431799808,2100697088,762902528,116293632,276301824,65159508,2704682,48127382,276301824,276301824]⟩,⟨[fg73r878,fg73r674,fg73r953,fg73r224,fg73r567,fg73r954,fg73r419,fg73r14,fg73r623,fg73r946,fg73r539,fg73r44,fg73r851,fg73r879,fg73r880,fg73r881],[5,1080462,3738591232,4263516160,4132696064,2623762432,220597185,3026302976,6764894208,1114828800,1381509120,402540544,325797540,13523410,240636910,3967689884]⟩,⟨[fg73r878,fg73r623,fg73r94,fg73r955,fg73r224,fg73r954,fg73r567,fg73r419,fg73r44,fg73r953,fg73r946,fg73r669,fg73r851,fg73r676,fg73r882,fg73r881],[1,4218075968,551525312,2891964768,852703232,1287346656,1983325120,44119437,7388547648,1326111200,38764544,276301824,65159508,2704682,48127382,1950323884]⟩,⟨[fg73r878,fg73r567,fg73r613,fg73r224,fg73r954,fg73r956,fg73r419,fg73r14,fg73r946,fg73r953,fg73r539,fg73r23,fg73r851,fg73r676,fg73r882,fg73r881],[1,150049792,229159416,852703232,186507776,1691223552,44119437,1281750016,222965760,409473536,276301824,3978428416,65159508,2704682,48127382,117048556]⟩,⟨[fg73r878,fg73r567,fg73r613,fg73r224,fg73r623,fg73r946,fg73r419,fg73r14,fg73r957,fg73r953,fg73r539,fg73r669,fg73r851,fg73r676,fg73r882,fg73r881],[5,4132696064,722991192,4263516160,6764894208,712288256,220597185,3026302976,-3026302976,3738591232,777698304,603810816,325797540,13523410,240636910,3967689884]⟩,⟨[fg73r878,fg73r946,fg73r613,fg73r883,fg73r224,fg73r954,fg73r953,fg73r14,fg73r567,fg73r623,fg73r539,fg73r44,fg73r851,fg73r879,fg73r882,fg73r857],[5,1114828800,722991192,220597185,4263516160,2623762432,3738591232,3026302976,4132696064,6764894208,1381509120,402540544,325797540,13523410,240636910,4188287069]⟩,⟨[fg73r878,fg73r567,fg73r586,fg73r623,fg73r55,fg73r958,fg73r419,fg73r14,fg73r224,fg73r553,fg73r669,fg73r937,fg73r959,fg73r960,fg73r961,fg73r881],[3,1731899392,239742368,7128301568,826210304,1869295616,132358311,2563500032,2558109696,348880896,828905472,1673817092,8114046,144382146,195478524,5371486916]⟩,⟨[fg73r878,fg73r567,fg73r586,fg73r623,fg73r55,fg73r958,fg73r419,fg73r14,fg73r224,fg73r553,fg73r669,fg73r962,fg73r939,fg73r881,fg73r963,fg73r964],[3,1731899392,239742368,7128301568,826210304,1869295616,132358311,2563500032,2558109696,348880896,828905472,144382146,1861181570,5371486916,8114046,195478524]⟩,⟨[fg73r878,fg73r567,fg73r586,fg73r623,fg73r55,fg73r941,fg73r419,fg73r14,fg73r224,fg73r553,fg73r669,fg73r881,fg73r958,fg73r963,fg73r961,fg73r889],[3,1731899392,239742368,7128301568,826210304,1665703046,132358311,2563500032,2558109696,348880896,828905472,5371486916,1869295616,8114046,195478524,144382146]⟩,⟨[fg73r878,fg73r567,fg73r586,fg73r224,fg73r23,fg73r958,fg73r886,fg73r14,fg73r623,fg73r172,fg73r669,fg73r887,fg73r883,fg73r888,fg73r965,fg73r889],[3,1731899392,239742368,2558109696,1175091200,1869295616,1973337237,2563500032,6302091264,348880896,828905472,8114046,132358311,195478524,1869295616,144382146]⟩,⟨[fg73r878,fg73r567,fg73r586,fg73r623,fg73r958,fg73r886,fg73r14,fg73r55,fg73r224,fg73r553,fg73r669,fg73r887,fg73r883,fg73r888,fg73r965,fg73r889],[3,1731899392,239742368,7128301568,1869295616,1973337237,2563500032,826210304,2558109696,348880896,828905472,8114046,132358311,195478524,1869295616,144382146]⟩,⟨[fg73r878,fg73r567,fg73r586,fg73r623,fg73r958,fg73r224,fg73r14,fg73r883,fg73r584,fg73r669,fg73r966,fg73r643,fg73r963,fg73r961,fg73r553,fg73r857],[3,1731899392,239742368,3836978048,636739008,1738658240,2563500032,132358311,819451456,828905472,144382146,1645661760,8114046,195478524,348880896,573618795]⟩,⟨[fg73r878,fg73r946,fg73r567,fg73r539,fg73r967,fg73r224,fg73r419,fg73r669,fg73r623,fg73r881,fg73r968,fg73r609,fg73r879,fg73r969,fg73r615],[5,712288256,1106393088,777698304,3026302976,1237213184,220597185,603810816,6764894208,3967689884,-3738591232,325797540,13523410,240636910,722991192]⟩,⟨[fg73r878,fg73r968,fg73r895,fg73r224,fg73r745,fg73r886,fg73r14,fg73r23,fg73r967,fg73r883,fg73r172,fg73r669,fg73r851,fg73r879,fg73r891,fg73r761],[1,-150049792,1431799808,183805952,164303480,357679495,1131700224,4201394176,150049792,44119437,116293632,276301824,65159508,2704682,48127382,518847488]⟩,⟨[fg73r878,fg73r745,fg73r943,fg73r567,fg73r623,fg73r419,fg73r44,fg73r968,fg73r881,fg73r224,fg73r669,fg73r851,fg73r879,fg73r891,fg73r172,fg73r743],[1,447228536,2563500032,1431799808,2563500032,44119437,3489105920,-2563500032,4425101548,3879006208,276301824,65159508,2704682,48127382,116293632,3026302976]⟩,⟨[fg73r878,fg73r968,fg73r567,fg73r623,fg73r967,fg73r419,fg73r224,fg73r881,fg73r946,fg73r539,fg73r669,fg73r609,fg73r959,fg73r970,fg73r861],[5,-3738591232,1106393088,6764894208,3026302976,220597185,1237213184,3967689884,712288256,777698304,603810816,325797540,13523410,240636910,722991192]⟩,⟨[fg73r878,fg73r224,fg73r968,fg73r863,fg73r623,fg73r419,fg73r14,fg73r23,fg73r967,fg73r881,fg73r946,fg73r669,fg73r851,fg73r676,fg73r892,fg73r753],[1,261335040,-630132736,587927552,882636800,44119437,249063424,1514719232,591368192,558366956,38764544,276301824,65159508,2704682,48127382,173994616]⟩,⟨[fg73r878,fg73r883,fg73r623,fg73r668,fg73r968,fg73r23,fg73r886,fg73r14,fg73r971,fg73r711,fg73r224,fg73r946,fg73r609,fg73r879,fg73r885,fg73r755],[3,132358311,4411693056,828905472,3421593600,2780375040,4099341461,4295399424,1179295744,1774104576,1378813952,116293632,195478524,8114046,144382146,-806014104]⟩,⟨[fg73r878,fg73r55,fg73r763,fg73r946,fg73r934,fg73r968,fg73r886,fg73r14,fg73r883,fg73r774,fg73r539,fg73r115,fg73r609,fg73r879,fg73r885,fg73r755],[1,300099584,3279992832,4801593344,6533492736,1731899392,4121577863,1431799808,44119437,852703232,276301824,13735882752,65159508,2704682,48127382,-268671368]⟩,⟨[fg73r878,fg73r972,fg73r23,fg73r973,fg73r774,fg73r968,fg73r886,fg73r14,fg73r974,fg73r883,fg73r771,fg73r669,fg73r609,fg73r879,fg73r885,fg73r755],[1,133171712,4651543552,150049792,1335089408,799363840,2256506759,1431799808,782485760,44119437,58146816,334448640,65159508,2704682,48127382,-268671368]⟩,⟨[fg73r878,fg73r224,fg73r711,fg73r158,fg73r968,fg73r886,fg73r14,fg73r623,fg73r883,fg73r553,fg73r669,fg73r609,fg73r879,fg73r885,fg73r957,fg73r755],[3,2558109696,4132696064,-5707282432,1063002112,4099341461,4295399424,3232397312,132358311,348880896,828905472,195478524,8114046,144382146,1063002112,-806014104]⟩,⟨[fg73r878,fg73r883,fg73r954,fg73r971,fg73r886,fg73r2,fg73r224,fg73r837,fg73r23,fg73r946,fg73r669,fg73r609,fg73r879,fg73r885,fg73r968,fg73r755],[3,132358311,887052288,2066348032,4099341461,4295399424,1996780544,501672960,14790159360,116293632,828905472,195478524,8114046,144382146,5195698176,-806014104]⟩,⟨[fg73r878,fg73r923,fg73r883,fg73r975,fg73r566,fg73r886,fg73r14,fg73r968,fg73r764,fg73r771,fg73r669,fg73r609,fg73r879,fg73r885,fg73r971,fg73r755],[9,9854504960,397074933,6020075520,33359835136,4781008319,12886198272,10331645952,11275524096,523321344,3010037760,586435572,24342138,433146438,5450573824,400838712]⟩,⟨[fg73r878,fg73r968,fg73r566,fg73r971,fg73r755,fg73r886,fg73r14,fg73r975,fg73r923,fg73r771,fg73r669,fg73r609,fg73r879,fg73r885,fg73r764,fg73r883],[9,10331645952,33359835136,5450573824,400838712,4781008319,12886198272,6020075520,9854504960,523321344,3010037760,586435572,24342138,433146438,11275524096,397074933]⟩,⟨[fg73r878,fg73r971,fg73r623,fg73r968,fg73r886,fg73r14,fg73r224,fg73r883,fg73r711,fg73r553,fg73r669,fg73r851,fg73r879,fg73r976,fg73r893,fg73r739],[3,196135936,4295399424,588407808,4099341461,4295399424,1495107584,132358311,2440124928,348880896,828905472,195478524,8114046,144382146,433433088,806014104]⟩,⟨[fg73r878,fg73r775,fg73r971,fg73r669,fg73r623,fg73r886,fg73r14,fg73r224,fg73r883,fg73r711,fg73r893,fg73r968,fg73r851,fg73r879,fg73r882,fg73r553],[3,806014104,196135936,828905472,4295399424,4099341461,4295399424,1495107584,132358311,2440124928,433433088,588407808,195478524,8114046,144382146,348880896]⟩]
private theorem fg73k26:WidePrice73.allOkay73 15 fg73c26=true:=by decide +kernel
@[reducible] private noncomputable def fg73c27:List FQ.C:=[⟨[fg73r878,fg73r946,fg73r968,fg73r623,fg73r926,fg73r669,fg73r871,fg73r967,fg73r224,fg73r567,fg73r539,fg73r851,fg73r879,fg73r970,fg73r977],[5,712288256,-3738591232,6764894208,-220597185,603810816,722991192,3026302976,1237213184,1106393088,777698304,325797540,13523410,240636910,-4188287069]⟩,⟨[fg73r878,fg73r567,fg73r967,fg73r946,fg73r926,fg73r968,fg73r623,fg73r977,fg73r224,fg73r539,fg73r669,fg73r609,fg73r879,fg73r970,fg73r872],[5,1106393088,3026302976,712288256,-220597185,-3738591232,6764894208,-4188287069,1237213184,777698304,603810816,325797540,13523410,240636910,722991192]⟩,⟨[fg73r878,fg73r926,fg73r623,fg73r711,fg73r971,fg73r946,fg73r14,fg73r224,fg73r977,fg73r968,fg73r667,fg73r23,fg73r851,fg73r879,fg73r970,fg73r873],[3,-132358311,4964296704,668897280,1731899392,668897280,4295399424,826210304,4099341461,4526800896,828905472,6095996928,195478524,8114046,144382146,806014104]⟩,⟨[fg73r878,fg73r973,fg73r926,fg73r44,fg73r968,fg73r224,fg73r14,fg73r977,fg73r566,fg73r946,fg73r669,fg73r851,fg73r879,fg73r970,fg73r711,fg73r873],[3,1179295744,-132358311,3116103680,1063002112,4611211264,4295399424,4099341461,4411693056,116293632,828905472,195478524,8114046,144382146,2953400320,806014104]⟩,⟨[fg73r878,fg73r926,fg73r977,fg73r954,fg73r971,fg73r14,fg73r224,fg73r837,fg73r23,fg73r946,fg73r669,fg73r851,fg73r879,fg73r970,fg73r968,fg73r873],[3,-132358311,4099341461,887052288,2066348032,4295399424,8439879680,2649372672,16937859072,116293632,828905472,195478524,8114046,144382146,5195698176,806014104]⟩,⟨[fg73r878,fg73r224,fg73r977,fg73r968,fg73r971,fg73r975,fg73r923,fg73r14,fg73r926,fg73r771,fg73r669,fg73r851,fg73r879,fg73r970,fg73r566,fg73r873],[3,3758508032,4099341461,7202390016,3069693952,2006691840,2031998976,4295399424,-132358311,174440448,1003345920,195478524,8114046,144382146,12372781056,806014104]⟩,⟨[fg73r878,fg73r926,fg73r224,fg73r975,fg73r968,fg73r923,fg73r14,fg73r977,fg73r971,fg73r771,fg73r669,fg73r851,fg73r879,fg73r970,fg73r566,fg73r873],[3,-132358311,3758508032,2006691840,7202390016,2031998976,4295399424,4099341461,3069693952,174440448,1003345920,195478524,8114046,144382146,12372781056,806014104]⟩,⟨[fg73r878,fg73r946,fg73r930,fg73r623,fg73r874,fg73r669,fg73r968,fg73r967,fg73r224,fg73r567,fg73r539,fg73r851,fg73r879,fg73r970,fg73r978],[5,712288256,73532395,6764894208,722991192,603810816,-3738591232,3026302976,1237213184,1106393088,777698304,325797540,13523410,240636910,-4114754674]⟩,⟨[fg73r878,fg73r930,fg73r967,fg73r946,fg73r623,fg73r968,fg73r711,fg73r224,fg73r978,fg73r567,fg73r669,fg73r609,fg73r959,fg73r970,fg73r897],[7,102945353,4547903488,271351808,9367158784,-4819255296,518465536,1421019136,-4931111686,926791680,1934112768,456116556,18932774,336891674,856648008]⟩,⟨[fg73r878,fg73r776,fg73r978,fg73r971,fg73r224,fg73r968,fg73r14,fg73r893,fg73r883,fg73r711,fg73r623,fg73r669,fg73r851,fg73r879,fg73r970,fg73r553],[3,806014104,4099341461,196135936,1495107584,588407808,4295399424,433433088,132358311,2440124928,4295399424,828905472,195478524,8114046,144382146,348880896]⟩,⟨[fg73r878,fg73r946,fg73r968,fg73r623,fg73r711,fg73r846,fg73r971,fg73r967,fg73r224,fg73r567,fg73r14,fg73r669,fg73r851,fg73r879,fg73r970,fg73r741],[7,271351808,-1392663264,9367158784,2231761552,308836059,571098672,2834607472,2563216480,926791680,3426592032,1934112768,456116556,18932774,336891674,156431604]⟩,⟨[fg73r773,fg73r586,fg73r623,fg73r567,fg73r936,fg73r419,fg73r94,fg73r224,fg73r832,fg73r115,fg73r937,fg73r851,fg73r852,fg73r938,fg73r728],[5,257084110736,330659748864,359512019968,82664937216,20368639625,359512019968,324755051520,330659748864,690171768832,53117364736,589467730,21189618590,29547572480,350654237308]⟩,⟨[fg73r773,fg73r586,fg73r623,fg73r567,fg73r936,fg73r419,fg73r94,fg73r224,fg73r832,fg73r115,fg73r854,fg73r939,fg73r728,fg73r940,fg73r857],[5,257084110736,330659748864,359512019968,82664937216,20368639625,359512019968,324755051520,330659748864,690171768832,21189618590,82075469486,350654237308,589467730,29547572480]⟩,⟨[fg73r773,fg73r586,fg73r623,fg73r567,fg73r858,fg73r419,fg73r94,fg73r224,fg73r946,fg73r115,fg73r728,fg73r948,fg73r856,fg73r853,fg73r742],[5,257084110736,330659748864,359512019968,52527897006,20368639625,359512019968,324755051520,330659748864,690171768832,350654237308,82664937216,589467730,29547572480,21189618590]⟩,⟨[fg73r773,fg73r586,fg73r623,fg73r567,fg73r643,fg73r936,fg73r731,fg73r94,fg73r224,fg73r832,fg73r115,fg73r730,fg73r940,fg73r938,fg73r742],[1,23401943744,24109632168,57894964792,70037196008,6027408042,9840059823,57894964792,64951010304,24109632168,11967400952,4073727925,117893546,5909514496,4237923718]⟩,⟨[fg73r773,fg73r586,fg73r623,fg73r567,fg73r936,fg73r832,fg73r94,fg73r224,fg73r730,fg73r115,fg73r942,fg73r851,fg73r540,fg73r938,fg73r848],[5,257084110736,330659748864,359512019968,82664937216,330659748864,359512019968,324755051520,20368639625,690171768832,21189618590,589467730,10451491034,19096081446,371022876933]⟩,⟨[fg73r773,fg73r672,fg73r55,fg73r834,fg73r731,fg73r870,fg73r730,fg73r566,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r757,fg73r755],[1,424463030272,569448777728,74787631104,207634586367,74787631104,4073727925,419873515520,30180747776,30180747776,5909514496,117893546,4237923718,135149126656,-23096996460]⟩,⟨[fg73r773,fg73r594,fg73r23,fg73r922,fg73r774,fg73r834,fg73r731,fg73r730,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r755],[1,219773378560,345085884416,74787631104,135149126656,74787631104,207634586367,4073727925,30180747776,30180747776,5909514496,117893546,4237923718,-23096996460]⟩,⟨[fg73r773,fg73r55,fg73r834,fg73r840,fg73r756,fg73r419,fg73r23,fg73r224,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r730,fg73r755],[1,149575262208,-30180747776,30180747776,179756009984,2302171393,419873515520,64951010304,30180747776,30180747776,5909514496,117893546,4237923718,1771556532,21842006036]⟩,⟨[fg73r773,fg73r23,fg73r189,fg73r755,fg73r731,fg73r834,fg73r833,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r757,fg73r730],[1,419873515520,45268905984,-23096996460,157776165631,149575262208,49858420736,30180747776,30180747776,5909514496,117893546,4237923718,60361495552,4073727925]⟩,⟨[fg73r773,fg73r834,fg73r23,fg73r566,fg73r757,fg73r55,fg73r731,fg73r833,fg73r934,fg73r935,fg73r540,fg73r726,fg73r737,fg73r730,fg73r755],[1,149575262208,374604609536,45268905984,60361495552,45268905984,157776165631,49858420736,30180747776,30180747776,5909514496,117893546,4237923718,4073727925,-23096996460]⟩,⟨[fg73r773,fg73r623,fg73r730,fg73r866,fg73r945,fg73r731,fg73r224,fg73r946,fg73r553,fg73r868,fg73r725,fg73r726,fg73r766,fg73r947,fg73r739],[3,90542243328,12221183775,584539151616,448725786624,352605505789,15097020928,90542243328,1078536059904,584539151616,17728543488,353680638,12713771154,179756009984,69290989380]⟩,⟨[fg73r773,fg73r23,fg73r730,fg73r833,fg73r922,fg73r731,fg73r763,fg73r834,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r739],[1,408554073344,4073727925,42312125952,11319442176,165322460415,71680937728,138255820032,30180747776,30180747776,5909514496,117893546,4237923718,23096996460]⟩,⟨[fg73r773,fg73r0,fg73r730,fg73r840,fg73r833,fg73r731,fg73r23,fg73r224,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r834,fg73r739],[3,90542243328,12221183775,90542243328,179756009984,352605505789,1259620546560,15097020928,90542243328,90542243328,17728543488,353680638,12713771154,448725786624,69290989380]⟩,⟨[fg73r773,fg73r224,fg73r23,fg73r834,fg73r833,fg73r731,fg73r924,fg73r730,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r566,fg73r739],[3,105639264256,897451573248,629810273280,270298253312,352605505789,181084486656,12221183775,90542243328,90542243328,17728543488,353680638,12713771154,362168973312,69290989380]⟩,⟨[fg73r773,fg73r224,fg73r730,fg73r924,fg73r23,fg73r731,fg73r834,fg73r833,fg73r934,fg73r935,fg73r725,fg73r726,fg73r766,fg73r566,fg73r739],[3,105639264256,12221183775,181084486656,897451573248,352605505789,629810273280,270298253312,90542243328,90542243328,17728543488,353680638,12713771154,362168973312,69290989380]⟩,⟨[fg73r773,fg73r623,fg73r23,fg73r680,fg73r833,fg73r834,fg73r224,fg73r845,fg73r840,fg73r934,fg73r935,fg73r725,fg73r726,fg73r778,fg73r873],[3,90542243328,1169078303232,-12221183775,179756009984,448725786624,15097020928,352605505789,90542243328,90542243328,90542243328,17728543488,353680638,12713771154,69290989380]⟩,⟨[fg73r773,fg73r680,fg73r845,fg73r840,fg73r833,fg73r224,fg73r837,fg73r23,fg73r934,fg73r935,fg73r725,fg73r726,fg73r778,fg73r834,fg73r873],[3,-12221183775,352605505789,90542243328,179756009984,150910385920,45271121664,1304891668224,90542243328,90542243328,17728543488,353680638,12713771154,448725786624,69290989380]⟩,⟨[fg73r773,fg73r55,fg73r845,fg73r834,fg73r833,fg73r924,fg73r923,fg73r680,fg73r934,fg73r935,fg73r725,fg73r726,fg73r778,fg73r566,fg73r873],[3,145133445120,352605505789,629810273280,270298253312,181084486656,250772709376,-12221183775,90542243328,90542243328,17728543488,353680638,12713771154,1008847837184,69290989380]⟩,⟨[fg73r773,fg73r680,fg73r55,fg73r924,fg73r834,fg73r923,fg73r845,fg73r833,fg73r934,fg73r935,fg73r725,fg73r726,fg73r778,fg73r566,fg73r873],[3,-12221183775,145133445120,181084486656,629810273280,250772709376,352605505789,270298253312,90542243328,90542243328,17728543488,353680638,12713771154,1008847837184,69290989380]⟩,⟨[fg73r622,fg73r224,fg73r933,fg73r698,fg73r712,fg73r629,fg73r801,fg73r628,fg73r907,fg73r934,fg73r935,fg73r540,fg73r637,fg73r566,fg73r658],[1,1199190528,211320576,3762320640,1324547072,2634194522,2719534336,28936558,211320576,211320576,211320576,42053003,29829564,2930854912,-841254843]⟩,⟨[fg73r622,fg73r628,fg73r801,fg73r712,fg73r698,fg73r629,fg73r224,fg73r933,fg73r907,fg73r934,fg73r935,fg73r540,fg73r637,fg73r566,fg73r658],[1,28936558,2719534336,1324547072,3762320640,2634194522,1199190528,211320576,211320576,211320576,211320576,42053003,29829564,2930854912,-841254843]⟩]
private theorem fg73k27:WidePrice73.allOkay73 15 fg73c27=true:=by decide +kernel
@[reducible] private noncomputable def fg73c28:List FQ.C:=[⟨[fg73r622,fg73r224,fg73r933,fg73r698,fg73r712,fg73r629,fg73r802,fg73r628,fg73r907,fg73r934,fg73r935,fg73r624,fg73r662,fg73r566,fg73r639],[1,1199190528,211320576,3762320640,1324547072,2634194522,2719534336,28936558,211320576,211320576,211320576,42053003,29829564,2930854912,841254843]⟩,⟨[fg73r622,fg73r224,fg73r628,fg73r802,fg73r712,fg73r629,fg73r698,fg73r933,fg73r907,fg73r934,fg73r935,fg73r624,fg73r662,fg73r566,fg73r639],[1,1199190528,28936558,2719534336,1324547072,2634194522,3762320640,211320576,211320576,211320576,211320576,42053003,29829564,2930854912,841254843]⟩,⟨[fg73r812,fg73r586,fg73r623,fg73r567,fg73r840,fg73r979,fg73r419,fg73r14,fg73r224,fg73r44,fg73r669,fg73r980,fg73r910,fg73r981,fg73r816],[1,36708276168611320,103267238452357120,51633619226178560,47373084830305280,11843271207576320,2699205161424491,55894153622051840,75862972141142016,8521068791746560,21556275217216000,7515175324119670,3025407376533900,4328095883456650,50269085405374778]⟩,⟨[fg73r812,fg73r586,fg73r623,fg73r567,fg73r840,fg73r979,fg73r419,fg73r14,fg73r224,fg73r44,fg73r669,fg73r912,fg73r982,fg73r816,fg73r788],[1,36708276168611320,103267238452357120,51633619226178560,47373084830305280,11843271207576320,2699205161424491,55894153622051840,75862972141142016,8521068791746560,21556275217216000,3025407376533900,11843271207576320,50269085405374778,4328095883456650]⟩,⟨[fg73r812,fg73r586,fg73r623,fg73r567,fg73r840,fg73r983,fg73r419,fg73r14,fg73r224,fg73r44,fg73r669,fg73r816,fg73r979,fg73r981,fg73r824],[1,36708276168611320,103267238452357120,51633619226178560,47373084830305280,7515175324119670,2699205161424491,55894153622051840,75862972141142016,8521068791746560,21556275217216000,50269085405374778,11843271207576320,4328095883456650,3025407376533900]⟩,⟨[fg73r812,fg73r586,fg73r623,fg73r567,fg73r643,fg73r979,fg73r822,fg73r14,fg73r224,fg73r832,fg73r539,fg73r115,fg73r584,fg73r819,fg73r981,fg73r824],[3,50003425912876600,249680312764114000,124840156382057000,51431925401076300,12984287650369950,21459336078474273,197743162162634200,128717335342108948,51937150601479800,64668825651648000,26473800501143400,98871581081317100,8097615484273473,12984287650369950,9076222129601700]⟩,⟨[fg73r812,fg73r586,fg73r623,fg73r567,fg73r840,fg73r979,fg73r44,fg73r14,fg73r224,fg73r819,fg73r669,fg73r984,fg73r609,fg73r981,fg73r790],[1,36708276168611320,103267238452357120,51633619226178560,47373084830305280,11843271207576320,8521068791746560,55894153622051840,75862972141142016,2699205161424491,21556275217216000,3025407376533900,1561046805482030,2767049077974620,52968290566799269]⟩]
private theorem fg73k28:WidePrice73.allOkay73 15 fg73c28=true:=by decide +kernel
@[reducible] private noncomputable def fg73c29:List FQ.C:=[⟨[fg73r724,fg73r924,fg73r985,fg73r834,fg73r833,fg73r731,fg73r765,fg73r730,fg73r952,fg73r986,fg73r987,fg73r540,fg73r726,fg73r737,fg73r566,fg73r755],[1,101376,101376,2724864,975872,1843048,1850368,24290,101376,152064,152064,30422,1349,21707,2154496,-582540]⟩,⟨[fg73r724,fg73r730,fg73r765,fg73r833,fg73r834,fg73r731,fg73r924,fg73r985,fg73r952,fg73r986,fg73r987,fg73r540,fg73r726,fg73r737,fg73r566,fg73r755],[1,24290,1850368,975872,2724864,1843048,101376,101376,101376,152064,152064,30422,1349,21707,2154496,-582540]⟩,⟨[fg73r878,fg73r586,fg73r623,fg73r567,fg73r954,fg73r988,fg73r419,fg73r14,fg73r224,fg73r946,fg73r539,fg73r44,fg73r989,fg73r959,fg73r960,fg73r990,fg73r881],[5,2891964768,6764894208,4132696064,2623762432,934647808,220597185,3026302976,4263516160,1114828800,1381509120,402540544,608850268,13523410,240636910,325797540,3967689884]⟩,⟨[fg73r878,fg73r586,fg73r623,fg73r567,fg73r954,fg73r988,fg73r419,fg73r14,fg73r224,fg73r946,fg73r539,fg73r44,fg73r962,fg73r991,fg73r881,fg73r992,fg73r964],[5,2891964768,6764894208,4132696064,2623762432,934647808,220597185,3026302976,4263516160,1114828800,1381509120,402540544,240636910,921124398,3967689884,13523410,325797540]⟩,⟨[fg73r878,fg73r586,fg73r623,fg73r567,fg73r954,fg73r993,fg73r419,fg73r14,fg73r224,fg73r946,fg73r539,fg73r44,fg73r881,fg73r988,fg73r992,fg73r990,fg73r889],[5,2891964768,6764894208,4132696064,2623762432,595326858,220597185,3026302976,4263516160,1114828800,1381509120,402540544,3967689884,934647808,13523410,325797540,240636910]⟩,⟨[fg73r878,fg73r586,fg73r623,fg73r567,fg73r643,fg73r988,fg73r886,fg73r14,fg73r224,fg73r946,fg73r539,fg73r115,fg73r584,fg73r883,fg73r992,fg73r990,fg73r889],[1,260885296,1035471184,667785384,411761932,67864190,114865559,764014424,470696020,271456760,276301824,145473000,382007212,44119437,2704682,65159508,48127382]⟩,⟨[fg73r878,fg73r586,fg73r623,fg73r567,fg73r954,fg73r988,fg73r946,fg73r14,fg73r224,fg73r883,fg73r539,fg73r44,fg73r994,fg73r959,fg73r609,fg73r990,fg73r857],[5,2891964768,6764894208,4132696064,2623762432,934647808,1114828800,3026302976,4263516160,220597185,1381509120,402540544,240636910,13523410,113060462,212737078,4188287069]⟩]
private theorem fg73k29:WidePrice73.allOkay73 16 fg73c29=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x302:Rules53 .g 128 ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 0 ζ z0x0 erz ezr h.q.hc un z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 1 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 2 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 3 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 4 ζ ez kwz h.q.hc h.q.hi kz uk h.q.hL z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 0 ζ h.q.hi d0x0 ie h.q.he.2 h.so h.q.hc h.b0 uk h.q.hL z0x1 h.q.hK hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 0 ζ z0x0 d0x0 ie h.so h.q.ha h.q.hc h.b0 h.q.he.1 h.q.hi av h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 1 ζ h.so z0x0 h.q.hi h.q.hc h.b0 ie d0x0 uv h.q.hL z0x1 h.q.he.1 hg
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d2x0 hg)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 1 ζ hg z0x0 d2x0 h.q.hv.2 h.so h.q.hc h.b0 av d0x0 un h.q.hL z0x1 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 2 ζ cm z0x0 h.so ie d1x0 d2x0 h.b0 h.q.hi h.q.he.1 h.q.hL z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 2 ζ hg z0x0 ie d3x2 h.so h.q.hc h.b0 h.q.he.1 d0x0 uv h.q.hL z0x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 3 ζ h.q.hi z0x0 d2x1 h.q.ha d0x0 ie h.b0 h.so h.q.he.1 av h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 4 ζ d2x1 h.q.he.1 h.so h.q.ha d0x0 z0x0 h.b0 ie h.q.hi av h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 5 ζ z0x0 h.q.he.1 h.so h.q.ha d2x1 d0x0 h.b0 ie h.q.hi av h.q.hL z0x1 d2x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 0 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 3 ζ h.so ie her gr h.b0 h.q.he.1 h.q.hi h.q.hc d0x1 z0x2 um z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 4 ζ hw ie h.q.he.2 her gr cm h.q.hi uv h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 5 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 6 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hL z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi av wax0 wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 6 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie uv wax0 wax1 lmu h.q.he.1 hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 1 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi av wax3 wax0 hg wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 7 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie uv wax3 wax0 hg h.q.he.1 wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 2 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 ie h.q.hi av hg d0x0 lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 8 ζ h.so hk h.q.hi wax0 h.q.hc h.b0 ie uv hg d0x0 lmu h.q.he.1 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 7 ζ re h.q.hr h.b0 ur ie g0x0 h.q.hi h.so hk cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 3 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm av y hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 9 ζ h.so hk h.q.hi d0x0 ie h.b0 h.q.he.1 cm y ue lmu h.q.hr g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 10 ζ hw av un ie h.so h.q.hc h.b0 h.q.hv.1 hg high.eq wax1 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 3 d1x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 11 ζ high.eq la av h.q.he.2 h.q.hc h.b0 d1x0 hg d0x0 un h.q.hL wax1 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 d2x0 d1x0 d3x0)
       ·rcases step53 k (70) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 8 ζ d1x0 d4x0 d0x0 g0x0 cm h.so h.q.hv.1 h.b0 h.q.hL wax1 ie wax0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 9 ζ d0x0 d5x0 h.q.hi g0x0 cm d4x0 d1x0 h.q.hL wax1 h.q.he.1 wax0
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x4 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 12 ζ d0x0 high.eq h.q.hi d2x0 g0x0 wax0 ie h.q.he.1 h.q.hL wax1 d1x0 cm
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 1 ay d2x1 d3x0)
       ·rcases step53 r (116) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f9 fg73k8 0 h.so wax0 d2x1 h.q.hv.1 ie h.b0 high.eq hg d0x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 13 ζ d4x0 ie d1x0 h.so wax0 g0x0 h.b0 high.eq cm h.q.hL wax1 h.q.hi d2x1
      ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d2x2 hg h.q.hv.1 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 14 ζ hg h.so high.eq d1x2 uv h.q.hc h.b0 wax0 h.q.he.1 ie d1x0 h.q.hL wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 15 ζ h.b0 high.eq h.so h.q.he.1 h.q.hc ie hg av un wax1 wax3 wax0
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 16 ζ h.q.hv.1 h.so d0x0 h.q.ha high.eq h.q.hc h.b0 hg ie av h.q.hL wax2 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 0 d4x0 h.b0 ie d0x0 h.q.hv.1 d3x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 10 ζ d4x0 d2x0 g0x0 h.b0 cm d0x0 h.so d1x0 h.q.hL wax2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 11 ζ h.q.he.1 h.q.hi d0x0 d1x0 g0x0 d2x0 cm d3x0 h.q.hL wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 17 ζ ie high.eq h.q.hi h.so d2x1 h.q.hc d2x0 h.b0 hg d1x0 h.q.hL wax2 wax0
     ·rcases step53 r (91) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 18 ζ high.eq h.so d1x2 h.q.hv.1 h.q.hc d2x0 ie hg h.b0 um h.q.hL wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 12 ζ d2x0 h.so uv g0x0 cm h.q.he.1 h.b0 d1x0 h.q.hL wax2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 4 ζ uv cm d4x0 ie d0x0 av lm high.eq d3x0 wax1 wax2 h.q.hc wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 13 ζ cm uv high.w5 g0x0 ie d4x0 h.q.hi h.q.he.1 wax1 wax2 wax0
       ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 19 ζ h.q.hc h.q.hv.2 h.q.ha hg high.w2 lm h.q.hv.1 d4x0 av wax1 wax2 wax0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (106) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 20 ζ d6x0 cm high.eq ie d4x0 g0x0 lm h.q.hv.1 d5x0 wax1 wax2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 14 ζ d4x0 h.q.hi h.q.he.1 wax0 cm g0x0 d2x0 d6x0 d5x0 wax1 wax2
         ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 21 ζ d2x0 cm d5x2 ie d6x0 h.q.hc high.eq lm um wax1 wax2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 15 ζ d6x0 cm high.w5 h.q.hi g0x0 ie d2x0 um wax1 wax2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x4 d0x0)
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 22 ζ av h.q.hv.2 d0x1 lm h.q.hc hg h.q.he.2 un wax1 wax2 d1x0 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 5 ζ high.eq d2x0 h.q.he.1 h.q.hi g0x0 d0x1 cm d0x0 ut wax1 wax2 d1x0 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 23 ζ high.eq high.w2 d2x0 h.q.hi g0x0 ie cm uv wax1 wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 6 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 d0x0 ut wax1 wax2 high.eq wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 4 h.q.hv.1 high.eq lm d0x1 d2x0 ay ie)
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 0 ζ h.q.he.2 cm ya lm d3x0 g0x0 d2x0 high.eq d0x0 ut wax1 wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 7 ζ h.q.he.1 hg d0x1 d1x0 h.q.hi h.q.hc high.eq d3x0 d0x0 ut wax1 wax2 wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 1 d1x0 high.w2 d0x1 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 1 ζ h.q.he.2 d3x0 lm high.eq g0x0 cm ya d2x0 d0x0 ut wax1 wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 8 ζ d3x0 high.eq ie d0x1 wax0 h.q.hc d1x0 d0x0 ut wax1 wax2 h.q.hi hg
     ·exact False.elim (WidePrice73.f6 fg73k5 2 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 9 ζ uv cm d4x0 ie d0x0 av lm high.eq d3x0 h.q.hL y7 h.q.hc wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 16 ζ cm uv high.w5 g0x0 ie d4x0 h.q.hi h.q.he.1 h.q.hL y7 wax0
        ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 24 ζ h.q.hc h.q.hv.2 h.q.ha hg high.w2 d4x0 lm h.q.hv.1 av h.q.hL y7 wax0
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (138) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 25 ζ d6x0 cm high.eq ie d4x0 g0x0 lm h.q.hv.1 d5x0 h.q.hL y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 17 ζ d6x0 h.q.he.1 eq7 cm g0x0 d2x0 d4x0 d5x0 h.q.hL y7 h.q.hi
          ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 26 ζ d2x0 cm d5x2 ie d6x0 h.q.hc high.eq lm um h.q.hL y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 18 ζ d6x0 cm high.w5 h.q.hi g0x0 ie d2x0 um h.q.hL y7 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x4 d0x0)
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 27 ζ lm h.q.hv.2 d0x1 av h.q.hc hg h.q.he.2 un h.q.hL y7 d1x0 wax0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 10 ζ d0x1 d2x0 cm h.q.he.1 g0x0 h.q.hi high.eq d0x0 ut h.q.hL y7 d1x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 28 ζ ie high.w2 cm d2x0 g0x0 h.q.hi high.eq uv h.q.hL y7 d2x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 11 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 d0x0 ut h.q.hL y7 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
       ·rcases step53 k (138) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 2 ζ h.q.he.2 ya high.eq lm g0x0 d3x0 cm d2x0 d0x0 ut h.q.hL y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 12 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d3x0 d0x0 ut h.q.hL y7 d1x0 eq7
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
       ·rcases step53 k (138) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 3 ζ h.q.he.2 cm d3x0 lm g0x0 high.eq ya d2x0 d0x0 ut h.q.hL y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 13 ζ high.eq ie d0x1 d3x0 h.q.hc eq7 d1x0 d0x0 ut h.q.hL y7 h.q.hi hg
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 29 ζ ge8 high.eq lm h.q.hi ie g0x0 cm high.w2 av h.q.hL wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 30 ζ h.q.hi high.eq h.q.he.1 g0x1 h.q.ha d0x0 h.b0 ie h.so av h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 31 ζ h.so av g0x1 high.eq h.q.he.1 h.b0 g0x0 ie un d0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 0 ζ d0x0 h.q.hi lm g0x1 ie high.eq g0x0 high.w2 av h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 1 ζ h.q.hi g0x1 h.q.he.1 d0x0 h.q.ha high.eq h.b0 ie h.so av h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 2 ζ g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 ie h.q.ha h.so d0x1 y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 3 ζ d0x0 g0x0 h.q.hi lm high.eq ie cm high.w2 av h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 4 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.b0 ie h.so un h.q.hL y g0x0
theorem JoinG73p256x314:Rules53 .g 256 ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 19 ζ z0x0 erz ezr h.q.hc un z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 20 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 21 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 22 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 23 ζ ez kwz h.q.hc h.q.hi kz uk h.q.hL h.q.hX z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 5 ζ h.q.hi d0x0 ie h.q.he.2 h.so h.q.hc h.b0 uk h.q.hL h.q.hX z0x1 h.q.hK hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 14 ζ h.q.hK d0x0 ie h.so h.q.ha h.q.hc h.b0 h.q.he.1 h.q.hi av h.q.hL h.q.hX z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 6 ζ h.so z0x0 h.q.hi h.q.hc h.b0 ie d0x0 uv h.q.hL h.q.hX z0x1 h.q.he.1 hg
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases step53 r (281) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 15 ζ h.q.hv.1 z0x0 ie h.so h.q.ha h.q.hc h.b0 av d0x0 d2x0 h.q.hL d1x0 z0x1 hg
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (115) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f7 fg73k6 1 ie z0x0 d7x0 d6x0 h.so h.b0 h.q.hv.1 d2x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 7 ζ d7x0 cm h.so d3x0 h.b0 d5x0 d4x0 h.q.hL d1x0 z0x1 z0x0 d2x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ cm z0x0 d5x0 h.q.hi ie d2x0 d3x0 d6x0 d4x0 h.q.hL d1x0 z0x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 16 ζ hg z0x0 d5x0 h.q.hi h.so h.q.hc h.b0 d5x1 d0x0 d4x0 h.q.hL d1x0 z0x1 ie
       ·rcases step53 r (283) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 17 ζ hg z0x0 ie d4x2 h.so h.q.hc h.b0 h.q.hv.1 d0x0 d5x0 h.q.hL d1x0 z0x1 um
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ cm z0x0 h.q.he.1 d5x0 d3x0 h.b0 uv h.so h.q.hL d1x0 z0x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 18 ζ h.q.hi z0x0 d3x1 h.q.ha d0x0 ie h.b0 h.so h.q.he.1 av h.q.hL d1x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 19 ζ d3x1 h.q.he.1 h.so h.q.ha d0x0 z0x0 h.b0 ie h.q.hi av h.q.hL d1x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 20 ζ z0x0 h.q.he.1 h.so h.q.ha d3x1 d0x0 h.b0 ie h.q.hi av h.q.hL d1x0 z0x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 21 ζ h.q.hi z0x0 cm ie h.q.ha d0x0 h.b0 h.so h.q.he.1 av h.q.hL h.q.hX z0x1 d1x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 1 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 10 ζ h.so ie her gr h.b0 h.q.he.1 h.q.hi h.q.hc d0x1 h.q.hX z0x2 um z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 11 ζ hw ie h.q.he.2 her gr cm h.q.hi uv h.q.hL h.q.hX z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 12 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hL h.q.hX z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 13 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hL h.q.hX z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 4 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi av wax0 hX wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 22 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie uv wax0 hX wax1 lmu h.q.he.1 hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 5 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi av wax3 wax0 hg xmu wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 23 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie uv wax3 wax0 hg xmu h.q.he.1 wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 6 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 ie h.q.hi av hg d0x0 xmu lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 24 ζ h.so hk h.q.hi wax0 h.q.hc h.b0 ie uv hg d0x0 xmu lmu h.q.he.1 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 14 ζ re h.q.hr h.b0 ur ie g0x0 h.q.hi h.so hk wax1 cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 7 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm av y hX hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 25 ζ h.so hk h.q.hi d0x0 ie h.b0 h.q.he.1 cm y ue xmu lmu h.q.hr g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 7 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 26 ζ hw av un ie h.so h.q.hc h.b0 h.q.hv.1 hg high.eq wax1 h.q.hX wax2 wax0
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f9 fg73k8 2 d1x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.so h.b0 hg h.q.hv.2 wax0)
     ·exact False.elim (WidePrice73.f9 fg73k8 3 d1x0 high.eq h.so h.q.ha d0x0 h.b0 wax0 hg h.q.hv.1 ie)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 15 ζ d3x0 d1x0 d0x0 wax0 g0x0 h.b0 d2x0 h.so cm h.q.hL h.q.hX wax1
       ·rcases step53 k (141) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 16 ζ d3x0 cm d1x0 d4x0 ie g0x0 h.b0 h.so h.q.hL h.q.hX wax1 h.q.hv.1 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 17 ζ h.q.he.1 d3x0 wax0 h.q.hi g0x0 d2x0 d1x0 cm h.q.hL h.q.hX wax1 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f6 fg73k5 4 d3x0 wax0 h.q.he.2 d2x3 d2x1 hg high.eq)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 27 ζ d3x0 wax0 uv d2x0 h.q.hi g0x0 cm high.eq h.q.hL h.q.hX wax1 d2x1 ie
     ·rcases step53 k (141) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f9 fg73k8 4 h.so h.q.hv.1 ie d2x0 h.b0 hg d1x2 high.eq d3x0 wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 28 ζ hg uv h.q.hv.2 h.so h.q.hc h.b0 d3x0 d1x2 high.eq d1x0 h.q.hL h.q.hX wax1 wax0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x1 d3x0)
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d1x1)
        ·rcases step53 r (232) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f5 fg73k4 0 d5x0 d1x2 d2x0 hg high.eq wax0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 18 ζ h.q.hi d2x0 uv cm g0x0 h.q.he.1 d5x0 h.q.hL h.q.hX wax1 d1x0 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 29 ζ h.b0 high.eq h.so h.q.he.1 h.q.hc ie hg av un wax1 wax2 wax3 wax0
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 9 high.eq h.q.hv.1 h.q.hv.2 h.q.ha h.so h.b0 hg d1x0 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 30 ζ la h.b0 av d1x0 high.eq h.q.hc h.q.he.2 hg d0x0 un h.q.hL wax1 wax2 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 d2x0 d1x0 d3x0)
       ·rcases step53 k (166) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 19 ζ d1x0 h.b0 h.so d0x0 g0x0 cm h.q.hv.1 d4x0 h.q.hL wax1 wax2 ie wax0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 20 ζ d0x0 cm g0x0 d5x0 d4x0 d1x0 h.q.hi h.q.hL wax1 wax2 h.q.he.1 wax0
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x4 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 31 ζ ie high.eq d0x0 d2x0 cm g0x0 h.q.he.1 h.q.hi h.q.hL wax1 wax2 d1x0 wax0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 2 d3x0 ay d2x1)
       ·rcases step53 r (180) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f9 fg73k8 5 high.eq h.so h.q.hv.1 ie h.b0 d4x0 hg d2x1 d0x0 wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 0 ζ high.eq d1x0 h.so ie g0x0 h.b0 d4x0 cm d2x1 h.q.hL wax1 wax2 h.q.hi wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 1 ζ h.q.he.2 high.eq h.so h.q.hc h.b0 d2x2 hg d1x0 h.q.hL wax1 wax2 h.q.hv.1 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 2 ζ h.b0 high.eq h.so d1x2 ie h.q.hc h.q.he.1 hg d1x0 h.q.hL wax1 wax2 uv wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 d5x0 high.eq g0x0 ie d4x0 lm wax0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 8 ζ high.eq cm d0x0 lm g0x0 d5x0 h.q.hv.2 av d3x0 wax1 h.q.hX wax2 uv wax0
        ·rcases step53 r (172) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 av high.eq d5x0 wax0 d0x0 d4x0 d3x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 3 ζ d0x0 cm h.q.he.1 uv h.q.hi g0x0 d4x0 d3x0 wax1 h.q.hX wax2 wax0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f6 fg73k5 5 ie hg h.q.ha h.q.hv.1 h.q.hv.2 lm d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 4 ζ high.eq cm d2x0 d5x0 d4x0 g0x0 lm av wax1 h.q.hX wax2 h.q.hv.2 wax0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 5 ζ cm high.eq ie g0x0 d4x0 d6x0 h.q.hv.1 d5x0 wax1 h.q.hX wax2 lm wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 21 ζ h.q.he.1 h.q.hi wax0 g0x0 d2x0 d6x0 d5x0 wax1 h.q.hX wax2 d4x0 cm
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 6 ζ ie cm high.eq d4x0 lm g0x0 d6x0 h.q.hv.1 um wax1 h.q.hX wax2 wax0
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f5 fg73k4 1 hg d6x0 d5x2 high.eq d7x0 wax0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 22 ζ h.q.he.1 h.q.hi wax0 d7x0 uv d6x0 g0x0 d5x0 wax1 h.q.hX wax2 cm
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x4 d0x0)
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.hv.1 h.q.hv.2 d0x1 d2x0 lm hg high.eq h.q.ha)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 9 ζ high.eq d2x0 d0x2 cm g0x0 high.w2 d0x0 ut wax1 h.q.hX wax2 d1x0 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 10 ζ high.eq d2x0 h.q.he.1 h.q.hi g0x0 d0x1 cm d0x0 ut wax1 h.q.hX wax2 d1x0 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 7 ζ ie d2x0 high.eq g0x0 h.q.hi cm d1x0 uv wax1 h.q.hX wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 11 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 d0x0 ut wax1 h.q.hX wax2 high.eq wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 0 ζ d0x1 ya high.eq lm g0x0 d3x0 cm d2x0 d0x0 ut wax1 h.q.hX wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 12 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d3x0 d0x0 ut wax1 h.q.hX wax2 d1x0 wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 d0x1 ay high.eq h.q.hv.1 lm ie d2x0)
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 1 ζ cm d3x0 lm high.eq g0x0 d0x1 ya d2x0 d0x0 ut wax1 h.q.hX wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 13 ζ d3x0 high.eq ie d0x1 wax0 h.q.hc d1x0 d0x0 ut wax1 h.q.hX wax2 h.q.hi hg
     ·exact False.elim (WidePrice73.f6 fg73k5 2 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 14 ζ cm d0x0 high.eq g0x0 ie av d4x0 d3x0 h.q.hL h.q.hX y7 lm wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 15 ζ av h.q.he.1 high.eq h.q.hc uv h.q.hi d0x0 d4x0 d3x0 h.q.hL h.q.hX y7 eq7 cm
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 8 ζ high.eq cm h.q.ha d2x0 d4x0 h.q.hc ie lm av h.q.hL h.q.hX y7 wax0
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 9 ζ cm d2x0 h.q.he.1 high.eq g0x0 d4x0 d5x0 h.q.hL h.q.hX y7 lm wax0
          ·rcases step53 k (277) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 10 ζ ie cm h.q.hv.1 d4x0 high.eq g0x0 lm d6x0 um h.q.hL h.q.hX y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 11 ζ h.q.hc d6x0 eq7 high.eq d2x0 h.q.he.1 av d5x0 h.q.hL h.q.hX y7 h.q.hi cm
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d2x4)
     ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 12 ζ h.q.ha high.w2 d0x1 lm h.q.hv.1 h.q.hc cm av h.q.hL h.q.hX y7 d1x0 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 16 ζ d0x1 h.q.hi cm d0x2 g0x0 ie high.eq d0x0 ut h.q.hL h.q.hX y7 d1x0 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 17 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 d0x0 ut h.q.hL h.q.hX y7 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 18 ζ h.q.hi d1x0 high.eq lm g0x0 d0x1 cm d0x0 ut h.q.hL h.q.hX y7 ie wax0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 19 ζ h.q.hi cm d0x1 d1x0 g0x0 high.eq lm d0x0 ut h.q.hL h.q.hX y7 ie wax0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 13 ζ ge8 lm h.q.hi av g0x0 high.eq cm high.w2 ie h.q.hL h.q.hX wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 14 ζ h.q.hi high.eq h.q.he.1 g0x1 h.q.ha d0x0 h.b0 ie h.so av h.q.hL h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 15 ζ h.so av g0x1 high.eq h.q.he.1 h.b0 g0x0 ie un d0x1 h.q.hX y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 16 ζ d0x0 h.q.hi lm g0x1 ie high.eq g0x0 high.w2 av h.q.hL h.q.hX y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 17 ζ h.q.hi g0x1 h.q.he.1 d0x0 h.q.ha high.eq h.b0 ie h.so av h.q.hL h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 18 ζ g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 ie h.q.ha h.so d0x1 d0x2 y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 19 ζ d0x0 g0x0 h.q.hi lm high.eq ie cm high.w2 av h.q.hL h.q.hX y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 20 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.b0 ie h.so un h.q.hL h.q.hX y g0x0
theorem JoinG73p256x316:Rules53 .g 256 ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 24 ζ z0x0 erz ezr h.q.hc un z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 25 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 26 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 27 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 28 ζ ez kwz h.q.hc h.q.hi kz uk h.q.hL h.q.hX z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 23 ζ h.q.hi d0x0 ie h.q.hK h.so h.q.hc h.b0 h.q.hv.2 uv h.q.hL h.q.hX z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 21 ζ z0x0 d0x0 ie h.so h.q.hc h.b0 h.q.hv.2 av un h.q.hL h.q.hX z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 24 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 uv h.q.hL h.q.hX z0x1 hg
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 22 ζ h.so z0x0 ie h.q.hv.2 h.q.hc h.b0 av d0x0 un h.q.hL d1x0 z0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 23 ζ av z0x0 cm ie d0x0 h.b0 h.so h.q.hv.2 un h.q.hL h.q.hX z0x1 d1x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 1 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 25 ζ h.so ie h.q.he.2 her gr h.b0 cm h.q.hi uv d0x1 h.q.hX z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 26 ζ hw ie h.q.he.2 her gr cm h.q.hi uv h.q.hL h.q.hX z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 27 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hL h.q.hX z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 28 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hL h.q.hX z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 20 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 ie av un wax0 hX wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 24 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie uv wax0 hX wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 21 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 ie av un wax3 wax0 hg xmu wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 25 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie uv wax3 wax0 hg xmu wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 22 ζ hk h.q.hv.2 h.so wax0 h.q.hc h.b0 ie av un hg d0x0 xmu lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 26 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie uv hg d0x0 xmu lmu wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 29 ζ ur hk h.b0 rv ie g0x0 h.q.hi h.so wax1 cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 23 ζ hk h.q.hv.2 h.so d0x0 av h.b0 ie cm un y hX hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 27 ζ h.so hk h.q.hi d0x0 ie h.b0 cm uv y rv xmu lmu ur g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 7 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 28 ζ av un ie h.so h.q.hc h.b0 h.q.hv.2 hg high.eq wax1 h.q.hX wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 2 d2x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.so h.b0 hg h.q.hv.2 wax0)
      ·rcases step53 k (140) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 30 ζ h.q.hv.1 h.so d3x0 g0x0 h.b0 d2x0 cm ie d4x0 h.q.hL h.q.hX wax1 wax0
        ·exact False.elim (WidePrice73.f9 fg73k8 6 h.so h.q.hv.1 high.eq h.q.he.2 d4x2 h.q.hv.2 h.b0 d0x0 hg wax0)
       ·rcases step53 r (230) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f5 fg73k4 2 high.eq h.q.ha wax0 d3x0 d4x0 hg)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 31 ζ d0x0 d5x0 d4x0 wax0 g0x0 h.b0 d1x0 h.so cm h.q.hL h.q.hX wax1
         ·exact False.elim (WidePrice73.f6 fg73k5 6 d3x0 d0x0 wax0 d5x2 hg high.eq h.q.he.2)
     ·exact False.elim (WidePrice73.f6 fg73k5 7 d0x0 high.eq d1x1 h.q.he.2 d1x3 hg wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 0 ζ h.q.he.1 d0x0 d2x0 wax0 g0x0 h.b0 d1x0 h.q.hL h.q.hX wax1 h.so cm
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 29 ζ d0x0 h.so high.eq d2x2 wax0 h.q.hc h.b0 d1x0 hg um h.q.hL h.q.hX wax1 ie
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 30 ζ d0x0 d1x0 h.q.hi wax0 g0x0 cm ie uv h.q.hL h.q.hX wax1 d1x1 high.eq
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 31 ζ h.b0 high.eq h.so h.q.hv.2 h.q.hc ie hg av un wax1 wax2 wax3 wax0
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 13 h.b0 h.q.hv.1 h.q.hv.2 h.q.ha high.eq h.so hg d2x0 wax0)
      ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (165) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.hv.1 h.q.hv.2 d5x0 h.b0 d2x0 h.so wax0)
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f9 fg73k8 7 h.q.he.2 high.eq d3x0 la h.q.ha d6x0 h.b0 h.q.hv.1 hg wax0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 0 ζ cm high.eq d6x0 d5x0 ie g0x0 d2x0 d1x0 av h.q.hL wax1 wax2 wax0
        ·exact False.elim (WidePrice73.f9 fg73k8 8 d3x0 high.eq h.q.hv.1 d4x2 h.b0 h.q.hv.2 h.so hg h.q.he.2 wax0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d4x0 d6x0)
          ·rcases step53 k (166) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f7 fg73k6 3 h.b0 d0x0 h.so d3x0 h.q.hv.1 ie d7x0 wax0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 1 ζ d1x0 d3x0 g0x0 d4x0 d7x0 cm h.q.he.1 h.q.hL wax1 wax2 h.q.hi wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 1 ζ cm high.eq d4x0 h.q.hi d3x0 g0x0 d1x0 h.q.he.1 h.q.hL wax1 wax2 d5x0 wax0
         ·exact False.elim (WidePrice73.f9 fg73k8 9 high.eq h.so ie h.b0 d0x0 hg d3x0 d5x1 h.q.hv.1 wax0)
         ·exact False.elim (WidePrice73.f9 fg73k8 10 h.q.hv.1 h.q.he.2 d0x0 h.so h.b0 d5x2 hg high.eq wax0)
        ·exact False.elim (WidePrice73.f9 fg73k8 11 ie high.eq h.so h.b0 d3x0 h.q.hv.1 hg d4x2 d0x0 wax0)
     ·exact False.elim (WidePrice73.f5 fg73k4 3 d1x1 high.eq d0x0 hg d1x3 wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 2 ζ h.q.he.1 um d0x0 g0x0 h.b0 d1x0 cm h.q.hL wax1 wax2 h.so wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 2 ζ ie high.eq h.q.hi d0x0 g0x0 d1x0 cm uv h.q.hL wax1 wax2 d1x1 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 d5x0 high.eq g0x0 ie d4x0 lm wax0)
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f8 fg73k7 14 hg d6x0 h.q.hv.2 d0x0 av h.q.hv.1 lm d3x0 h.q.he.2)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 3 ζ cm um high.w5 g0x0 d5x0 d6x0 wax1 h.q.hX wax2 d2x0 wax0
        ·rcases step53 r (172) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 av high.eq d5x0 wax0 d0x0 d4x0 d3x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 3 ζ d0x0 cm h.q.he.1 uv h.q.hi g0x0 d4x0 d3x0 wax1 h.q.hX wax2 wax0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f6 fg73k5 5 ie hg h.q.ha h.q.hv.1 h.q.hv.2 lm d5x0)
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 k (213) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f7 fg73k6 4 high.eq d8x0 d7x0 d4x0 g0x0 d5x0 lm wax0)
            ·rcases step53 k (212) with d9x0|d9x0
             ·exact False.elim (WidePrice73.f8 fg73k7 15 d9x0 high.eq ie h.q.hv.2 g0x0 lm h.q.hv.1 wax0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 4 ζ ie g0x0 wax0 cm d5x0 d2x0 d8x0 d9x0 d6x0 wax1 h.q.hX wax2
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 4 ζ d5x0 h.q.ha d4x0 wax0 d2x0 h.q.hc h.q.hi high.eq d7x0 av wax1 h.q.hX wax2
          ·exact False.elim (WidePrice73.f6 fg73k5 9 hg d6x2 d4x0 h.q.hv.2 lm h.q.he.2 h.q.hv.1)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f9 fg73k8 12 ay high.eq ie d7x0 g0x0 d4x0 d6x0 h.q.hv.1 lm wax0)
           ·rcases step53 r (172) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f7 fg73k6 5 hg ie lm d8x0 d7x0 h.q.hv.1 d4x0 ya)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 5 ζ d8x0 cm high.w5 ie g0x0 d2x0 d5x0 wax1 h.q.hX wax2 d6x0 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 6 ζ h.q.he.1 h.q.hi wax0 g0x0 d2x0 d6x0 d5x0 wax1 h.q.hX wax2 d4x0 cm
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f9 fg73k8 13 ie high.eq d4x0 ay lm g0x0 d7x0 d6x0 h.q.hv.1 wax0)
           ·rcases step53 r (172) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f7 fg73k6 6 ie lm hg d8x0 d7x0 d4x0 h.q.hv.1 ya)
            ·rcases step53 e (0) with d9x0|d9x0
             ·exact False.elim (WidePrice73.f7 fg73k6 7 ie high.w5 d6x0 d9x0 g0x0 d8x0 h.q.hv.1 wax0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 7 ζ cm high.w5 d8x0 g0x0 d9x0 um wax1 h.q.hX wax2 d2x0 wax0
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f5 fg73k4 1 hg d6x0 d5x2 high.eq d7x0 wax0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 8 ζ h.q.he.1 h.q.hi wax0 d7x0 uv d6x0 g0x0 d5x0 wax1 h.q.hX wax2 cm
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x4 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.hv.1 h.q.hv.2 d0x1 d3x0 lm hg high.eq h.q.ha)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 24 ζ high.eq d1x0 d0x2 d3x0 cm g0x0 d0x0 ut wax1 h.q.hX wax2 d2x0 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 25 ζ high.eq d1x0 h.q.he.1 h.q.hi g0x0 d0x1 cm d0x0 ut wax1 h.q.hX wax2 d2x0 wax0
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k6 8 d1x0 h.q.hv.2 d1x1 high.eq hg high.w2 d2x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 5 ζ ie d1x0 high.eq g0x0 h.q.hi cm d2x0 uv wax1 h.q.hX wax2 d1x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 16 lm d1x0 g0x0 h.q.he.2 d0x1 d2x0 high.eq wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 26 ζ high.eq d0x2 h.q.he.2 hg h.q.hc d2x0 d1x0 d0x0 ut wax1 h.q.hX wax2 h.q.hi wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 9 h.q.hv.1 d4x0 ya lm h.q.hv.2 hg d2x0 h.q.he.2)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f9 fg73k8 14 h.q.hv.1 d3x0 ay d4x0 g0x0 lm high.eq d5x0 ie wax0)
         ·rcases step53 r (172) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f7 fg73k6 10 d4x0 ya d6x0 hg lm h.q.hv.1 d5x0 ie)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 6 ζ cm d3x0 high.w5 g0x0 d6x0 d1x0 d0x0 ut wax1 h.q.hX wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 27 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d3x0 d0x0 ut wax1 h.q.hX wax2 d1x0 wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 d0x1 ay high.eq h.q.hv.1 lm ie d2x0)
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 11 d2x0 hg h.q.hv.2 lm h.q.hv.1 ya h.q.he.2 d4x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f9 fg73k8 15 high.eq d3x0 h.q.hv.1 ay g0x0 lm d5x0 ie d4x0 wax0)
         ·rcases step53 r (172) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f7 fg73k6 12 ie d4x0 d6x0 hg h.q.hv.1 ya lm d5x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 7 ζ high.w5 d6x0 cm g0x0 d1x0 d3x0 d0x0 ut wax1 h.q.hX wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 28 ζ d3x0 high.eq ie d0x1 wax0 h.q.hc d1x0 d0x0 ut wax1 h.q.hX wax2 h.q.hi hg
     ·exact False.elim (WidePrice73.f6 fg73k5 2 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f8 fg73k7 17 h.q.hv.1 d5x0 high.eq g0x0 ie d4x0 lm wax0)
          ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f8 fg73k7 14 hg d6x0 h.q.hv.2 d0x0 av h.q.hv.1 lm d3x0 h.q.he.2)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 9 ζ cm um high.w5 g0x0 d5x0 d6x0 h.q.hL h.q.hX y7 d2x0 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 29 ζ av h.q.he.1 high.eq h.q.hc uv h.q.hi d0x0 d4x0 d3x0 h.q.hL h.q.hX y7 eq7 cm
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·rcases step53 r (170) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f6 fg73k5 5 ie hg h.q.ha h.q.hv.1 h.q.hv.2 lm d5x0)
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 8 ζ high.eq cm d2x0 d5x0 d4x0 g0x0 lm d6x0 h.q.hL h.q.hX y7 wax0
           ·exact False.elim (WidePrice73.f6 fg73k5 9 hg d6x2 d4x0 h.q.hv.2 lm h.q.he.2 h.q.hv.1)
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (277) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 9 ζ cm d2x0 ie high.eq g0x0 d6x0 d4x0 d5x0 h.q.hL h.q.hX y7 lm wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 10 ζ h.q.he.1 d6x0 eq7 g0x0 d2x0 d4x0 d5x0 h.q.hL h.q.hX y7 h.q.hi cm
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact False.elim (WidePrice73.f9 fg73k8 16 ie h.q.hv.1 d4x0 ay high.eq g0x0 lm d6x0 d7x0 wax0)
            ·rcases step53 r (172) with d8x0|d8x0
             ·exact False.elim (WidePrice73.f7 fg73k6 13 ie h.q.hv.1 hg lm d8x0 d4x0 d7x0 ya)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 11 ζ ie cm d2x0 high.w5 d6x0 g0x0 d8x0 um h.q.hL h.q.hX y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 10 ζ h.q.hc d6x0 eq7 high.eq d2x0 h.q.he.1 av d5x0 h.q.hL h.q.hX y7 h.q.hi cm
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d2x4)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f7 fg73k6 14 lm h.q.hv.2 d0x1 d3x0 h.q.hv.1 hg high.eq h.q.ha)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 30 ζ d1x0 high.eq d3x0 d0x2 g0x0 cm d0x0 ut h.q.hL h.q.hX y7 d2x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k25 31 ζ d0x1 d1x0 cm h.q.he.1 g0x0 h.q.hi high.eq d0x0 ut h.q.hL h.q.hX y7 d2x0 wax0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f7 fg73k6 15 high.eq h.q.hv.2 d1x1 d1x0 hg high.w2 d2x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 11 ζ h.q.hi cm d1x0 g0x0 ie high.eq d2x0 uv h.q.hL h.q.hX y7 d1x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 18 lm d1x0 g0x0 h.q.he.2 d0x1 d2x0 high.eq wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 0 ζ high.eq d0x2 h.q.he.2 hg h.q.hc d2x0 d1x0 d0x0 ut h.q.hL h.q.hX y7 h.q.hi eq7
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·exact False.elim (WidePrice73.f7 fg73k6 16 h.q.hv.1 lm ya h.q.he.2 h.q.hv.2 hg d2x0 d4x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 1 ζ lm high.eq d4x0 high.w5 g0x0 cm d3x0 d0x0 ut h.q.hL h.q.hX y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 2 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d3x0 d0x0 ut h.q.hL h.q.hX y7 d1x0 eq7
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·exact False.elim (WidePrice73.f7 fg73k6 17 h.q.hv.1 hg h.q.hv.2 lm d2x0 ya h.q.he.2 d4x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 3 ζ d3x0 lm high.w5 d4x0 cm g0x0 high.eq d0x0 ut h.q.hL h.q.hX y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 4 ζ high.eq d1x0 ie d0x1 d3x0 h.q.hc eq7 d0x0 ut h.q.hL h.q.hX y7 h.q.hi hg
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 12 ζ ge8 lm h.q.hi high.w5 g0x0 high.eq cm high.w2 ie h.q.hL h.q.hX wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 13 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 ie h.so un h.q.hL h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 14 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 ie un d0x1 h.q.hX y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 15 ζ d0x0 h.q.hi lm g0x1 ie high.eq g0x0 high.w2 high.w5 h.q.hL h.q.hX y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 16 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 ie h.so un h.q.hL h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 17 ζ g0x0 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 ie cm h.so d0x1 d0x2 y h.q.ha
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 18 ζ d0x0 g0x0 h.q.hi lm high.eq ie cm high.w2 high.w5 h.q.hL h.q.hX y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 19 ζ av high.eq h.q.he.1 high.w2 g0x1 h.b0 ie h.so un h.q.hL h.q.hX y g0x0
theorem JoinG73p256x338:Rules53 .g 256 ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩:=by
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 12 ζ erz h.so h.q.hc h.bi h.q.hv.1 ezr d1x0 h.q.he.2 z0x1 z0x2 z0x3 ez d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 13 ζ ez z0x0 re erz ezr h.q.hc h.bi h.so un z0x1 z0x2 z0x3 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 14 ζ h.q.hs h.q.hv.2 re h.q.hc h.so h.q.hv.1 z0x0 uk ut z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 15 ζ z0x0 d2x0 erz ezr h.q.hc h.bi d3x0 d1x0 h.pay.pole.1 re z0x1 z0x2 z0x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 5 ζ d0x1 z0x0 d4x0 d2x0 h.q.hc h.bi ay ez d0x0 ut z0x1 z0x2 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 16 ζ d1x0 d5x0 h.so z0x0 h.q.hc h.bi d2x0 d3x0 d0x0 ut z0x1 z0x2 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 6 ζ z0x0 erz d5x0 h.q.hc h.bi ez h.q.hv.1 ue ut z0x1 z0x2 z0x3 h.oddLimit d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 20 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi uv ut z0x1 z0x2 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 21 ζ h.so d0x1 ez z0x0 h.q.hc h.bi erz d0x2 h.pay.pole.1 un z0x1 z0x2 z0x3 ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 22 ζ d0x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.q.he.1 h.so z0x1 z0x2 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 22 ζ d0x2 ez z0x0 ut h.q.hc h.bi av h.q.hi h.q.he.1 h.so z0x1 z0x2 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 23 ζ d0x2 ez z0x0 h.q.hc h.bi erz h.q.he.1 d0x0 ut z0x1 z0x2 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 24 ζ d0x2 ez z0x0 h.q.hc h.q.he.1 h.so h.bi erz d0x0 ut z0x1 z0x2 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 17 ζ ez h.q.hv.1 ezr h.q.hc h.bi erz h.q.hv.2 h.q.hr ut h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 18 ζ ez h.q.hr ezr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL h.q.hX z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 19 ζ ez h.q.hr ezr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL h.q.hX z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 20 ζ h.q.he.2 ez kwz h.q.hc h.bi h.q.hv.1 kz uk ut h.q.hL h.q.hX z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 25 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.bi h.q.hv.2 uv ut h.q.hL h.q.hX z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 7 ζ z0x0 d0x0 h.q.he.2 h.so h.q.ha h.q.hc h.bi h.q.hv.2 av h.pay.pole.1 h.q.hv.1 h.q.hL h.q.hX z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 26 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 d0x0 uv ut h.q.hL h.q.hX z0x1 hg
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases step53 k (114) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 8 ζ h.q.hv.2 h.b0 d2x0 h.q.he.2 h.q.ha h.so h.q.hc h.q.hv.1 d0x0 av ut h.q.hL d1x0 z0x1 hg
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 9 ζ h.so z0x0 h.q.he.2 h.q.ha d2x0 h.q.hc h.bi av d0x0 h.pay.pole.1 d3x0 h.q.hL d1x0 z0x1 hg
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 10 ζ h.so z0x0 h.q.he.2 h.q.hv.2 av h.q.hc h.bi d3x1 d0x0 h.pay.pole.1 ut h.q.hL d1x0 z0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 11 ζ av z0x0 cm h.q.he.2 h.q.ha d0x0 h.bi h.so h.q.hv.2 h.pay.pole.1 h.q.hv.1 h.q.hL h.q.hX z0x1 d1x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 1 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 27 ζ h.so ie h.q.he.2 her gr h.bi cm h.q.hi uv ut d0x1 h.q.hX z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 28 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi uv ut h.q.hL h.q.hX z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 29 ζ hw ie h.q.he.2 her gr h.bi ut cm uv h.q.hi h.q.hL h.q.hX z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 30 ζ hw ie h.q.he.2 her gr h.bi uv cm h.q.hi ut h.q.hL h.q.hX z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 2 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 h.q.hv.1 wax0 hX wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 12 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 uv ut wax0 hX wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 3 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 h.q.hv.1 wax3 wax0 hg xmu wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 13 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 uv ut wax3 wax0 hg xmu wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 4 ζ hk h.q.hv.2 h.so h.q.ha wax0 h.q.hc h.bi h.q.he.2 av h.pay.pole.1 h.q.hv.1 hg d0x0 xmu lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 14 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.bi h.q.he.2 uv ut hg d0x0 xmu lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 5 ζ hk h.q.hv.2 h.so rv d0x0 g0x0 h.bi h.q.he.2 av h.pay.pole.1 un re cm xmu lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 15 ζ h.so hk h.q.he.2 d1x0 d0x0 g0x0 h.bi h.q.hv.2 d2x0 ut wax1 cm wax0 d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 18 h.q.hv.2 re h.q.hv.1 ie h.b0 h.so hk d4x0)
        ·rcases step53 b (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 31 ζ re d1x0 d5x0 hk g0x0 h.bi h.so d4x0 uk ut wax1 cm wax0 wax2
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 0 ζ re d4x0 d2x0 ie g0x0 h.bi h.q.he.2 hk ut wax1 cm wax0 d5x0 wax2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 1 ζ uk hk h.q.he.2 d2x1 g0x0 h.bi uv h.q.hv.2 wax1 cm wax0 ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 16 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.bi h.q.hi h.q.he.2 uv ut wax1 cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 3 vr h.q.he.2 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 2 ζ d3x0 ie h.q.hi h.q.he.2 g0x0 h.bi h.so uv ut wax1 cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k29 6 ζ hk h.q.hv.2 h.so h.q.ha d0x0 av h.bi h.q.he.2 cm h.pay.pole.1 h.q.hv.1 y hX hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 17 ζ h.so hk h.q.hv.2 d0x0 h.q.he.2 h.bi cm re ut y rv xmu lmu uv g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 7 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 18 ζ av h.so h.pay.pole.1 la h.q.he.2 h.q.hc ut h.q.hv.2 hg high.eq wax1 h.q.hX wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 2 d2x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.so h.b0 hg h.q.hv.2 wax0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d4x0 d3x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 3 ζ d5x0 h.so h.q.he.2 d1x0 g0x0 d3x0 h.bi cm d2x0 ie h.q.hL h.q.hX wax1 wax0
        ·rcases step53 k (140) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f9 fg73k8 17 h.q.hv.1 high.eq h.so d5x0 g0x0 h.b0 d2x0 ie d4x0 wax0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 19 ζ high.eq d5x0 h.q.he.2 wax0 g0x0 h.bi d1x0 la cm d3x0 ut h.q.hL h.q.hX wax1 d2x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 20 ζ wax0 d4x1 h.so h.q.hv.2 h.q.hc h.q.hv.1 high.eq hg h.q.he.2 ut h.q.hL h.q.hX wax1 d3x0 d0x0
        ·exact False.elim (WidePrice73.f9 fg73k8 18 high.eq h.so h.q.he.2 d0x0 h.b0 d4x2 hg h.q.hv.1 wax0)
       ·exact False.elim (WidePrice73.f9 fg73k8 19 d0x0 h.so high.eq d3x2 wax0 h.b0 h.q.hv.1 hg h.q.hv.2 h.q.he.2)
     ·exact False.elim (WidePrice73.f6 fg73k5 7 d0x0 high.eq d1x1 h.q.he.2 d1x3 hg wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 4 ζ d0x0 h.so h.q.hi cm g0x0 h.bi wax0 uv ut h.q.hL h.q.hX wax1 h.q.hv.2 ie
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 21 ζ high.eq h.so h.q.hv.2 la h.q.hc h.q.he.2 hg av h.pay.pole.1 ut wax1 wax2 wax3 wax0
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 13 h.b0 h.q.hv.1 h.q.hv.2 h.q.ha high.eq h.so hg d2x0 wax0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (165) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.hv.1 h.q.hv.2 d4x0 h.b0 d2x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 22 ζ h.q.he.2 high.eq d4x0 h.q.hv.2 h.q.hc h.bi d1x0 la hg av ut h.q.hL wax1 wax2 wax0
       ·exact False.elim (WidePrice73.f8 fg73k7 19 h.q.hv.2 high.eq h.so d3x2 h.b0 h.q.hv.1 d0x0 hg wax0)
     ·exact False.elim (WidePrice73.f5 fg73k4 3 d1x1 high.eq d0x0 hg d1x3 wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 5 ζ h.q.he.2 h.q.hv.2 d0x0 h.q.hi g0x0 h.bi cm uv ut h.q.hL wax1 wax2 h.so wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d2x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f8 fg73k7 20 hg h.q.hv.2 d0x0 d4x0 h.q.hv.1 lm av d3x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 6 ζ ie cm d0x0 g0x0 h.bi d4x0 high.w5 uv d3x0 wax1 h.q.hX wax2 h.q.he.2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 23 ζ cm h.q.hv.2 d3x0 high.eq d1x0 g0x0 h.bi lm high.w2 h.q.he.2 av wax1 h.q.hX wax2 wax0
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x4)
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f6 fg73k5 10 h.q.hv.1 h.q.hv.2 h.q.ha lm hg h.q.he.2 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f5 fg73k4 4 h.q.ha d4x0 high.eq d0x1 hg d1x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 24 ζ h.q.hi d4x0 av d3x0 high.eq g0x0 h.bi cm d1x0 h.pay.pole.1 un wax1 h.q.hX wax2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 25 ζ d3x0 d2x0 d0x2 d1x0 high.eq g0x0 h.bi d0x1 cm d0x0 ut wax1 h.q.hX wax2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 26 ζ h.q.he.2 high.w2 d2x0 high.eq g0x0 h.bi h.q.hv.2 cm uv ut wax1 h.q.hX wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 27 ζ cm h.q.ha lm g0x0 d2x0 h.q.he.2 d0x1 d1x0 av ut wax1 h.q.hX wax2 high.eq wax0
      ·exact False.elim (WidePrice73.f4 fg73k3 0 h.bi d1x0 h.q.he.2 d0x1 d2x0)
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d1x0)
     ·rcases step53 k (212) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 21 h.q.hv.1 high.eq d2x0 lm g0x0 h.q.hv.2 ie wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 28 ζ d0x2 cm d0x1 ie g0x0 h.bi high.eq d2x0 d0x0 ut wax1 h.q.hX wax2 lm wax0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 12 d0x1 ay high.eq h.q.hv.1 lm ie d1x0)
     ·rcases step53 k (212) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 22 lm h.q.hv.2 d2x0 high.eq g0x0 h.q.hv.1 ie wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 29 ζ high.eq ie lm wax0 g0x0 h.bi d0x1 d0x2 d0x0 ut wax1 h.q.hX wax2 d2x0 cm
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 30 ζ lm h.q.hv.2 high.eq g0x0 h.bi h.q.he.2 cm high.w2 uv ut h.q.hL h.q.hX y7 high.w5 wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k26 31 ζ ge8 lm ut h.q.hv.2 g0x0 h.bi h.q.he.2 cm high.w2 high.w5 high.eq h.q.hL h.q.hX wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 0 ζ av high.eq h.q.hv.2 g0x1 ut d0x0 la h.q.he.2 h.so h.pay.pole.1 h.q.hL h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 1 ζ h.so la av g0x1 high.eq h.q.hv.2 g0x0 h.q.he.2 h.pay.pole.1 ut d0x1 h.q.hX y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 2 ζ g0x1 h.q.hv.2 high.w2 lm av h.bi h.q.he.2 g0x0 high.eq d1x0 d2x0 h.q.hL h.q.hX y d0x0
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x4)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 3 ζ d1x2 g0x1 h.q.hv.1 high.eq h.q.he.2 h.bi g0x0 ie av ut h.q.hL h.q.hX y high.w2 d0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 4 ζ g0x1 g0x0 h.q.ha lm h.bi h.q.he.2 d1x1 d2x0 av ut h.q.hL h.q.hX y high.eq d0x0
     ·exact False.elim (WidePrice73.f6 fg73k5 11 d1x2 h.q.hi high.w2 h.q.he.2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 5 ζ h.q.he.2 g0x0 high.eq lm d1x1 d1x2 h.bi g0x1 d1x0 ut h.q.hL h.q.hX y ie d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 6 ζ g0x1 h.q.he.2 d1x1 high.eq d1x2 h.bi g0x0 lm d1x0 ut h.q.hL h.q.hX y ie d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 7 ζ av g0x1 h.q.hv.2 d0x0 ut high.eq la h.q.he.2 h.so h.pay.pole.1 h.q.hL h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 8 ζ g0x1 la av h.q.hv.2 high.eq high.w2 h.q.he.2 g0x0 h.so ut d0x1 d0x2 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 9 ζ d0x0 g0x0 lm h.q.he.2 high.eq h.bi high.w5 cm high.w2 h.q.hv.2 ut h.q.hL h.q.hX y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 10 ζ av high.eq h.q.hv.2 high.w2 g0x1 lm la h.q.he.2 h.so h.bi ut h.q.hL h.q.hX y g0x0
theorem JoinG73p256x361:Rules53 .g 256 ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 29 ζ z0x0 erz ezr h.q.hc un z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 30 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 31 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 0 ζ un h.q.hc erz ezr h.q.hL h.q.hX z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 1 ζ ez kwz h.q.hc h.q.hi kz uk h.q.hL h.q.hX z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 21 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.b0 h.q.hv.2 uv h.q.hL h.q.hX z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 7 ζ z0x0 d0x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av un h.q.hL h.q.hX z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 22 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d0x0 uv h.q.hL h.q.hX z0x1 hg
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 8 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d0x0 un h.q.hL d1x0 z0x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 9 ζ av z0x0 cm h.q.he.2 d0x0 h.b0 h.so h.q.hv.2 un h.q.hL h.q.hX z0x1 d1x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 1 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 23 ζ h.so ie h.q.he.2 her gr h.b0 cm h.q.hi uv d0x1 h.q.hX z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 24 ζ hw ie h.q.he.2 her gr cm h.q.hi uv h.q.hL h.q.hX z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 25 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hL h.q.hX z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 26 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hL h.q.hX z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 11 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un wax0 hX wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 10 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 uv wax0 hX wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 12 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un wax3 wax0 hg xmu wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 11 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 uv wax3 wax0 hg xmu wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 13 ζ hk h.q.hv.2 h.so wax0 h.q.hc h.b0 h.q.he.2 av un hg d0x0 xmu lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 12 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 h.q.he.2 uv hg d0x0 xmu lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 14 ζ hk h.q.hv.2 h.so rv d0x0 g0x0 h.b0 h.q.he.2 av un cm xmu lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 27 ζ d1x0 hk h.so ue g0x0 h.b0 uk ie wax1 cm wax0 re wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 13 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.b0 h.q.hi h.q.he.2 uv wax1 cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 3 vr h.q.he.2 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 28 ζ d3x0 ie h.q.hi h.q.he.2 g0x0 h.b0 h.so uv wax1 cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 15 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm un y hX hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 14 ζ h.so hk h.q.hv.2 d0x0 h.q.he.2 h.b0 cm uv y rv xmu lmu re g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 7 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 15 ζ av h.so la h.q.he.2 h.q.hc h.b0 h.q.hv.2 hg high.eq wax1 h.q.hX wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 2 d2x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.so h.b0 hg h.q.hv.2 wax0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (140) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 29 ζ h.q.he.2 h.so d4x0 g0x0 h.b0 d2x0 cm ie d3x0 h.q.hL h.q.hX wax1 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 16 ζ high.eq d4x0 d3x0 wax0 h.q.hc h.b0 d1x0 la h.q.hi h.q.he.2 h.q.hL h.q.hX wax1 d2x0
       ·exact False.elim (WidePrice73.f9 fg73k8 19 d0x0 h.so high.eq d3x2 wax0 h.b0 h.q.hv.1 hg h.q.hv.2 h.q.he.2)
     ·exact False.elim (WidePrice73.f6 fg73k5 7 d0x0 high.eq d1x1 h.q.he.2 d1x3 hg wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 30 ζ d0x0 h.so h.q.hi cm g0x0 h.b0 wax0 uv h.q.hL h.q.hX wax1 h.q.hv.2 ie
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 17 ζ h.b0 high.eq h.so h.q.hv.2 h.q.hc h.q.he.2 hg av un wax1 wax2 wax3 wax0
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 13 h.b0 h.q.hv.1 h.q.hv.2 h.q.ha high.eq h.so hg d2x0 wax0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (165) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.hv.1 h.q.hv.2 d4x0 h.b0 d2x0 h.so wax0)
        ·rcases step53 i (0) with d5x0|d5x0
         ·rcases splitGap53 h.q.hp (by decide) (89) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f9 fg73k8 7 h.q.he.2 high.eq d6x0 la h.q.ha d5x0 h.b0 h.q.hv.1 hg wax0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 31 ζ cm d3x0 d6x0 g0x0 h.b0 d1x0 h.q.he.1 h.q.hL wax1 wax2 h.so wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 18 ζ cm high.eq d5x0 d4x0 h.q.he.2 g0x0 d2x0 d1x0 av h.q.hL wax1 wax2 wax0
       ·exact False.elim (WidePrice73.f8 fg73k7 19 h.q.hv.2 high.eq h.so d3x2 h.b0 h.q.hv.1 d0x0 hg wax0)
     ·exact False.elim (WidePrice73.f5 fg73k4 3 d1x1 high.eq d0x0 hg d1x3 wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 0 ζ h.q.he.2 um d0x0 g0x0 h.b0 d1x0 cm h.q.hL wax1 wax2 h.so wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 19 ζ h.q.he.2 high.eq h.q.hi d0x0 g0x0 d1x0 cm uv h.q.hL wax1 wax2 d1x1 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f8 fg73k7 20 hg h.q.hv.2 d0x0 d4x0 h.q.hv.1 lm av d3x0 h.q.he.2)
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f9 fg73k8 20 h.q.hv.1 d4x0 ay high.eq g0x0 ie d6x0 d5x0 lm wax0)
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f7 fg73k6 19 h.q.hv.1 hg d4x0 d7x0 lm ie d6x0 ya)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 20 ζ uv cm high.w5 d7x0 g0x0 h.q.he.2 d0x0 d3x0 wax1 h.q.hX wax2 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 21 ζ d0x0 d4x0 g0x0 uv h.q.hi h.q.he.2 d5x0 d3x0 wax1 h.q.hX wax2 wax0 cm
       ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k5 12 hg h.q.ha h.q.hv.2 h.q.hv.1 lm h.q.he.2 d4x0)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f6 fg73k5 13 ie lm hg h.q.hv.1 h.q.ha d6x0 d4x0)
          ·rcases step53 k (212) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f8 fg73k7 23 high.eq lm ie g0x0 d7x0 h.q.hv.2 h.q.hv.1 wax0)
           ·rcases step53 i (0) with d8x0|d8x0
            ·rcases step53 k (213) with d9x0|d9x0
             ·exact False.elim (WidePrice73.f8 fg73k7 24 lm ie d9x0 d8x0 high.eq g0x0 h.q.hv.1 wax0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 22 ζ h.q.he.2 h.q.hi wax0 h.q.ha high.eq h.q.hc d2x0 d9x0 d5x0 wax1 h.q.hX wax2 cm
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 1 ζ d8x0 cm d2x0 h.q.he.2 d4x0 g0x0 wax0 d7x0 d5x0 wax1 h.q.hX wax2
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f6 fg73k5 9 hg d5x2 d6x0 h.q.hv.2 lm h.q.he.2 h.q.hv.1)
          ·rcases step53 k (213) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f9 fg73k8 13 ie high.eq d6x0 ay lm g0x0 d8x0 d7x0 h.q.hv.1 wax0)
            ·rcases step53 r (172) with d9x0|d9x0
             ·exact False.elim (WidePrice73.f7 fg73k6 6 ie lm hg d9x0 d8x0 d6x0 h.q.hv.1 ya)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 2 ζ h.q.he.2 cm high.w5 g0x0 d9x0 d2x0 um wax1 h.q.hX wax2 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 3 ζ cm h.q.hi wax0 g0x0 uv d7x0 h.q.he.2 d5x0 wax1 h.q.hX wax2 d6x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x4 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 10 h.q.hv.1 h.q.hv.2 h.q.ha lm hg h.q.he.2 d2x0)
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f5 fg73k4 4 h.q.ha d3x0 high.eq d0x1 hg d2x0)
       ·rcases step53 e (0) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d4x0 d3x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 16 ζ d4x0 h.q.hi high.eq g0x0 d0x1 cm ie d0x0 ut wax1 h.q.hX wax2 d5x0 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 17 ζ d4x0 d1x0 d0x2 d2x0 high.eq g0x0 cm d0x0 ut wax1 h.q.hX wax2 wax0
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k6 8 d1x0 h.q.hv.2 d1x1 high.eq hg high.w2 d2x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 23 ζ ie h.q.he.2 high.eq g0x0 h.q.hi cm d2x0 uv wax1 h.q.hX wax2 d1x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 25 d1x0 lm g0x0 d2x0 d0x1 d3x0 high.eq wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 18 ζ h.q.hi high.eq h.q.ha d3x0 h.q.hc d1x0 h.q.he.2 d0x0 ut wax1 h.q.hX wax2 cm wax0
      ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 h.q.he.2 d0x1 d1x0)
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
      ·rcases step53 k (212) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 21 h.q.hv.1 high.eq d3x0 lm g0x0 h.q.hv.2 ie wax0)
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k5 14 hg high.eq d0x1 d4x0 d3x0 wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 19 ζ d1x0 h.q.he.1 wax0 g0x0 high.eq lm d0x0 ut wax1 h.q.hX wax2 d4x0 cm
     ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 d0x1 ay high.eq h.q.hv.1 lm ie d2x0)
      ·rcases step53 k (212) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 22 lm h.q.hv.2 d3x0 high.eq g0x0 h.q.hv.1 ie wax0)
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f6 fg73k5 15 wax0 d3x0 d4x0 high.eq hg d0x1)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 20 ζ high.eq d1x0 ie d4x0 h.q.hi g0x0 lm d0x0 ut wax1 h.q.hX wax2 cm wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 2 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 21 ζ h.q.hv.2 cm d0x0 high.eq g0x0 h.q.he.2 av uv d3x0 h.q.hL h.q.hX y7 lm wax0
        ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
         ·exact False.elim (WidePrice73.f6 fg73k5 16 hg h.q.ha h.q.hv.2 h.q.hv.1 d4x0 lm h.q.he.2)
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 r (170) with d6x0|d6x0
           ·exact False.elim (WidePrice73.f6 fg73k5 17 ie lm d4x0 hg h.q.hv.1 d6x0 h.q.ha)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 24 ζ d6x0 cm d2x0 high.eq g0x0 lm d5x0 h.q.hL h.q.hX y7 h.q.he.2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 25 ζ ie cm d2x0 high.eq g0x0 h.q.he.2 lm d5x2 um h.q.hL h.q.hX y7 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d2x4)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f6 fg73k5 18 lm h.q.hv.2 h.q.ha h.q.hv.1 hg h.q.he.2 d2x0)
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f5 fg73k4 5 d0x1 h.q.ha hg d3x0 high.eq d2x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 22 ζ d1x0 cm lm d0x2 g0x0 d3x0 high.eq d0x0 ut h.q.hL h.q.hX y7 wax0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f7 fg73k6 15 high.eq h.q.hv.2 d1x1 d1x0 hg high.w2 d2x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 26 ζ h.q.hi cm h.q.he.2 g0x0 ie high.eq d2x0 uv h.q.hL h.q.hX y7 d1x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 i (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 23 ζ d2x0 cm h.q.ha lm g0x0 d1x0 h.q.he.2 d0x0 ut h.q.hL h.q.hX y7 high.eq wax0
       ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 h.q.he.2 d0x1 d1x0)
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 24 ζ h.q.he.2 d1x0 high.eq lm g0x0 d0x1 cm d0x0 ut h.q.hL h.q.hX y7 ie wax0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 25 ζ h.q.he.2 cm d0x1 d1x0 g0x0 high.eq lm d0x0 ut h.q.hL h.q.hX y7 ie wax0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 4 ζ ge8 h.q.hv.2 h.q.hi g0x0 h.q.he.2 cm high.w2 high.w5 h.q.hL h.q.hX wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 27 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 h.q.he.2 h.so un h.q.hL h.q.hX y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 28 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 h.q.he.2 un d0x1 h.q.hX y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 29 ζ h.q.hv.2 g0x1 high.eq d3x0 g0x0 lm h.q.he.2 un av h.q.hL h.q.hX y d0x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x4 d1x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 26 ζ h.q.hv.2 d2x0 g0x1 lm high.eq h.q.he.2 g0x0 h.q.ha d1x0 ut h.q.hL h.q.hX y d0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 30 ζ d2x0 high.w2 g0x1 high.eq h.q.hi g0x0 h.q.he.2 uv h.q.hL h.q.hX y d2x1 d0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 27 ζ g0x1 g0x0 h.q.ha lm h.q.he.2 d1x1 d2x0 d1x0 ut h.q.hL h.q.hX y high.eq d0x0
     ·exact False.elim (WidePrice73.f6 fg73k5 11 d1x2 h.q.hi high.w2 h.q.he.2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 28 ζ h.q.hi g0x0 high.eq lm d1x1 d1x2 g0x1 d1x0 ut h.q.hL h.q.hX y ie d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 29 ζ g0x1 h.q.hi d1x1 high.eq d1x2 g0x0 lm d1x0 ut h.q.hL h.q.hX y ie d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k22 31 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 h.q.he.2 h.so un h.q.hL h.q.hX y g0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 19 h.q.he.2 h.q.hv.2 d2x0 h.q.ha lm g0x0 h.q.hv.1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 0 ζ g0x0 h.so d1x0 ie high.eq d2x0 h.b0 cm av d0x1 d0x2 y h.q.he.2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (256) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f7 fg73k6 20 d2x0 h.q.hv.2 d1x1 high.eq d1x0 h.q.he.2 g0x0 high.w2)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 1 ζ d2x0 g0x1 h.q.hv.2 high.eq g0x0 ie h.q.hi uv d0x1 d0x2 y d1x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 5 ζ d0x0 g0x0 h.q.hi h.q.hv.2 h.q.he.2 high.w5 cm high.w2 h.q.hL h.q.hX y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 2 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so un h.q.hL h.q.hX y g0x0
theorem JoinG73p512x321:Rules53 .g 512 ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 5 ζ z0x0 erz ezr h.q.hc un z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 6 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 7 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 8 ζ un h.q.hc erz ezr h.q.hL z0x1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f11 fg73k10 9 ζ ez kwz h.q.hc h.q.hi kz uk h.q.hL z0x1 uv z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 2 ζ h.q.hi d0x0 ie h.q.hK h.so h.q.hc h.b0 h.q.hv.2 uv h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 6 ζ h.q.hK d0x0 ie h.so h.q.hi h.q.hc h.b0 h.q.hv.2 av un h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 3 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 uv h.q.hL z0x1 hg
   ·rcases step53 r (564) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (562) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k7 26 h.so z0x0 h.q.ha h.q.hv.2 h.b0 d3x0 d0x0 h.q.hv.1 hg)
      ·rcases splitGap53 h.q.hp (by decide) (281) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f9 fg73k8 21 hg z0x0 h.q.he.2 d7x0 h.q.ha h.so h.b0 h.q.hv.1 d0x0 d4x0)
          ·rcases step53 k (229) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f6 fg73k5 20 h.q.hv.2 z0x0 d8x0 h.so h.b0 h.q.hv.1 d3x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 7 ζ cm z0x0 ie d7x0 d8x0 d5x0 h.q.hv.2 d0x0 av h.q.hL z0x1 d3x0
         ·exact False.elim (WidePrice73.f9 fg73k8 22 hg z0x0 d6x2 h.q.hv.1 h.b0 h.q.he.2 d0x0 h.so h.q.hv.2 d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 gr d1x0 d5x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 6 gr d1x0 d5x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 7 d1x0 gr d5x0)
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (230) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f7 fg73k6 21 ie z0x0 d7x0 h.q.hv.1 h.so h.b0 d1x0 d4x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 4 ζ cm z0x0 h.q.hi h.q.he.1 d5x0 d6x0 d2x0 h.q.hL z0x1 d7x0 d4x0
         ·exact False.elim (WidePrice73.f9 fg73k8 23 hg z0x0 d6x2 h.so h.b0 d0x0 h.q.hv.1 ie d1x0 d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 gr d1x0 d5x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 6 gr d1x0 d5x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 8 gr d1x0 d5x0)
     ·exact False.elim (WidePrice73.f5 fg73k4 6 z0x0 d1x0 d2x1 d0x0 d2x3 hg)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 5 ζ cm um d3x0 d2x0 h.b0 z0x0 h.q.he.1 h.q.hL z0x1 h.so d1x0
      ·rcases step53 k (232) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d4x0 d3x3 d1x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 6 ζ cm z0x0 h.q.hi h.q.he.2 ie d1x0 d2x0 d4x0 uv h.q.hL z0x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 8 ζ av z0x0 d2x1 d0x0 ie h.b0 h.so h.q.hv.2 un h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 9 ζ d2x1 h.q.hv.2 h.so d0x0 z0x0 h.b0 ie av un h.q.hL z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 10 ζ z0x0 h.q.hv.2 h.so d2x1 d0x0 h.b0 ie av un h.q.hL z0x1 d2x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 4 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 7 ζ h.so ie h.q.he.2 her gr h.b0 cm h.q.hi uv d0x1 z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 8 ζ hw ie h.q.he.2 her gr cm h.q.hi uv h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 9 ζ hw ie h.q.he.2 her gr cm uv h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 10 ζ hw ie h.q.he.2 her gr uv cm h.q.hi h.q.hL z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 3 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 ie av un wax0 wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 11 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie uv wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 4 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 ie av un wax3 wax0 hg wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 12 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie uv wax3 wax0 hg wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 5 ζ hk h.q.hv.2 h.so wax0 h.q.hc h.b0 ie av un hg d0x0 lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 13 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie uv hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 6 ζ hk h.q.he.1 h.so rv d0x0 g0x0 h.b0 ie av un cm lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 11 ζ ie h.q.hs h.q.he.1 d1x0 g0x0 hk ur cm wax0 h.q.hr wax2
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 12 ζ h.so hk uv g0x0 h.b0 h.q.hi ie d1x0 cm wax0 rv wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 7 ζ hk h.q.hv.2 h.so d0x0 av h.b0 ie cm un y hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 14 ζ h.so hk h.q.hi d0x0 ie h.b0 cm uv y rv lmu ur g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 27 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k7 28 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 15 ζ av un ie h.so h.q.hc h.b0 h.q.hv.2 hg high.eq wax1 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (229) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 24 d2x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.so h.b0 hg h.q.hv.2 wax0)
      ·rcases step53 r (460) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f9 fg73k8 25 hg h.q.hv.1 high.eq h.q.ha wax0 h.so d2x0 d3x0 h.b0 ie)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (281) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact False.elim (WidePrice73.f6 fg73k5 21 d6x0 h.q.hv.1 h.so d5x0 d3x0 h.b0 wax0)
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
            ·exact False.elim (WidePrice73.f2 fg73k1 9 d8x0 d7x0 d4x0)
            ·rcases step53 k (280) with d9x0|d9x0
             ·exact False.elim (WidePrice73.f6 fg73k5 22 d9x0 d3x0 h.so h.q.hv.1 h.b0 h.q.hv.2 wax0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 13 ζ d4x0 d6x0 cm ie g0x0 d3x0 h.q.hv.2 h.q.hL wax1 d9x0 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 16 ζ h.q.hv.2 d6x0 d4x0 cm d3x0 g0x0 ie high.eq h.q.hL wax1 d7x0 wax0
           ·exact False.elim (WidePrice73.f9 fg73k8 26 h.q.hv.1 h.q.he.2 h.so d7x1 h.q.hv.2 h.b0 high.eq hg d0x0 wax0)
           ·exact False.elim (WidePrice73.f9 fg73k8 27 h.q.he.2 high.eq h.so h.q.hv.1 h.b0 d7x2 hg d0x0 wax0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 17 ζ d0x0 av la wax0 h.q.hc h.b0 d1x0 d5x0 h.q.hi high.eq h.q.hL wax1 d3x0
        ·exact False.elim (WidePrice73.f9 fg73k8 28 h.q.hv.2 h.so d0x0 h.q.hv.1 wax0 h.b0 d4x2 hg high.eq h.q.he.2)
     ·exact False.elim (WidePrice73.f6 fg73k5 23 high.eq d0x0 d1x1 d1x3 h.q.he.2 hg wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 14 ζ h.q.he.1 d0x0 d2x0 wax0 g0x0 h.b0 d1x0 h.q.hL wax1 h.so cm
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 18 ζ d0x0 h.so high.eq d2x2 wax0 h.q.hc h.b0 d1x0 hg um h.q.hL wax1 ie
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 19 ζ av d0x0 high.eq h.q.hi wax0 g0x0 ie d1x0 h.q.hL wax1 d1x1 cm
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 20 ζ h.b0 high.eq h.so h.q.hv.2 h.q.hc ie hg av un wax1 wax3 wax0
   ·rcases splitGap53 h.q.hp (by decide) (179) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 29 h.q.hv.2 h.q.hv.1 h.so h.q.he.2 h.q.ha high.eq h.b0 hg d2x0 wax0)
      ·rcases step53 k (332) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 15 ζ h.q.hv.1 h.so ie g0x0 h.b0 d3x0 cm d2x0 d4x0 h.q.hL wax2 wax0
        ·exact False.elim (WidePrice73.f9 fg73k8 30 high.eq d0x0 h.q.hv.1 d4x2 hg h.so h.b0 h.q.he.2 h.q.hv.2 wax0)
       ·rcases step53 r (358) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f5 fg73k4 7 hg high.eq d4x0 h.q.ha d3x0 wax0)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 16 ζ h.so d4x0 g0x0 h.b0 d1x0 cm d0x0 d5x0 h.q.hL wax2 wax0
         ·exact False.elim (WidePrice73.f6 fg73k5 24 high.eq h.q.he.2 d5x2 d0x0 hg d3x0 wax0)
     ·exact False.elim (WidePrice73.f6 fg73k5 25 d1x1 high.eq d1x3 h.q.he.2 hg d0x0 wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 17 ζ d0x0 d1x0 d2x0 g0x0 h.q.he.1 h.b0 cm h.q.hL wax2 h.so wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 21 ζ high.eq h.so d2x2 h.b0 h.q.hc d0x0 um ie d1x0 h.q.hL wax2 hg wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 22 ζ ie cm g0x0 d0x0 h.q.hi d1x0 av high.eq h.q.hL wax2 d1x1 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·rcases step53 r (342) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f8 fg73k7 29 hg h.q.hv.2 ie d0x0 av d5x0 lm h.q.hv.1 d3x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 18 ζ cm d4x0 high.w5 d5x0 g0x0 um wax1 wax2 d2x0 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 23 ζ cm uv high.w5 g0x0 h.q.he.1 d4x0 d0x0 d3x0 wax1 wax2 wax0
       ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 24 ζ h.q.hc h.q.hv.2 h.q.ha h.q.hv.1 high.w2 d4x0 lm h.q.he.2 av wax1 wax2 wax0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (426) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 25 ζ d6x0 cm ie high.eq g0x0 d4x0 h.q.he.2 lm d5x0 wax1 wax2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 19 ζ d6x0 h.q.he.1 wax0 cm g0x0 d2x0 d4x0 d5x0 wax1 wax2 h.q.hi
         ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
          ·rcases step53 r (342) with d7x0|d7x0
           ·exact False.elim (WidePrice73.f6 fg73k5 26 hg d5x2 d4x0 h.q.hv.1 ie lm d7x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 26 ζ d2x0 cm d7x0 d6x0 g0x0 high.eq lm um wax1 wax2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 20 ζ d6x0 cm d2x0 high.w5 g0x0 h.q.hi ie um wax1 wax2 wax0
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d2x4)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 27 ζ av h.q.hv.2 d0x1 lm h.q.hc hg h.q.he.2 un wax1 wax2 d2x0 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 8 ζ h.q.hi d1x0 h.q.he.1 high.eq g0x0 d0x1 cm d0x0 ut wax1 wax2 d2x0 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 28 ζ d1x0 high.w2 h.q.hi high.eq g0x0 cm ie uv wax1 wax2 d1x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 27 hg lm d1x0 h.q.he.2 d0x1 h.q.ha d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 9 ζ high.eq d2x0 cm g0x0 h.q.hi d0x1 d1x0 d0x0 ut wax1 wax2 lm wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
      ·rcases step53 k (426) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 30 ζ h.q.he.2 ya high.eq lm g0x0 d3x0 cm d2x0 d0x0 ut wax1 wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 10 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d3x0 d0x0 ut wax1 wax2 d1x0 wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 d0x1 ay high.eq h.q.hv.1 lm ie d2x0)
      ·rcases step53 k (426) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k27 31 ζ cm d3x0 lm high.eq g0x0 h.q.he.2 ya d2x0 d0x0 ut wax1 wax2 ie wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 11 ζ d3x0 high.eq ie d0x1 wax0 h.q.hc d1x0 d0x0 ut wax1 wax2 h.q.hi hg
     ·exact False.elim (WidePrice73.f6 fg73k5 2 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
         ·rcases step53 r (342) with d5x0|d5x0
          ·exact False.elim (WidePrice73.f8 fg73k7 29 hg h.q.hv.2 ie d0x0 av d5x0 lm h.q.hv.1 d3x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 21 ζ cm d4x0 high.w5 d5x0 g0x0 um h.q.hL y7 d2x0 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 29 ζ cm uv high.w5 g0x0 h.q.he.1 d4x0 d0x0 d3x0 h.q.hL y7 wax0
        ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 30 ζ h.q.hc h.q.hv.2 h.q.ha h.q.hv.1 high.w2 d4x0 lm av h.q.he.2 h.q.hL y7 wax0
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (554) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 31 ζ d6x0 cm ie high.eq g0x0 d4x0 h.q.he.2 d5x0 lm h.q.hL y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 22 ζ d6x0 h.q.he.1 eq7 cm g0x0 d2x0 d4x0 d5x0 h.q.hL y7 h.q.hi
          ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
           ·rcases step53 r (342) with d7x0|d7x0
            ·exact False.elim (WidePrice73.f6 fg73k5 26 hg d5x2 d4x0 h.q.hv.1 ie lm d7x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 0 ζ d2x0 cm d7x0 d6x0 g0x0 high.eq lm um h.q.hL y7 wax0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 23 ζ d6x0 cm d2x0 high.w5 g0x0 h.q.hi um ie h.q.hL y7 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d2x4)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 1 ζ lm h.q.hv.2 d0x1 av h.q.hc hg h.q.he.2 un h.q.hL y7 d2x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 12 ζ d0x1 d1x0 cm h.q.he.1 g0x0 h.q.hi high.eq d0x0 ut h.q.hL y7 d2x0 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 2 ζ high.eq high.w2 h.q.hi d1x0 g0x0 cm ie uv h.q.hL y7 d1x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f6 fg73k5 27 hg lm d1x0 h.q.he.2 d0x1 h.q.ha d2x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 13 ζ high.eq d2x0 cm g0x0 h.q.hi d0x1 d1x0 d0x0 ut h.q.hL y7 lm wax0
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
       ·rcases step53 k (554) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k28 0 ζ h.q.he.2 ya high.eq lm g0x0 d3x0 cm d2x0 d0x0 ut h.q.hL y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 14 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d3x0 d0x0 ut h.q.hL y7 d1x0 eq7
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
       ·rcases step53 k (554) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k28 1 ζ h.q.he.2 cm d3x0 lm g0x0 high.eq ya d2x0 d0x0 ut h.q.hL y7 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 15 ζ high.eq ie d0x1 d3x0 h.q.hc eq7 d1x0 d0x0 ut h.q.hL y7 h.q.hi hg
      ·exact False.elim (WidePrice73.f6 fg73k5 3 d1x0 d0x1 high.w2 ie d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 3 ζ ge8 lm h.q.hi high.w5 g0x0 high.eq cm high.w2 ie h.q.hL wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 4 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 ie h.so un h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 5 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 ie un d0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 6 ζ d0x0 h.q.hi lm g0x1 ie high.eq g0x0 high.w2 high.w5 h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 7 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 ie h.so un h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 8 ζ g0x0 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 ie cm h.so d0x1 y h.q.ha
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 9 ζ d0x0 g0x0 h.q.hi lm high.eq ie cm high.w2 high.w5 h.q.hL y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 10 ζ av high.eq h.q.he.1 high.w2 g0x1 h.b0 ie h.so un h.q.hL y g0x0
theorem JoinG73p512x338:Rules53 .g 512 ⟨107527772848230400,0,-301280646565324800,66558962283745800,84081360998916600,-150640323282662400,-40968810564484600,0,2699205161424491,74777351141520384,0,21556275217216000,-44477084255235782,0,4328095883456650,0,3025407376533900⟩:=by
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 24 ζ h.so h.q.hc h.bi h.q.hv.1 ezr d1x0 z0x0 z0x1 z0x3 ez d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 25 ζ z0x0 ez re ezr h.q.hc h.bi h.so un z0x1 z0x3 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 26 ζ h.q.hv.2 re h.q.hc h.so h.q.hv.1 z0x0 ut z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 27 ζ z0x0 d2x0 ezr h.q.hc h.bi d3x0 d1x0 h.pay.pole.1 re z0x1 z0x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 16 ζ d0x1 z0x0 d4x0 d2x0 h.q.hc h.bi ay ez ut z0x1 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 28 ζ d1x0 d5x0 z0x0 h.q.hc h.bi d2x0 d3x0 ut z0x1 z0x3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 17 ζ z0x0 erz d5x0 h.q.hc h.bi ez h.q.hv.1 ut z0x1 z0x3 h.oddLimit d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 11 ζ z0x0 d0x1 ez vr h.q.hv.2 h.q.hc h.bi h.q.hi ut z0x1 z0x3 d2x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 12 ζ h.so d0x1 ez z0x0 h.q.hc h.bi h.q.hi d0x2 h.pay.pole.1 ut z0x1 z0x3 ezr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 13 ζ d0x2 ez z0x0 ut h.q.hc h.bi h.q.hi h.q.he.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 13 ζ d0x2 ez z0x0 ut h.q.hc h.bi h.q.hi h.q.he.1 h.so z0x1 z0x3 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 14 ζ d0x2 ez z0x0 h.q.hc h.bi erz h.q.he.1 ut z0x1 z0x3 h.so d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 15 ζ d0x2 ez z0x0 h.q.hc h.bi h.so h.q.he.1 erz ut z0x1 z0x3 d0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 29 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 30 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k12 31 ζ ez h.q.hr h.q.hc h.bi erz h.q.hv.2 ut h.q.hL z0x1 h.q.hv.1 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k13 0 ζ h.q.hv.1 ez kwz h.q.hc h.bi kz ut h.q.hL z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 16 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.bi h.q.hv.2 ut h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 18 ζ z0x0 d0x0 h.q.he.2 h.so h.q.ha h.q.hc h.bi h.q.hv.2 h.q.hv.1 ut h.q.hL z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 17 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 d0x0 ut h.q.hL z0x1 hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 19 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hv.1 h.q.hc h.bi av d0x0 h.pay.pole.1 un h.q.hL z0x1 hg
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 4 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 18 ζ h.so ie h.q.he.2 her gr h.bi cm h.q.hi ut d0x1 z0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 19 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hL z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 20 ζ hw ie h.q.he.2 her gr h.bi ut cm h.q.hi h.q.hL z0x2 z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 21 ζ hw ie h.q.he.2 her gr h.bi cm h.q.hi ut h.q.hL z0x1 z0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k28 2 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut wax0 wax1 lmu hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 20 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 ut wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k28 3 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut wax3 wax0 hg wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 21 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 ut wax3 wax0 hg wax1
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k28 4 ζ hk h.q.hv.2 h.so h.q.ha wax0 h.q.hc h.bi h.q.he.2 h.q.hv.1 ut hg d0x0 lmu wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 22 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.bi h.q.he.2 ut hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k28 5 ζ hk h.q.hv.2 h.so rv d0x0 g0x0 h.bi h.q.he.2 av h.pay.pole.1 un re cm lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 23 ζ h.so hk h.q.he.2 d1x0 d0x0 g0x0 h.bi h.q.hv.2 ut cm wax0 d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 18 h.q.hv.2 re h.q.hv.1 ie h.b0 h.so hk d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 22 ζ re d1x0 h.q.he.2 hk g0x0 h.bi d4x0 ut cm wax0 wax2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 23 ζ uk hk h.q.he.2 d2x1 g0x0 h.bi uv h.q.hv.2 cm wax0 ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 24 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.bi h.q.hi h.q.he.2 ut cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f2 fg73k1 3 vr h.q.he.2 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 24 ζ d3x0 ie h.q.hi h.q.he.2 g0x0 h.bi h.so ut cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k28 6 ζ hk h.q.hv.2 h.so h.q.ha d0x0 h.q.hv.1 h.bi h.q.he.2 cm ut y hL lmu g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 25 ζ h.so hk h.q.hv.2 d0x0 h.q.he.2 h.bi cm re ut y rv lmu g0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 27 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k7 28 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 26 ζ hw h.so h.q.hv.1 la h.q.he.2 h.q.hc ut h.q.hv.2 hg high.eq wax1 wax2 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 27 ζ h.q.he.2 high.eq h.so h.q.hv.2 la h.q.hc h.bi hg h.q.hv.1 ut h.q.hL wax1 wax0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 28 ζ h.bi high.eq h.so h.q.hv.2 la h.q.hc h.q.he.2 hg h.q.hv.1 ut wax1 wax3 wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 29 h.q.hv.2 h.q.hv.1 h.so h.q.he.2 h.q.ha high.eq h.b0 hg d2x0 wax0)
      ·exact False.elim (WidePrice73.f9 fg73k8 31 h.q.hv.1 high.eq d2x0 hg h.q.ha h.so d1x0 ie h.b0 wax0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f2 fg73k1 10 d3x0 d4x0 d0x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 25 ζ d1x0 d4x0 h.so d2x0 g0x0 h.bi h.q.he.2 cm h.q.hL wax2 h.q.hv.2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 29 ζ h.q.he.2 high.eq d1x0 g0x0 h.bi d2x0 cm ut h.q.hL wax2 d3x0 wax0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d4x0 ay d3x1)
        ·rcases step53 k (332) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 30 ζ high.eq h.q.hv.2 d5x0 d3x1 h.q.hc h.q.he.2 d1x0 h.q.hv.1 ut h.q.hL wax2 h.so hg
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k23 31 ζ ut high.eq h.q.he.2 d5x0 h.q.hc h.bi d2x0 cm d3x1 h.q.hL wax2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 0 ζ h.so h.q.he.2 h.b0 h.q.hc h.q.hv.1 d3x2 hg ut h.q.hL wax2 high.eq wax0
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f6 fg73k5 28 h.q.he.2 high.eq d2x1 d3x0 d2x3 hg wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 1 ζ high.eq d3x0 h.q.hv.2 g0x0 h.bi h.q.hi ie cm ut h.q.hL wax2 d2x1 wax0
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x1 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k9 0 h.so hg d2x0 high.eq d0x2 h.q.he.2 h.q.hv.2 h.q.hv.1 h.b0 wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 26 ζ d2x0 h.so cm d0x1 g0x0 h.bi uv h.q.he.2 d0x0 ie h.q.hL wax2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 2 ζ av h.q.hv.2 high.w2 lm g0x0 h.bi h.q.he.2 cm high.eq d0x0 wax1 wax2 uv wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 3 ζ d0x2 h.q.he.2 h.q.hv.1 high.eq g0x0 h.bi cm ie ut wax1 wax2 high.w2 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 4 ζ cm h.q.ha lm g0x0 h.bi h.q.he.2 d0x1 d1x0 ut wax1 wax2 high.eq wax0
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 5 ζ h.q.he.2 d0x2 high.eq lm g0x0 h.bi d0x1 cm ut wax1 wax2 ie wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 6 ζ d0x2 cm d0x1 high.eq g0x0 h.bi h.q.he.2 lm ut wax1 wax2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 7 ζ lm h.q.hv.2 high.eq g0x0 h.bi h.q.he.2 cm high.w2 ut h.q.hL y7 high.w5 wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 8 ζ ge8 lm ut h.q.hv.2 g0x0 h.bi h.q.he.2 cm high.w2 high.w5 high.eq h.q.hL wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 9 ζ h.q.hv.1 high.eq h.q.hv.2 g0x1 h.bi d0x0 la h.q.he.2 h.so ut h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 10 ζ h.so la g0x1 high.eq h.q.hv.2 h.bi g0x0 h.q.he.2 h.q.hv.1 ut d0x1 y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 11 ζ h.q.hv.2 g0x1 d1x0 high.eq g0x0 h.bi h.q.he.2 av uv d4x0 h.q.hL y lm d0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 12 ζ g0x1 h.q.hv.2 d4x0 high.eq d2x0 g0x0 h.bi lm high.w2 h.q.he.2 h.q.hL y d0x0
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d1x0 d2x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 29 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 h.q.he.2 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 13 ζ h.q.he.2 d3x0 g0x1 d2x0 high.eq h.bi d1x1 g0x0 ut h.q.hL y d0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 14 ζ h.q.he.2 high.w2 g0x1 high.eq d3x0 h.bi h.q.hv.2 g0x0 ut h.q.hL y d3x1 d0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 15 ζ g0x1 g0x0 h.q.ha lm d3x0 h.q.he.2 d1x1 d2x0 ut h.q.hL y high.eq d0x0
      ·exact False.elim (WidePrice73.f4 fg73k3 0 h.bi d2x0 h.q.he.2 d1x1 d3x0)
     ·exact False.elim (WidePrice73.f6 fg73k5 11 d1x2 h.q.hi high.w2 h.q.he.2 d2x0 d2x1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 high.eq lm ie d1x1 ay d2x0)
     ·rcases step53 k (724) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k7 30 h.q.hv.1 high.eq d3x0 lm h.q.hv.2 g0x0 ie d0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 16 ζ d3x0 g0x0 d1x2 high.eq ie lm h.bi g0x1 ut h.q.hL y d1x1 h.q.he.2
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k7 12 d1x1 ay high.eq h.q.hv.1 lm ie d2x0)
     ·rcases step53 k (724) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k7 31 g0x0 h.q.hv.2 d3x0 high.eq lm h.q.hv.1 ie d0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 17 ζ g0x1 high.eq h.q.he.2 lm ie h.bi d1x1 d1x2 ut h.q.hL y d3x0 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 18 ζ h.q.hv.1 g0x1 h.q.hv.2 d0x0 h.bi high.eq la h.q.he.2 h.so ut h.q.hL y g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 19 ζ g0x1 la h.q.hv.2 high.eq h.q.hv.1 h.bi h.q.he.2 g0x0 h.so ut d0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 20 ζ d0x0 g0x0 lm h.q.he.2 high.eq h.bi high.w5 cm high.w2 h.q.hv.2 ut h.q.hL y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k24 21 ζ high.eq h.q.hv.2 high.w2 g0x1 lm la h.q.he.2 h.so h.bi ut h.q.hL y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
