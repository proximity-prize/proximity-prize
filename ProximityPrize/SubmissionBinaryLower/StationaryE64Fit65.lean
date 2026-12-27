import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section
section UnitBranchP128Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r1:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r2:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fg73r5:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r6:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def fg73r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r10:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r11:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r12:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fg73r13:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r14:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 1)
private noncomputable def fg73r15:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r16:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 0)
private noncomputable def fg73r17:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 3))
private noncomputable def fg73r18:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r19:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def fg73r20:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def fg73r21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r22:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r23:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r24:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r25:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 1)
private noncomputable def fg73r26:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 2)) (.v 1))
private noncomputable def fg73r27:FQ.R:=.le (.sub (.add (.v 2) (.v 1)) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r28:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def fg73r29:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fg73r30:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 2))
private noncomputable def fg73r31:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 3)) (.v 2))) (.mul (32) (.k 0))
private noncomputable def fg73r32:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def fg73r33:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r34:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def fg73r35:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r36:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r37:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r38:FQ.R:=.le (.v 3) (.k 44)
private noncomputable def fg73r39:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def fg73r40:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r41:FQ.R:=.le (.sub (.add (.v 1) (.v 2)) (.v 3)) (.mul (2) (.k 0))
private noncomputable def fg73r42:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fg73r43:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r44:FQ.R:=.le (.v 2) (.add (.v 3) (.v 0))
private noncomputable def fg73r45:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def fg73r46:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r47:FQ.R:=.le (.mul (32) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def fg73r48:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def fg73r49:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r50:FQ.R:=.le (.v 2) (.add (.v 3) (.v 1))
private noncomputable def fg73r51:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r52:FQ.R:=.le (.mul (128) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def fg73r53:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r54:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r55:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 64))
private noncomputable def fg73r57:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def fg73r58:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 8))
private noncomputable def fg73r59:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r60:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def fg73r61:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def fg73r62:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def fg73r63:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def fg73r64:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r65:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def fg73r66:FQ.R:=.le (.mul (64) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def fg73r67:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r68:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def fg73r69:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def fg73r70:FQ.R:=.le (.v 4) (.k 53)
private noncomputable def fg73r71:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def fg73r72:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r73:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def fg73r74:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def fg73r75:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r76:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 0)
private noncomputable def fg73r77:FQ.R:=.eq (.v 1) (.k 32)
private noncomputable def fg73r78:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fg73r79:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r80:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def fg73r81:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def fg73r82:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fg73r83:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 2)) (.k 1)) (.v 0)) (.v 3)) (.k 0)
private noncomputable def fg73r84:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def fg73r85:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r86:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def fg73r87:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 0)) (.v 3)) (.k 0)
private noncomputable def fg73r88:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 4)
private noncomputable def fg73r89:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fg73r90:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r91:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r92:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def fg73r93:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r94:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r95:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r96:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r97:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r98:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def fg73r99:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r100:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def fg73r101:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r102:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def fg73r103:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fg73r104:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 11))
private noncomputable def fg73r105:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r106:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r107:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r108:FQ.R:=.eq (.v 5) (.mul (3) (.k 32))
private noncomputable def fg73r109:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 31))
private noncomputable def fg73r110:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mulr (.v 4) (2))
private noncomputable def fg73r111:FQ.R:=.le (.mul (4) (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r112:FQ.R:=.le (.mul (4) (.add (.k 42) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r113:FQ.R:=.le (.v 4) (.mul (16) (.k 17))
private noncomputable def fg73r114:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def fg73r115:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def fg73r116:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 3)) (.k 1)) (.v 0)) (.v 1)) (.k 0)
private noncomputable def fg73r117:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def fg73r118:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4))) (.v 0))
private noncomputable def fg73r119:FQ.R:=.le (.mul (4) (.add (.k 25) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r120:FQ.R:=.le (.mul (4) (.add (.k 40) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r121:FQ.R:=.le (.v 4) (.mul (16) (.k 16))
private noncomputable def fg73r122:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def fg73r123:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def fg73r124:FQ.R:=.le (.sub (.sub (.mul (2) (.v 1)) (.v 2)) (.mul (6) (.v 3))) (.mul (4) (.v 4))
private noncomputable def fg73r125:FQ.R:=.le (.v 5) (.v 2)
private noncomputable def fg73r126:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def fg73r127:FQ.R:=.eq (.v 4) (.sub (.v 2) (.v 1))
private noncomputable def fg73r128:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r129:FQ.R:=.le (.v 4) (.neg (.k 1))
private noncomputable def fg73r130:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 64))
private noncomputable def fg73r131:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r132:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r133:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fg73r134:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r135:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def fg73r136:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r137:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fg73r138:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fg73r139:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def fg73r140:FQ.R:=.le (.v 3) (.k 45)
private noncomputable def fg73r141:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 1)
private noncomputable def fg73r142:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def fg73r143:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fg73r144:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 2)) (.k 1)) (.v 5)) (.v 0)) (.k 0)
private noncomputable def fg73r145:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fg73r146:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r147:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r148:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fg73r149:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r150:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 3)
private noncomputable def fg73r151:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def fg73r152:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r153:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def fg73r154:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fg73r155:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def fg73r156:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def fg73r157:FQ.R:=.le (.v 6) (.k 26)
private noncomputable def fg73r158:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def fg73r159:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r160:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def fg73r161:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r162:FQ.R:=.eq (.v 4) (.mul (3) (.k 32))
private noncomputable def fg73r163:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 32))
private noncomputable def fg73r164:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r165:FQ.R:=.eq (.v 2) (.k 128)
private noncomputable def fg73r166:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r167:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r168:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r169:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r170:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r171:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r172:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r173:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def fg73r174:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 6)) (.v 3))
private noncomputable def fg73r175:FQ.R:=.le (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mulr (.v 1) (2))
private noncomputable def fg73r176:FQ.R:=.le (.mul (4) (.add (.k 25) (.k 1))) (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r177:FQ.R:=.le (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0))) (.mul (4) (.k 40))
private noncomputable def fg73r178:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fg73r179:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def fg73r180:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def fg73r181:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r182:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def fg73r183:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def fg73r184:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def fg73r185:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r186:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r187:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fg73r188:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def fg73r189:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def fg73r190:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r191:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r192:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 0)) (.v 4)) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 1)))
private noncomputable def fg73r193:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r194:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 5)
private noncomputable def fg73r195:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 3)) (.v 1)))
private noncomputable def fg73r196:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fg73r197:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def fg73r198:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def fg73r199:FQ.R:=.le (.v 4) (.k 45)
private noncomputable def fg73r200:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fg73r201:FQ.R:=.le (.k 64) (.v 2)
private noncomputable def fg73r202:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def fg73r203:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def fg73r204:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def fg73r205:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fg73r206:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 21))
private noncomputable def fg73r207:FQ.R:=.le (.sub (.v 2) (.v 3)) (.v 2)
private noncomputable def fg73r208:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def fg73r209:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def fg73r210:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fg73r211:FQ.R:=.le (.v 6) (.k 44)
private noncomputable def fg73r212:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 5)
private noncomputable def fg73r213:FQ.R:=.le (.v 6) (.k 52)
private noncomputable def fg73r214:FQ.R:=.le (.v 4) (.k 43)
private noncomputable def fg73r215:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def fg73r216:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 3))) (.v 0))
private noncomputable def fg73r217:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 0)) (.v 5)) (.k 0)
private noncomputable def fg73r218:FQ.R:=.le (.v 6) (.k 86)
private noncomputable def fg73r219:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def fg73r220:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def fg73r221:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fg73r222:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 6)) (.v 3)))
private noncomputable def fg73r223:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r224:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fg73r225:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fg73r226:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fg73r227:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (32) (.k 2))
private noncomputable def fg73r228:FQ.R:=.le (.v 7) (.k 26)
private noncomputable def fg73r229:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fg73r230:FQ.R:=.le (.sub (.add (.mul (3) (.v 2)) (.v 0)) (.mul (2) (.v 1))) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 2)) (.v 5))
private noncomputable def fg73r231:FQ.R:=.le (.add (.v 0) (.v 3)) (.v 4)
private noncomputable def fg73r232:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def fg73r233:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fg73r234:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 7)) (.v 5)) (.k 1)) (.v 4)) (.v 1)) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r235:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def fg73r236:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def fg73r237:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 1))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def fg73r238:FQ.R:=.eq (.v 2) (.v 7)
private noncomputable def fg73r239:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def fg73r240:FQ.R:=.le (.mul (4) (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 5) (.v 1)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r241:FQ.R:=.le (.v 7) (.mul (16) (.k 16))
private noncomputable def fg73r242:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def fg73r243:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r244:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def fg73r245:FQ.R:=.eq (.v 6) (.v 7)
private noncomputable def fg73r246:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r247:FQ.R:=.le (.sub (.sub (.v 5) (.v 6)) (.v 4)) (.mul (2) (.neg (.k 42)))
private noncomputable def fg73r248:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r249:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fg73r250:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r251:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r252:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def fg73r253:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def fg73r254:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def fg73r255:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def fg73r256:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def fg73r257:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def fg73r258:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def fg73r259:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 64))
private noncomputable def fg73r260:FQ.R:=.le (.v 7) (.k 52)
private noncomputable def fg73r261:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 5)
private noncomputable def fg73r262:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 6))
private noncomputable def fg73r263:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r264:FQ.R:=.eq (.v 7) (.mul (3) (.k 64))
private noncomputable def fg73r265:FQ.R:=.le (.mul (4) (.k 64)) (.v 7)
private noncomputable def fg73r266:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def fg73r267:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 4)
private noncomputable def fg73r268:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r269:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fg73r270:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def fg73r271:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 1)) (.v 5)))
private noncomputable def fg73r272:FQ.R:=.le (.v 7) (.k 53)
private noncomputable def fg73r273:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def fg73r274:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def fg73r275:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fg73r276:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def fg73r277:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 5)
private noncomputable def fg73r278:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 3))
private noncomputable def fg73r279:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (32) (.k 2))
private noncomputable def fg73r280:FQ.R:=.eq (.v 7) (.mul (3) (.k 32))
private noncomputable def fg73r281:FQ.R:=.le (.mul (4) (.k 32)) (.v 7)
private noncomputable def fg73r282:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fg73r283:FQ.R:=.eq (.v 3) (.sub (.v 6) (.v 4))
private noncomputable def fg73r284:FQ.R:=.le (.v 7) (.mul (3) (.k 64))
private noncomputable def fg73r285:FQ.R:=.le (.sub (.mul (4) (.v 5)) (.mul (2) (.add (.v 6) (.v 1)))) (.v 7)
private noncomputable def fg73r286:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fg73r287:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def fg73r288:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r289:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def fg73r290:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fg73r291:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def fg73r292:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def fg73r293:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def fg73r294:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def fg73r295:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def fg73r296:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r297:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r298:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fg73r299:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def fg73r300:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def fg73r301:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (32) (.k 2))
private noncomputable def fg73r302:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 5)
private noncomputable def fg73r303:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r304:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fg73r305:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 8) (.v 5))
private noncomputable def fg73r306:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fg73r307:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 4)
private noncomputable def fg73r308:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r309:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fg73r310:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r311:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 0))
private noncomputable def fg73r312:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def fg73r313:FQ.R:=.le (.v 5) (.k 43)
private noncomputable def fg73r314:FQ.R:=.le (.v 4) (.k 21)
private noncomputable def fg73r315:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r316:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 1)))
private noncomputable def fg73r317:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def fg73r318:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (32) (.k 2))
private noncomputable def fg73r319:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r320:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def fg73r321:FQ.R:=.le (.v 7) (.k 2)
private noncomputable def fg73r322:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r323:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 42))
private noncomputable def fg73r324:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (128) (.k 2))
private noncomputable def fg73r325:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def fg73r326:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 0))) (.v 5))
private noncomputable def fg73r327:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 2))) (.mul (2) (.v 5))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r328:FQ.R:=.le (.mulr (.v 1) (3)) (.mul (2) (.add (.sub (.v 8) (.v 2)) (.v 6)))
private noncomputable def fg73r329:FQ.R:=.eq (.v 3) (.v 1)
private noncomputable def fg73r330:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def fg73r331:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r332:FQ.R:=.le (.add (.add (.v 8) (.v 4)) (.mul (2) (.v 5))) (.mul (4) (.k 54))
private noncomputable def fg73r333:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def fg73r334:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def fg73r335:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 2))
private noncomputable def fg73r336:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 25))
private noncomputable def fg73r337:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fg73r338:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 1))
private noncomputable def fg73r339:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r340:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def fg73r341:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fg73r342:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6)))
private noncomputable def fg73r343:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6))))) (.mul (2) (.v 8))
private noncomputable def fg73r344:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fg73r345:FQ.R:=.le (.v 8) (.k 154)
private noncomputable def fg73r346:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 7)
private noncomputable def fg73r347:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fg73r348:FQ.R:=.le (.v 8) (.k 156)
private noncomputable def fg73r349:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (32) (.k 2))
private noncomputable def fg73r350:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul (204682818) (.sub (.v 0) (.v 1))) (.mul (102332689) (.v 1))) (.mul (-116503898) (.v 2))) (.mul (56988830) (.v 3))) (.mul (34193528) (.sub (.v 4) (.v 5)))) (.mul (-11150482) (.v 6))) (.mul (-52429539) (.sub (.v 7) (.v 5)))) (.mul (13677321) (.v 8))) (.mul (5000000000) (.v 9))) (.k 0)
private noncomputable def fg73r351:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r352:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r353:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r354:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r355:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r356:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r357:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r358:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r359:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r360:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fg73r361:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 8)
private noncomputable def fg73r362:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 9))
private noncomputable def fg73r363:FQ.R:=.le (.sub (.sub (.mul (3) (.v 9)) (.mul (2) (.v 7))) (.v 8)) (.mul (2) (.k 51))
private noncomputable def fg73r364:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r365:FQ.R:=.le (.add (.add (.v 4) (.v 1)) (.mul (2) (.v 8))) (.mul (4) (.k 38))
private noncomputable def fg73r366:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def fg73r367:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 8)) (.v 3)) (.v 9))
private noncomputable def fg73r368:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 9)) (.v 6))) (.mulr (.v 7) (2))
private noncomputable def fg73r369:FQ.R:=.le (.sub (.sub (.mul (3) (.v 9)) (.mul (2) (.v 8))) (.v 0)) (.mul (2) (.k 51))
private noncomputable def fg73r370:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 7)
private noncomputable def fg73r371:FQ.R:=.le (.mul (4) (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 5) (.v 9)) (.v 1)) (.mul (2) (.v 8)))
private noncomputable def fg73r372:FQ.R:=.le (.add (.add (.v 4) (.v 1)) (.mul (2) (.v 8))) (.mul (4) (.k 42))
private noncomputable def fg73r373:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 6)
private noncomputable def fg73r374:FQ.R:=.le (.add (.v 4) (.v 1)) (.v 0)
private noncomputable def fg73r375:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 4))) (.v 0))
private noncomputable def fg73r376:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def fg73r377:FQ.R:=.le (.mulr (.v 8) (3)) (.mul (2) (.add (.sub (.v 9) (.v 5)) (.v 7)))
private noncomputable def fg73r378:FQ.R:=.eq (.v 6) (.v 8)
private noncomputable def fg73r379:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 8)
private noncomputable def fg73r380:FQ.R:=.le (.add (.add (.v 9) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 57))
private noncomputable def fg73r381:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fg73r382:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 0))) (.v 7))
private noncomputable def fg73r383:FQ.R:=.le (.add (.v 7) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 8)) (.v 9)) (.mul (3) (.v 0))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 0))
private noncomputable def fg73r384:FQ.R:=.eq (.v 6) (.mul (3) (.v 4))
private noncomputable def fg73r385:FQ.R:=.le (.mulr (.v 4) (8)) (.mul (2) (.add (.sub (.v 8) (.v 5)) (.v 9)))
private noncomputable def fg73r386:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r387:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r388:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 0))) (.v 6))
private noncomputable def fg73r389:FQ.R:=.le (.add (.v 6) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 7)) (.v 8)) (.mul (3) (.v 0))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 0))
private noncomputable def fg73r390:FQ.R:=.eq (.v 5) (.mul (3) (.v 9))
private noncomputable def fg73r391:FQ.R:=.le (.mulr (.v 9) (8)) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 8)))
private noncomputable def fg73r392:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r393:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 9)
private noncomputable def fg73r394:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 136))
private noncomputable def fg73r395:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 9)
private noncomputable def fg73r396:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 144))
private noncomputable def fg73r397:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 9)
private noncomputable def fg73r398:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 152))
private noncomputable def fg73r399:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 9)
private noncomputable def fg73r400:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 160))
private noncomputable def fg73r401:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 9)
private noncomputable def fg73r402:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 168))
private noncomputable def fg73r403:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 9)
private noncomputable def fg73r404:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 176))
private noncomputable def fg73r405:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 9)
private noncomputable def fg73r406:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 184))
private noncomputable def fg73r407:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 9)
private noncomputable def fg73r408:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 192))
private noncomputable def fg73r409:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 9)
private noncomputable def fg73r410:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 200))
private noncomputable def fg73r411:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 9)
private noncomputable def fg73r412:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 208))
private noncomputable def fg73r413:FQ.R:=.le (.mul (16) (.add (.k 26) (.k 1))) (.v 9)
private noncomputable def fg73r414:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 216))
private noncomputable def fg73r415:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def fg73r416:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 8)))
private noncomputable def fg73r417:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 1)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 8))) (.k 21)) (.mul (15) (.v 1))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 8))))) (.mul (2) (.v 9))
private noncomputable def fg73r418:FQ.R:=.le (.v 9) (.k 154)
private noncomputable def fg73r419:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 3)))
private noncomputable def fg73r420:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def fg73r421:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 5))) (.v 2)) (.v 0))) (.mul (35) (.v 0))) (.k 25)) (.mul (21) (.v 4))) (.v 9)
private noncomputable def fg73r422:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 1))
private noncomputable def fg73r423:FQ.R:=.le (.v 9) (.k 386)
private noncomputable def fg73r424:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 8)
private noncomputable def fg73r425:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (204682818) (.sub (.v 0) (.v 1))) (.mul (102332689) (.v 1))) (.mul (-116503898) (.v 2))) (.mul (56988830) (.v 3))) (.mul (34193528) (.sub (.v 4) (.v 5)))) (.mul (-11150482) (.v 6))) (.mul (-52429539) (.sub (.v 7) (.v 5)))) (.mul (13677321) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (50) (.v 10))) (.k 0)
private noncomputable def fg73r426:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r427:FQ.R:=.le (.k 32) (.v 10)
private noncomputable def fg73r428:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r429:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fg73r430:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r431:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r432:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r433:FQ.R:=.le (.sub (.v 10) (.k 32)) (.v 8)
private noncomputable def fg73r434:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r435:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def fg73r436:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r437:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 2))
private noncomputable def fg73r438:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 4)
private noncomputable def fg73r439:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fg73r440:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 13))
private noncomputable def fg73r441:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r442:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r443:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r444:FQ.R:=.eq (.v 10) (.k 32)
private noncomputable def fg73r445:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r446:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r447:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r448:FQ.R:=.le (.v 7) (.k 45)
private noncomputable def fg73r449:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r450:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fg73r451:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 12))
private noncomputable def fg73r452:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 7)
private noncomputable def fg73r453:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r454:FQ.R:=.le (.v 3) (.k 27)
private noncomputable def fg73r455:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 3)
private noncomputable def fg73r456:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 11) (.v 0))) (.v 6))
private noncomputable def fg73r457:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 11)) (.v 4))
private noncomputable def fg73r458:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r459:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r460:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 11)) (.v 0))
private noncomputable def fg73r461:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r462:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r463:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 1))
private noncomputable def fg73r464:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 11)
private noncomputable def fg73r465:FQ.R:=.le (.mul (32) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r466:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 11)
private noncomputable def fg73r467:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def fg73r468:FQ.R:=.le (.v 11) (.k 1)
private noncomputable def fg73r469:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fg73r470:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r471:FQ.R:=.le (.v 7) (.k 43)
private noncomputable def fg73r472:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 11)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r473:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 11))
private noncomputable def fg73r474:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 11))
private noncomputable def fg73r475:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 7)
private noncomputable def fg73r476:FQ.R:=.le (.v 11) (.k 2)
private noncomputable def fg73r477:FQ.R:=.le (.v 11) (.k 3)
private noncomputable def fg73r478:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r479:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 11)) (.k 0)
private noncomputable def fg73r480:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def fg73r481:FQ.R:=.eq (.v 10) (.mul (2) (.k 32))
private noncomputable def fg73r482:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r483:FQ.R:=.eq (.v 10) (.mul (3) (.k 32))
private noncomputable def fg73r484:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r485:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def fg73r486:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (500000450) (.sub (.v 0) (.v 1))) (.mul (116756135) (.v 1))) (.mul (-187178156) (.v 2))) (.mul (56383545) (.v 3))) (.mul (48054641) (.sub (.v 4) (.v 5)))) (.mul (-104437587) (.v 6))) (.mul (-59505004) (.sub (.v 7) (.v 5)))) (.mul (11884430) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (13734331) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r487:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r488:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fg73r489:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fg73r490:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r491:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def fg73r492:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r493:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r494:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r495:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r496:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r497:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def fg73r498:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r499:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r500:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def fg73r501:FQ.R:=.le (.k 32) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r502:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r503:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fg73r504:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (500000450) (.sub (.v 0) (.v 1))) (.mul (258697841) (.v 1))) (.mul (-347355571) (.v 2))) (.mul (136879242) (.v 3))) (.mul (103460711) (.sub (.v 4) (.v 5)))) (.mul (-96409151) (.v 6))) (.mul (-137011001) (.sub (.v 7) (.v 5)))) (.mul (7596276) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (33682650) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r505:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r506:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (405706762) (.sub (.v 0) (.v 1))) (.mul (312919090) (.v 1))) (.mul (-479099731) (.v 2))) (.mul (160755151) (.v 3))) (.mul (120878933) (.sub (.v 4) (.v 5)))) (.mul (-102253039) (.v 6))) (.mul (-160784122) (.sub (.v 7) (.v 5)))) (.mul (7759406) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (39943484) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r507:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150060278) (.sub (.v 0) (.v 1))) (.mul (70023347) (.v 1))) (.mul (-78564244) (.v 2))) (.mul (38028665) (.v 3))) (.mul (25455351) (.sub (.v 4) (.v 5)))) (.mul (-8098853) (.v 6))) (.mul (-36150847) (.sub (.v 7) (.v 5)))) (.mul (-2180087) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (8818279) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r508:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r509:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (500000450) (.sub (.v 0) (.v 1))) (.mul (425886913) (.v 1))) (.mul (-499999900) (.v 2))) (.mul (209661696) (.v 3))) (.mul (157816877) (.sub (.v 4) (.v 5)))) (.mul (-115074121) (.v 6))) (.mul (-210776955) (.sub (.v 7) (.v 5)))) (.mul (7301185) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (54075937) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r510:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (306479754) (.sub (.v 0) (.v 1))) (.mul (143225348) (.v 1))) (.mul (-153283468) (.v 2))) (.mul (79442556) (.v 3))) (.mul (47578645) (.sub (.v 4) (.v 5)))) (.mul (-121498519) (.v 6))) (.mul (-74096373) (.sub (.v 7) (.v 5)))) (.mul (11878518) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (21172144) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r511:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def fg73r512:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r513:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fg73r514:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def fg73r515:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r516:FQ.R:=.le (.sub (.v 11) (.v 12)) (.v 11)
private noncomputable def fg73r517:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 11) (.v 12))
private noncomputable def fg73r518:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 11) (.v 12))
private noncomputable def fg73r519:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (500000450) (.sub (.v 0) (.v 1))) (.mul (116756135) (.v 1))) (.mul (-187178156) (.v 2))) (.mul (56383545) (.v 3))) (.mul (48054641) (.sub (.v 4) (.v 5)))) (.mul (-104437587) (.v 6))) (.mul (-59505004) (.sub (.v 7) (.v 5)))) (.mul (11884430) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (13734331) (.v 11))) (.mul (53410724) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (558776) (.v 12))) (.k 0)
private noncomputable def fg73r520:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r521:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fg73r522:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r523:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fg73r524:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 0))
private noncomputable def fg73r525:FQ.R:=.le (.mul (32) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r526:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1))
private noncomputable def fg73r527:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r528:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 2))
private noncomputable def fg73r529:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r530:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fg73r531:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fg73r532:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fg73r533:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 8)) (.v 4))
private noncomputable def fg73r534:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r535:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fg73r536:FQ.R:=.eq (.v 12) (.mul (2) (.k 32))
private noncomputable def fg73r537:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fg73r538:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def fg73r539:FQ.R:=.eq (.v 12) (.mul (3) (.k 32))
private noncomputable def fg73r540:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 11))
private noncomputable def fg73r541:FQ.R:=.le (.v 4) (.k 64)
private noncomputable def fg73r542:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r543:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 4)
private noncomputable def fg73r544:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 7))
private noncomputable def fg73r545:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r546:FQ.R:=.le (.mul (32) (.add (.k 7) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r547:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fg73r548:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fg73r549:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r550:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def fg73r551:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fg73r552:FQ.R:=.le (.mul (2) (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r553:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (500000450) (.sub (.v 0) (.v 1))) (.mul (258697841) (.v 1))) (.mul (-347355571) (.v 2))) (.mul (136879242) (.v 3))) (.mul (103460711) (.sub (.v 4) (.v 5)))) (.mul (-96409151) (.v 6))) (.mul (-137011001) (.sub (.v 7) (.v 5)))) (.mul (7596276) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (33682650) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r554:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fg73r555:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 0))
private noncomputable def fg73r556:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def fg73r557:FQ.R:=.le (.mul (128) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r558:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fg73r559:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 11)
private noncomputable def fg73r560:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r561:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r562:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 2))
private noncomputable def fg73r563:FQ.R:=.eq (.v 12) (.k 128)
private noncomputable def fg73r564:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r565:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fg73r566:FQ.R:=.eq (.v 12) (.mul (2) (.k 128))
private noncomputable def fg73r567:FQ.R:=.eq (.v 12) (.mul (3) (.k 128))
private noncomputable def fg73r568:FQ.R:=.le (.v 4) (.k 256)
private noncomputable def fg73r569:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fg73r570:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fg73r571:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fg73r572:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r573:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (35266273) (.sub (.v 0) (.v 1))) (.mul (2633261) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (7871164) (.v 3))) (.mul (7445842) (.sub (.v 4) (.v 5)))) (.mul (-6243104) (.v 6))) (.mul (-1569501) (.sub (.v 7) (.v 5)))) (.mul (4774206) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (2291615) (.v 10))) (.mul (333643) (.v 11))) (.mul (381933) (.v 12))) (.k 0)
private noncomputable def fg73r574:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r575:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r576:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r577:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fg73r578:FQ.R:=.le (.mul (-6) (.k 64)) (.v 12)
private noncomputable def fg73r579:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fg73r580:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r581:FQ.R:=.le (.mul (-4) (.k 64)) (.v 12)
private noncomputable def fg73r582:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r583:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r584:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r585:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r586:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r587:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r588:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r589:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r590:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fg73r591:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r592:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (150060278) (.sub (.v 0) (.v 1))) (.mul (70023347) (.v 1))) (.mul (-78564244) (.v 2))) (.mul (38028665) (.v 3))) (.mul (25455351) (.sub (.v 4) (.v 5)))) (.mul (-8098853) (.v 6))) (.mul (-36150847) (.sub (.v 7) (.v 5)))) (.mul (-2180087) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (8818279) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r593:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fg73r594:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def fg73r595:FQ.R:=.le (.sub (.v 12) (.k 64)) (.v 11)
private noncomputable def fg73r596:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def fg73r597:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def fg73r598:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r599:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def fg73r600:FQ.R:=.eq (.v 12) (.mul (2) (.k 64))
private noncomputable def fg73r601:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fg73r602:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fg73r603:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r604:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def fg73r605:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fg73r606:FQ.R:=.eq (.v 12) (.mul (3) (.k 64))
private noncomputable def fg73r607:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def fg73r608:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (500000450) (.sub (.v 0) (.v 1))) (.mul (425886913) (.v 1))) (.mul (-499999900) (.v 2))) (.mul (209661696) (.v 3))) (.mul (157816877) (.sub (.v 4) (.v 5)))) (.mul (-115074121) (.v 6))) (.mul (-210776955) (.sub (.v 7) (.v 5)))) (.mul (7301185) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (54075937) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r609:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r610:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 0))
private noncomputable def fg73r611:FQ.R:=.le (.mul (64) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r612:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def fg73r613:FQ.R:=.le (.mul (64) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r614:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 7)
private noncomputable def fg73r615:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r616:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def fg73r617:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def fg73r618:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r619:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r620:FQ.R:=.le (.v 8) (.k 7)
private noncomputable def fg73r621:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r622:FQ.R:=.le (.v 7) (.k 87)
private noncomputable def fg73r623:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 3))
private noncomputable def fg73r624:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def fg73r625:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 23))
private noncomputable def fg73r626:FQ.R:=.le (.mul (2) (.add (.k 23) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r627:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 4))
private noncomputable def fg73r628:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r629:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fg73r630:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 7)
private noncomputable def fg73r631:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fg73r632:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fg73r633:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (306479754) (.sub (.v 0) (.v 1))) (.mul (143225348) (.v 1))) (.mul (-153283468) (.v 2))) (.mul (79442556) (.v 3))) (.mul (47578645) (.sub (.v 4) (.v 5)))) (.mul (-121498519) (.v 6))) (.mul (-74096373) (.sub (.v 7) (.v 5)))) (.mul (11878518) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (21172144) (.v 11))) (.mul (137540900) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r634:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def fg73r635:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 8)
private noncomputable def fg73r636:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fg73r637:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fg73r638:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (35266273) (.sub (.v 0) (.v 1))) (.mul (2633261) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (6980509) (.v 3))) (.mul (8336497) (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-2944634) (.sub (.v 7) (.v 5)))) (.mul (2587473) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (337428) (.v 11))) (.mul (143746) (.v 12))) (.k 0)
private noncomputable def fg73r639:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r640:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fg73r641:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fg73r642:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def fg73r643:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r644:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r645:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6142706) (.v 3))) (.mul (6142856) (.sub (.v 4) (.v 5)))) (.mul (-5098531) (.v 6))) (.mul (-1124719) (.sub (.v 7) (.v 5)))) (.mul (3844184) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (1845204) (.v 10))) (.mul (305504) (.v 11))) (.mul (307531) (.v 12))) (.k 0)
private noncomputable def fg73r646:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6043969) (.v 3))) (.mul (6241593) (.sub (.v 4) (.v 5)))) (.mul (-9546152) (.v 6))) (.mul (-3962559) (.sub (.v 7) (.v 5)))) (.mul (594366) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (54700) (.v 10))) (.mul (123911) (.v 11))) (.mul (247615) (.v 12))) (.mul (297267) (.v 13))) (.k 0)
private noncomputable def fg73r647:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r648:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (405706762) (.sub (.v 0) (.v 1))) (.mul (312919090) (.v 1))) (.mul (-479099731) (.v 2))) (.mul (160755151) (.v 3))) (.mul (120878933) (.sub (.v 4) (.v 5)))) (.mul (-102253039) (.v 6))) (.mul (-160784122) (.sub (.v 7) (.v 5)))) (.mul (7759406) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (39943484) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r649:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r650:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def fg73r651:FQ.R:=.le (.v 13) (.v 12)
private noncomputable def fg73r652:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (-1))
private noncomputable def fg73r653:FQ.R:=.le (.mulr (.v 13) (0)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r654:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (0))
private noncomputable def fg73r655:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fg73r656:FQ.R:=.le (.mulr (.v 13) (1)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r657:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (2))
private noncomputable def fg73r658:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6)) (.mul (2) (.k 51))
private noncomputable def fg73r659:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 11)
private noncomputable def fg73r660:FQ.R:=.le (.mul (4) (.add (.k 38) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r661:FQ.R:=.le (.v 13) (.mul (16) (.k 16))
private noncomputable def fg73r662:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6))
private noncomputable def fg73r663:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 39))
private noncomputable def fg73r664:FQ.R:=.le (.mul (4) (.add (.k 39) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r665:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 13)
private noncomputable def fg73r666:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 27))
private noncomputable def fg73r667:FQ.R:=.le (.mul (4) (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r668:FQ.R:=.le (.v 13) (.mul (16) (.k 17))
private noncomputable def fg73r669:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 13)
private noncomputable def fg73r670:FQ.R:=.le (.mulr (.v 13) (3)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r671:FQ.R:=.eq (.v 12) (.v 13)
private noncomputable def fg73r672:FQ.R:=.le (.mul (4) (.add (.k 54) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r673:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 42))
private noncomputable def fg73r674:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6)) (.mul (2) (.k 2))
private noncomputable def fg73r675:FQ.R:=.le (.mul (4) (.add (.k 57) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r676:FQ.R:=.le (.mul (2) (.add (.neg (.k 42)) (.k 1))) (.sub (.sub (.v 4) (.v 12)) (.v 6))
private noncomputable def fg73r677:FQ.R:=.eq (.v 12) (.mul (2) (.v 13))
private noncomputable def fg73r678:FQ.R:=.eq (.v 12) (.mul (3) (.v 13))
private noncomputable def fg73r679:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (7))
private noncomputable def fg73r680:FQ.R:=.le (.mulr (.v 13) (8)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r681:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6)) (.mul (2) (.k 0))
private noncomputable def fg73r682:FQ.R:=.le (.mul (4) (.add (.k 128) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r683:FQ.R:=.le (.mul (4) (.add (.k 136) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r684:FQ.R:=.le (.mul (4) (.add (.k 144) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r685:FQ.R:=.le (.v 13) (.mul (16) (.k 18))
private noncomputable def fg73r686:FQ.R:=.le (.mul (4) (.add (.k 152) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r687:FQ.R:=.le (.v 13) (.mul (16) (.k 19))
private noncomputable def fg73r688:FQ.R:=.le (.mul (4) (.add (.k 160) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r689:FQ.R:=.le (.v 13) (.mul (16) (.k 20))
private noncomputable def fg73r690:FQ.R:=.le (.mul (4) (.add (.k 168) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r691:FQ.R:=.le (.v 13) (.mul (16) (.k 21))
private noncomputable def fg73r692:FQ.R:=.le (.mul (4) (.add (.k 176) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r693:FQ.R:=.le (.v 13) (.mul (16) (.k 22))
private noncomputable def fg73r694:FQ.R:=.le (.mul (4) (.add (.k 184) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r695:FQ.R:=.le (.v 13) (.mul (16) (.k 23))
private noncomputable def fg73r696:FQ.R:=.le (.mul (4) (.add (.k 192) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r697:FQ.R:=.le (.v 13) (.mul (16) (.k 24))
private noncomputable def fg73r698:FQ.R:=.le (.mul (4) (.add (.k 200) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r699:FQ.R:=.le (.v 13) (.mul (16) (.k 25))
private noncomputable def fg73r700:FQ.R:=.le (.mul (4) (.add (.k 208) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r701:FQ.R:=.le (.v 13) (.mul (16) (.k 26))
private noncomputable def fg73r702:FQ.R:=.le (.mul (4) (.add (.k 216) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r703:FQ.R:=.le (.v 13) (.mul (16) (.k 27))
private noncomputable def fg73r704:FQ.R:=.le (.mul (16) (.add (.k 27) (.k 1))) (.v 13)
private noncomputable def fg73r705:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6))
private noncomputable def fg73r706:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (8))
private noncomputable def fg73r707:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6)) (.mul (2) (.k 1))
private noncomputable def fg73r708:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6))
private noncomputable def fg73r709:FQ.R:=.le (.mulr (.v 13) (9)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r710:FQ.R:=.le (.mul (4) (.v 13)) (.v 11)
private noncomputable def fg73r711:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 25))
private noncomputable def fg73r712:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul (2) (.v 7)))
private noncomputable def fg73r713:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r714:FQ.R:=.le (.add (.sub (.v 13) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r715:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 13))
private noncomputable def fg73r716:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (35266273) (.sub (.v 0) (.v 1))) (.mul (2633261) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (7871164) (.v 3))) (.mul (7445842) (.sub (.v 4) (.v 5)))) (.mul (-6243104) (.v 6))) (.mul (-1569501) (.sub (.v 7) (.v 5)))) (.mul (4774206) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-7063509) (.v 10))) (.mul (2291615) (.v 11))) (.mul (333643) (.v 12))) (.mul (381933) (.v 13))) (.k 0)
private noncomputable def fg73r717:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fg73r718:FQ.R:=.le (.sub (.v 10) (.k 64)) (.v 8)
private noncomputable def fg73r719:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r720:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r721:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r722:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fg73r723:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r724:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fg73r725:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def fg73r726:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r727:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r728:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r729:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fg73r730:FQ.R:=.le (.mul (4) (.k 64)) (.v 12)
private noncomputable def fg73r731:FQ.R:=.le (.mul (15) (.k 64)) (.v 13)
private noncomputable def fg73r732:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r733:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def fg73r734:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fg73r735:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 13)
private noncomputable def fg73r736:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (35266273) (.sub (.v 0) (.v 1))) (.mul (2633261) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (6980509) (.v 3))) (.mul (8336497) (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-2944634) (.sub (.v 7) (.v 5)))) (.mul (2587473) (.v 8))) (.mul (10281452) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-5662033) (.v 10))) (.mul (20) (.v 11))) (.mul (337428) (.v 12))) (.mul (143746) (.v 13))) (.k 0)
private noncomputable def fg73r737:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 13)
private noncomputable def fg73r738:FQ.R:=.le (.sub (.add (.mul (2) (.v 10)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r739:FQ.R:=.le (.mul (-15) (.k 64)) (.v 13)
private noncomputable def fg73r740:FQ.R:=.le (.mul (2) (.k 64)) (.v 12)
private noncomputable def fg73r741:FQ.R:=.le (.mul (6) (.k 64)) (.v 13)
private noncomputable def fg73r742:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r743:FQ.R:=.le (.mul (30) (.k 64)) (.v 13)
private noncomputable def fg73r744:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fg73r745:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fg73r746:FQ.R:=.le (.v 13) (.v 10)
private noncomputable def fg73r747:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fg73r748:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fg73r749:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fg73r750:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fg73r751:FQ.R:=.le (.mul (2) (.v 13)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r752:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fg73r753:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fg73r754:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 13))
private noncomputable def fg73r755:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r756:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fg73r757:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fg73r758:FQ.R:=.le (.mul (0) (.v 14)) (.v 13)
private noncomputable def fg73r759:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fg73r760:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fg73r761:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fg73r762:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fg73r763:FQ.R:=.le (.mul (2) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r764:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fg73r765:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fg73r766:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fg73r767:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fg73r768:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fg73r769:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r770:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r771:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r772:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r773:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fg73r774:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r775:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def fg73r776:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r777:FQ.R:=.le (.v 14) (.mul (2) (.k 64))
private noncomputable def fg73r778:FQ.R:=.le (.mul (0) (.k 64)) (.v 13)
private noncomputable def fg73r779:FQ.R:=.le (.v 14) (.mul (3) (.k 64))
private noncomputable def fg73r780:FQ.R:=.le (.mul (7) (.k 64)) (.v 13)
private noncomputable def fg73r781:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 12)
private noncomputable def fg73r782:FQ.R:=.le (.mul (2) (.k 64)) (.v 10)
private noncomputable def fg73r783:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 14))) (.v 13)
private noncomputable def fg73r784:FQ.R:=.le (.v 14) (.sub (.mul (4) (.v 10)) (.k 64))
private noncomputable def fg73r785:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r786:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def fg73r787:FQ.R:=.le (.mul (4) (.v 10)) (.v 14)
private noncomputable def fg73r788:FQ.R:=.eq (.v 10) (.mul (3) (.k 64))
private noncomputable def fg73r789:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def fg73r790:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fg73r791:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def fg73r792:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def fg73r793:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def fg73r794:FQ.R:=.le (.mul (3) (.k 64)) (.v 13)
private noncomputable def fg73r795:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fg73r796:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r797:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fg73r798:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fg73r799:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fg73r800:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fg73r801:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r802:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r803:FQ.R:=.eq (.v 10) (.mul (2) (.k 64))
private noncomputable def fg73r804:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fg73r805:FQ.R:=.le (.mul (4) (.k 64)) (.v 10)
private noncomputable def fg73r806:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (67687430) (.sub (.v 0) (.v 1))) (.mul (28840483) (.v 1))) (.mul (-38132058) (.v 2))) (.mul (5780003) (.v 3))) (.mul (25033018) (.sub (.v 4) (.v 5)))) (.mul (-10426111) (.v 6))) (.mul (-11559606) (.sub (.v 7) (.v 5)))) (.mul (-6204510) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1371013) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (20) (.v 12))) (.mul (745277) (.v 13))) (.mul (76165) (.v 14))) (.k 0)
private noncomputable def fg73r807:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fg73r808:FQ.R:=.le (.v 8) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r809:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r810:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r811:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fg73r812:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul (2) (.k 0))
private noncomputable def fg73r813:FQ.R:=.le (.add (.v 14) (.mul (2) (.v 10))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r814:FQ.R:=.le (.mul (-10) (.k 64)) (.v 13)
private noncomputable def fg73r815:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 15))
private noncomputable def fg73r816:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fg73r817:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 14))) (.v 13)
private noncomputable def fg73r818:FQ.R:=.le (.mul (-13) (.k 64)) (.v 13)
private noncomputable def fg73r819:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fg73r820:FQ.R:=.le (.mul (-9) (.k 64)) (.v 13)
private noncomputable def fg73r821:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6142706) (.v 3))) (.mul (6142856) (.sub (.v 4) (.v 5)))) (.mul (-5098531) (.v 6))) (.mul (-1124719) (.sub (.v 7) (.v 5)))) (.mul (3844184) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-5834925) (.v 10))) (.mul (1845204) (.v 11))) (.mul (305504) (.v 12))) (.mul (307531) (.v 13))) (.k 0)
private noncomputable def fg73r822:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r823:FQ.R:=.le (.sub (.v 10) (.v 14)) (.v 8)
private noncomputable def fg73r824:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fg73r825:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 14))
private noncomputable def fg73r826:FQ.R:=.le (.mul (3) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r827:FQ.R:=.eq (.v 10) (.v 14)
private noncomputable def fg73r828:FQ.R:=.le (.mul (4) (.v 14)) (.v 12)
private noncomputable def fg73r829:FQ.R:=.le (.mul (15) (.v 14)) (.v 13)
private noncomputable def fg73r830:FQ.R:=.le (.mul (7) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r831:FQ.R:=.le (.mul (8) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r832:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6043969) (.v 3))) (.mul (6241593) (.sub (.v 4) (.v 5)))) (.mul (-9546152) (.v 6))) (.mul (-3962559) (.sub (.v 7) (.v 5)))) (.mul (594366) (.v 8))) (.mul (12925190) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-3022041) (.v 10))) (.mul (54700) (.v 11))) (.mul (123911) (.v 12))) (.mul (247615) (.v 13))) (.mul (297267) (.v 14))) (.k 0)
private noncomputable def fg73r833:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def fg73r834:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def fg73r835:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def fg73r836:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def fg73r837:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r838:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 15)
private noncomputable def fg73r839:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def fg73r840:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def fg73r841:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 8)
private noncomputable def fg73r842:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r843:FQ.R:=.le (.mul (3) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r844:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def fg73r845:FQ.R:=.le (.mul (4) (.v 15)) (.v 12)
private noncomputable def fg73r846:FQ.R:=.le (.mul (3) (.v 15)) (.v 13)
private noncomputable def fg73r847:FQ.R:=.le (.mul (6) (.v 15)) (.v 14)
private noncomputable def fg73r848:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def fg73r849:FQ.R:=.le (.mul (0) (.v 15)) (.v 14)
private noncomputable def fg73r850:FQ.R:=.le (.mul (7) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r851:FQ.R:=.le (.mul (8) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r852:FQ.R:=.eq (.v 10) (.mul (2) (.v 15))
private noncomputable def fg73r853:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def fg73r854:FQ.R:=.le (.mul (11) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r855:FQ.R:=.eq (.v 10) (.mul (3) (.v 15))
private noncomputable def fg73r856:FQ.R:=.le (.mul (17) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r857:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fg73r858:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r859:FQ.R:=.le (.v 15) (.mul (2) (.k 64))
private noncomputable def fg73r860:FQ.R:=.le (.v 15) (.mul (3) (.k 64))
private noncomputable def fg73r861:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 12)
private noncomputable def fg73r862:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r863:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fg73r864:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fg73r865:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fg73r866:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fg73r867:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (67687430) (.sub (.v 0) (.v 1))) (.mul (28840483) (.v 1))) (.mul (-38132058) (.v 2))) (.mul (5780003) (.v 3))) (.mul (25033018) (.sub (.v 4) (.v 5)))) (.mul (-10426111) (.v 6))) (.mul (-11559606) (.sub (.v 7) (.v 5)))) (.mul (-6204510) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1371013) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-5265997) (.v 12))) (.mul (20) (.v 13))) (.mul (745277) (.v 14))) (.mul (76165) (.v 15))) (.k 0)
private noncomputable def fg73r868:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def fg73r869:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def fg73r870:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r871:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fg73r872:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def fg73r873:FQ.R:=.le (.mul (2) (.k 64)) (.v 14)
private noncomputable def fg73r874:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def fg73r875:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 7)
private noncomputable def fg73r876:FQ.R:=.le (.mul (4) (.k 64)) (.v 14)
private noncomputable def fg73r877:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def fg73r878:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def fg73r879:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def fg73r880:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fg73r881:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fg73r882:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def fg73r883:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fg73r884:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 7)
private noncomputable def fg73r885:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def fg73r886:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fg73r887:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 15))) (.v 13)
private noncomputable def fg73r888:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r889:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fg73r890:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fg73r891:FQ.R:=.le (.v 15) (.v 14)
private noncomputable def fg73r892:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fg73r893:FQ.R:=.le (.v 15) (.mul (2) (.v 14))
private noncomputable def fg73r894:FQ.R:=.le (.mul (2) (.v 14)) (.v 12)
private noncomputable def fg73r895:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 12)
private noncomputable def fg73r896:FQ.R:=.le (.v 15) (.mul (3) (.v 14))
private noncomputable def fg73r897:FQ.R:=.le (.mul (7) (.v 14)) (.v 13)
private noncomputable def fg73r898:FQ.R:=.le (.mul (2) (.v 14)) (.v 10)
private noncomputable def fg73r899:FQ.R:=.le (.add (.mul (-4) (.v 14)) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r900:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.v 14))
private noncomputable def fg73r901:FQ.R:=.le (.mul (4) (.v 10)) (.v 15)
private noncomputable def fg73r902:FQ.R:=.eq (.v 10) (.mul (3) (.v 14))
private noncomputable def fg73r903:FQ.R:=.le (.mul (4) (.v 14)) (.v 8)
private noncomputable def fg73r904:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fg73r905:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def fg73r906:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 14))
private noncomputable def fg73r907:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 15))
private noncomputable def fg73r908:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 14))
private noncomputable def fg73r909:FQ.R:=.le (.mul (-6) (.v 15)) (.v 13)
private noncomputable def fg73r910:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 14))
private noncomputable def fg73r911:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fg73r912:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fg73r913:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fg73r914:FQ.R:=.eq (.v 10) (.mul (2) (.v 14))
private noncomputable def fg73r915:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fg73r916:FQ.R:=.le (.mul (4) (.v 14)) (.v 10)
private noncomputable def fg73r917:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r918:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fg73r919:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def fg73r920:FQ.R:=.le (.sub (.v 16) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r921:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def fg73r922:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def fg73r923:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r924:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def fg73r925:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def fg73r926:FQ.R:=.le (.mul (1) (.v 15)) (.v 14)
private noncomputable def fg73r927:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 12)
private noncomputable def fg73r928:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def fg73r929:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def fg73r930:FQ.R:=.le (.add (.mul (-2) (.v 15)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def fg73r931:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r932:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 16)) (.v 4))
private noncomputable def fg73r933:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 15))
private noncomputable def fg73r934:FQ.R:=.le (.mul (-3) (.v 15)) (.v 14)
private noncomputable def fg73r935:FQ.R:=.le (.k 128) (.v 16)
private noncomputable def fg73r936:FQ.R:=.le (.v 16) (.v 10)
private noncomputable def fg73r937:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 16))
private noncomputable def fg73r938:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def fg73r939:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def fg73r940:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 15))
private noncomputable def fg73r941:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fg73r942:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r943:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r944:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r945:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fg73r946:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.v 15))
private noncomputable def fg73r947:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.v 15))
private noncomputable def fg73r948:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.v 15))
private noncomputable def fg73r949:FQ.R:=.le (.sub (.v 10) (.v 16)) (.v 8)
private noncomputable def fg73r950:FQ.R:=.eq (.v 10) (.mul (3) (.v 16))
private noncomputable def fg73r951:FQ.R:=.le (.mul (4) (.v 15)) (.v 8)
private noncomputable def fg73r952:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fg73r953:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def fg73r954:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r955:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r956:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def fg73r957:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def fg73r958:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 14)
private noncomputable def fg73r959:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def fg73r960:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 12)) (.k 64))
private noncomputable def fg73r961:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def fg73r962:FQ.R:=.le (.mul (4) (.v 12)) (.v 16)
private noncomputable def fg73r963:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 16)
private noncomputable def fg73r964:FQ.R:=.le (.v 16) (.k 391)
private noncomputable def fg73r965:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fg73r966:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r967:FQ.R:=.le (.mul (0) (.v 15)) (.v 13)
private noncomputable def fg73r968:FQ.R:=.le (.mul (7) (.v 15)) (.v 13)
private noncomputable def fg73r969:FQ.R:=.le (.add (.mul (-4) (.v 15)) (.mul (2) (.v 16))) (.v 13)
private noncomputable def fg73r970:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fg73r971:FQ.R:=.eq (.v 10) (.v 16)
private noncomputable def fg73r972:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 16))
private noncomputable def fg73r973:FQ.R:=.le (.mul (-6) (.v 16)) (.v 13)
private noncomputable def fg73r974:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def fg73r975:FQ.R:=.le (.mul (-4) (.v 16)) (.v 14)
private noncomputable def fg73r976:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r977:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 13)
private noncomputable def fg73r978:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def fg73r979:FQ.R:=.le (.mul (2) (.v 16)) (.v 12)
private noncomputable def fg73r980:FQ.R:=.le (.mul (1) (.v 16)) (.v 14)
private noncomputable def fg73r981:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 12)
private noncomputable def fg73r982:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def fg73r983:FQ.R:=.le (.mul (6) (.v 16)) (.v 14)
private noncomputable def fg73r984:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r985:FQ.R:=.le (.mul (2) (.v 16)) (.v 10)
private noncomputable def fg73r986:FQ.R:=.le (.add (.mul (-2) (.v 16)) (.mul (2) (.v 17))) (.v 14)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r2,fg73r0],[1,1]⟩,⟨[fg73r3,fg73r4],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r5,fg73r0,fg73r6],[1,1,1]⟩,⟨[fg73r5,fg73r7,fg73r8],[1,1,1]⟩,⟨[fg73r9,fg73r10,fg73r11],[1,1,1]⟩,⟨[fg73r12,fg73r1,fg73r13],[1,1,1]⟩,⟨[fg73r9,fg73r14,fg73r15],[1,1,1]⟩,⟨[fg73r5,fg73r16,fg73r17],[1,1,1]⟩,⟨[fg73r18,fg73r19,fg73r20],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r21,fg73r22,fg73r23,fg73r24],[2,1,1,3]⟩,⟨[fg73r9,fg73r25,fg73r26,fg73r27],[2,3,1,2]⟩,⟨[fg73r9,fg73r22,fg73r28,fg73r29],[3,1,1,2]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r9,fg73r30,fg73r31,fg73r32,fg73r33],[2,1,1,3,2]⟩,⟨[fg73r9,fg73r34,fg73r35,fg73r36,fg73r37],[3,2,1,1,2]⟩,⟨[fg73r21,fg73r22,fg73r23,fg73r38,fg73r39],[2,1,1,3,3]⟩,⟨[fg73r40,fg73r41,fg73r1,fg73r42],[1,1,-1,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 4 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r43,fg73r44,fg73r45,fg73r46,fg73r47],[2,2,2,-2,1]⟩,⟨[fg73r43,fg73r44,fg73r48,fg73r46,fg73r47],[2,2,2,-2,1]⟩,⟨[fg73r21,fg73r49,fg73r50,fg73r51,fg73r52],[2,2,2,2,1]⟩,⟨[fg73r43,fg73r44,fg73r45,fg73r46,fg73r52],[2,2,2,-2,1]⟩,⟨[fg73r21,fg73r53,fg73r54,fg73r55,fg73r24,fg73r35],[4,1,1,1,3,2]⟩,⟨[fg73r56,fg73r57,fg73r58,fg73r59,fg73r60],[1,4,4,-4,4]⟩,⟨[fg73r21,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65],[2,2,-1,1,1,4]⟩,⟨[fg73r43,fg73r44,fg73r45,fg73r46,fg73r66],[2,2,2,-2,1]⟩,⟨[fg73r67,fg73r68,fg73r69,fg73r70,fg73r24,fg73r71],[2,1,4,2,2,4]⟩,⟨[fg73r9,fg73r72,fg73r73,fg73r74,fg73r75],[1,2,2,1,1]⟩,⟨[fg73r67,fg73r76,fg73r77,fg73r78,fg73r55,fg73r79],[1,1,2,1,1,1]⟩,⟨[fg73r21,fg73r80,fg73r81,fg73r82,fg73r83,fg73r84],[1,4,-2,1,1,3]⟩,⟨[fg73r21,fg73r85,fg73r86,fg73r87,fg73r88,fg73r89],[1,1,2,1,3,2]⟩,⟨[fg73r21,fg73r90,fg73r91,fg73r92],[1,1,1,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 5 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r9,fg73r53,fg73r93,fg73r94,fg73r95,fg73r96],[2,1,1,1,-3,1]⟩,⟨[fg73r97,fg73r98,fg73r99,fg73r46,fg73r96],[1,1,1,-5,1]⟩,⟨[fg73r9,fg73r80,fg73r100,fg73r101,fg73r102,fg73r103,fg73r104],[19,8,2,3,3,6,12]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109],[5,3,3,3,1,-4,6]⟩,⟨[fg73r9,fg73r110,fg73r111,fg73r112,fg73r113],[8,1,2,2,2]⟩,⟨[fg73r21,fg73r114,fg73r115,fg73r116,fg73r117,fg73r118],[2,2,1,1,2,1]⟩,⟨[fg73r9,fg73r110,fg73r119,fg73r120,fg73r121],[8,1,2,2,2]⟩,⟨[fg73r21,fg73r90,fg73r91,fg73r122,fg73r123],[4,4,4,1,4]⟩,⟨[fg73r21,fg73r124,fg73r125,fg73r126,fg73r127,fg73r128,fg73r129],[6,1,6,6,-7,5,11]⟩,⟨[fg73r9,fg73r61,fg73r81,fg73r130,fg73r131,fg73r59,fg73r132],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r106,fg73r133,fg73r134,fg73r135],[5,3,3,3,4,1,6]⟩,⟨[fg73r9,fg73r53,fg73r93,fg73r95,fg73r96,fg73r94],[2,1,1,-3,1,1]⟩,⟨[fg73r97,fg73r98,fg73r46,fg73r96,fg73r99],[1,1,-5,1,1]⟩,⟨[fg73r9,fg73r61,fg73r100,fg73r101,fg73r102,fg73r82,fg73r136],[19,8,2,3,3,6,12]⟩,⟨[fg73r9,fg73r61,fg73r100,fg73r101,fg73r102,fg73r137,fg73r138],[7,8,2,3,3,12,6]⟩,⟨[fg73r9,fg73r139,fg73r101,fg73r86,fg73r102,fg73r140,fg73r141],[11,2,5,8,5,8,10]⟩,⟨[fg73r5,fg73r142,fg73r143,fg73r144,fg73r8,fg73r145,fg73r146],[2,1,2,1,2,4,3]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r147,fg73r148,fg73r149,fg73r150],[2,5,5,1,4,4,5]⟩,⟨[fg73r21,fg73r90,fg73r91,fg73r151,fg73r123],[4,4,4,1,4]⟩]
private theorem fg73k5:WidePrice73.allOkay73 6 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r21,fg73r49,fg73r152,fg73r153,fg73r154,fg73r155,fg73r156,fg73r157],[10,4,6,2,8,5,2,10]⟩,⟨[fg73r9,fg73r158,fg73r159,fg73r160,fg73r161,fg73r96,fg73r162,fg73r163],[3,1,-1,1,-5,-1,-2,3]⟩,⟨[fg73r21,fg73r85,fg73r101,fg73r164,fg73r165,fg73r166,fg73r167,fg73r168],[8,3,4,9,6,1,3,6]⟩,⟨[fg73r21,fg73r152,fg73r169,fg73r170,fg73r171,fg73r172],[3,3,1,2,1,2]⟩,⟨[fg73r9,fg73r34,fg73r173,fg73r95,fg73r174,fg73r175,fg73r176,fg73r177],[2,2,-1,-6,2,1,3,2]⟩,⟨[fg73r9,fg73r158,fg73r178,fg73r179,fg73r180,fg73r161,fg73r96,fg73r181],[3,1,2,-1,1,-5,-1,3]⟩,⟨[fg73r21,fg73r49,fg73r152,fg73r153,fg73r182,fg73r148,fg73r183,fg73r184],[10,4,6,2,5,8,2,10]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r178,fg73r186,fg73r187,fg73r188,fg73r189],[3,3,5,6,1,-1,1,9]⟩,⟨[fg73r9,fg73r53,fg73r190,fg73r191,fg73r143,fg73r192,fg73r193,fg73r194],[2,2,1,1,2,1,2,3]⟩,⟨[fg73r9,fg73r139,fg73r101,fg73r195,fg73r86,fg73r102,fg73r196,fg73r184],[11,2,5,5,8,5,2,10]⟩,⟨[fg73r9,fg73r61,fg73r81,fg73r197,fg73r191,fg73r198,fg73r199,fg73r200],[11,12,-10,2,5,5,18,10]⟩,⟨[fg73r21,fg73r49,fg73r201,fg73r202,fg73r203,fg73r204,fg73r205,fg73r206],[6,4,2,2,2,3,3,3]⟩,⟨[fg73r21,fg73r49,fg73r207,fg73r133,fg73r208,fg73r209,fg73r210,fg73r211],[3,2,3,4,1,1,3,6]⟩,⟨[fg73r21,fg73r49,fg73r152,fg73r153,fg73r182,fg73r148,fg73r212,fg73r213],[10,6,4,2,5,8,2,10]⟩,⟨[fg73r21,fg73r49,fg73r152,fg73r153,fg73r155,fg73r154,fg73r156,fg73r157],[10,4,6,2,5,8,2,10]⟩,⟨[fg73r21,fg73r49,fg73r201,fg73r202,fg73r203,fg73r204,fg73r205,fg73r214],[6,1,2,5,2,3,3,3]⟩,⟨[fg73r21,fg73r53,fg73r201,fg73r215,fg73r216,fg73r217,fg73r218],[1,3,4,3,1,3,3]⟩]
private theorem fg73k6:WidePrice73.allOkay73 7 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r21,fg73r152,fg73r159,fg73r219,fg73r220,fg73r154,fg73r171,fg73r221,fg73r222],[5,5,1,1,3,6,1,6,3]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r223,fg73r224,fg73r225,fg73r226,fg73r227,fg73r228],[7,3,1,1,6,-3,3,1,5]⟩,⟨[fg73r21,fg73r152,fg73r159,fg73r154,fg73r229,fg73r230,fg73r222,fg73r228],[12,8,2,4,2,4,3,6]⟩,⟨[fg73r21,fg73r114,fg73r231,fg73r232,fg73r233,fg73r234,fg73r117,fg73r235],[3,2,1,1,2,1,2,3]⟩,⟨[fg73r9,fg73r236,fg73r237,fg73r191,fg73r238,fg73r239,fg73r82,fg73r240,fg73r241],[193,2,12,33,40,33,66,60,40]⟩,⟨[fg73r21,fg73r242,fg73r243,fg73r244,fg73r245,fg73r246,fg73r247,fg73r241,fg73r51],[3,3,3,1,2,3,6,2,8]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r249,fg73r250,fg73r251,fg73r252],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r249,fg73r250,fg73r251,fg73r253],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r249,fg73r251,fg73r254,fg73r255],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r21,fg73r114,fg73r243,fg73r244,fg73r256,fg73r257,fg73r258],[3,1,3,1,2,2,1]⟩,⟨[fg73r21,fg73r49,fg73r152,fg73r169,fg73r170,fg73r148,fg73r259,fg73r260],[12,8,4,4,12,8,-3,12]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r261,fg73r262,fg73r263,fg73r264],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r261,fg73r262,fg73r263,fg73r265],[14,6,1,2,2,5,-1,2,2]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r223,fg73r225,fg73r266,fg73r267,fg73r268,fg73r269],[7,3,1,1,2,1,5,2,4]⟩,⟨[fg73r9,fg73r236,fg73r270,fg73r191,fg73r271,fg73r86,fg73r239,fg73r272],[7,2,6,3,3,4,3,6]⟩,⟨[fg73r21,fg73r152,fg73r169,fg73r170,fg73r273,fg73r148,fg73r272,fg73r24],[6,6,2,6,3,4,6,4]⟩,⟨[fg73r21,fg73r114,fg73r243,fg73r232,fg73r274,fg73r275,fg73r276,fg73r277,fg73r278],[5,7,5,7,1,18,3,12,7]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r223,fg73r224,fg73r225,fg73r227,fg73r226,fg73r228],[7,3,1,1,6,-3,1,3,5]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r261,fg73r262,fg73r279,fg73r280],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r261,fg73r262,fg73r279,fg73r281],[14,6,1,2,2,5,-1,2,2]⟩,⟨[fg73r21,fg73r152,fg73r159,fg73r222,fg73r154,fg73r229,fg73r230,fg73r228],[12,8,2,3,4,2,4,6]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r223,fg73r282,fg73r283,fg73r284,fg73r285,fg73r286],[16,8,2,2,4,-2,1,1,6]⟩,⟨[fg73r9,fg73r236,fg73r270,fg73r86,fg73r287,fg73r288,fg73r289,fg73r184],[14,4,12,8,-3,6,6,12]⟩]
private theorem fg73k7:WidePrice73.allOkay73 8 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r290,fg73r291,fg73r292,fg73r293,fg73r294],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[fg73r21,fg73r49,fg73r185,fg73r106,fg73r248,fg73r290,fg73r291,fg73r292,fg73r293,fg73r295],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r106,fg73r296,fg73r297,fg73r298,fg73r299,fg73r300,fg73r301],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[fg73r21,fg73r53,fg73r54,fg73r302,fg73r303,fg73r233,fg73r304,fg73r305,fg73r306,fg73r307],[7,1,1,3,3,6,3,3,2,4]⟩,⟨[fg73r9,fg73r53,fg73r185,fg73r308,fg73r309,fg73r310,fg73r311,fg73r312,fg73r313,fg73r314],[3,5,2,2,6,-3,3,3,4,4]⟩,⟨[fg73r9,fg73r53,fg73r185,fg73r315,fg73r309,fg73r310,fg73r316,fg73r313,fg73r317,fg73r318],[8,5,1,1,8,-4,4,3,2,2]⟩,⟨[fg73r9,fg73r53,fg73r185,fg73r106,fg73r319,fg73r309,fg73r310,fg73r320,fg73r321,fg73r318],[10,1,7,3,3,8,-4,5,1,3]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r106,fg73r296,fg73r297,fg73r322,fg73r299,fg73r323,fg73r324],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[fg73r21,fg73r325,fg73r326,fg73r327,fg73r288,fg73r328,fg73r329,fg73r330,fg73r331,fg73r332],[47,75,3,18,73,45,60,73,99,90]⟩,⟨[fg73r9,fg73r53,fg73r185,fg73r106,fg73r133,fg73r333,fg73r334,fg73r335,fg73r336,fg73r288],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r106,fg73r296,fg73r297,fg73r337,fg73r299,fg73r336,fg73r338],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r106,fg73r339,fg73r249,fg73r310,fg73r340,fg73r341,fg73r336],[5,7,3,1,1,6,-3,1,3,5]⟩,⟨[fg73r9,fg73r85,fg73r101,fg73r86,fg73r342,fg73r343,fg73r344,fg73r345,fg73r346,fg73r347],[43,20,21,40,1,1,20,2,40,30]⟩,⟨[fg73r9,fg73r85,fg73r101,fg73r86,fg73r342,fg73r343,fg73r344,fg73r346,fg73r348,fg73r347],[43,20,21,40,1,1,20,40,2,30]⟩,⟨[fg73r21,fg73r53,fg73r54,fg73r302,fg73r303,fg73r349,fg73r307,fg73r233,fg73r304,fg73r101],[7,1,1,3,2,1,5,4,2,3]⟩]
private theorem fg73k8:WidePrice73.allOkay73 9 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r350,fg73r351,fg73r185,fg73r53,fg73r352,fg73r353,fg73r354,fg73r355,fg73r356,fg73r357,fg73r358],[1,13677321,19774726,11150331,95264449,18236011,10018236011,5000000000,11150482,20516808,23043046]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r359,fg73r360,fg73r291,fg73r361,fg73r362,fg73r363,fg73r364,fg73r365],[23,9,3,3,4,4,11,-3,1,2,6]⟩,⟨[fg73r9,fg73r53,fg73r105,fg73r106,fg73r296,fg73r297,fg73r366,fg73r367,fg73r368,fg73r369,fg73r370],[5,21,9,9,3,3,8,-9,3,5,2]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r359,fg73r291,fg73r361,fg73r362,fg73r371,fg73r372,fg73r373],[14,6,2,2,2,6,-1,1,4,2]⟩,⟨[fg73r21,fg73r53,fg73r207,fg73r374,fg73r375,fg73r376,fg73r377,fg73r378,fg73r210,fg73r379,fg73r380],[40,33,33,33,1,6,15,20,33,25,30]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r381,fg73r382,fg73r383,fg73r384,fg73r385,fg73r386,fg73r387],[5,29,45,36,108,3,18,-12,9,43,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r393,fg73r394],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r395,fg73r396],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r397,fg73r398],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r399,fg73r400],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r401,fg73r402],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r403,fg73r404],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r405,fg73r406],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r407,fg73r408],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r409,fg73r410],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r411,fg73r412],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r21,fg73r53,fg73r185,fg73r106,fg73r388,fg73r389,fg73r390,fg73r391,fg73r392,fg73r413,fg73r414],[5,29,45,36,3,18,-12,9,43,108,54]⟩,⟨[fg73r9,fg73r114,fg73r115,fg73r191,fg73r415,fg73r148,fg73r416,fg73r417,fg73r212,fg73r418,fg73r117],[43,70,60,21,20,120,1,1,100,2,70]⟩,⟨[fg73r21,fg73r53,fg73r419,fg73r374,fg73r251,fg73r420,fg73r275,fg73r421,fg73r422,fg73r423,fg73r424],[111,289,35,289,80,20,240,9,35,9,360]⟩]
private theorem fg73k9:WidePrice73.allOkay73 10 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r425,fg73r351,fg73r185,fg73r296,fg73r352,fg73r353,fg73r354,fg73r355,fg73r426,fg73r427,fg73r358,fg73r35],[1,13677321,38506974,9366275,63597411,38752718,10029386443,5000000000,11150432,50,13676821,20516606]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r355,fg73r427,fg73r358,fg73r24,fg73r364],[1,13677321,11150432,31667139,84114118,18236011,10018236011,5000000000,50,34193528,43559854,20516808]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r352,fg73r428,fg73r354,fg73r427,fg73r89,fg73r161,fg73r429,fg73r430],[1,13677321,11150432,102332689,102350129,5000000000,18236011,50,47870248,116503898,34193528,52429539]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r355,fg73r431,fg73r427,fg73r358,fg73r138],[1,13677321,11150432,31667139,84114118,18236011,10061795865,5000000000,43559854,50,34193528,20516808]⟩,⟨[fg73r425,fg73r268,fg73r185,fg73r432,fg73r352,fg73r354,fg73r355,fg73r433,fg73r427,fg73r434,fg73r435,fg73r436],[1,138804812,328255258,7085680,102350129,10018236011,5000000000,13677321,13677371,109418369,127654380,28494415]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r185,fg73r352,fg73r353,fg73r428,fg73r354,fg73r427,fg73r437,fg73r306,fg73r438],[4,54709284,44601728,352645920,204735138,204665378,20000000000,72944044,200,2526389,176322658,131721334]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r352,fg73r428,fg73r354,fg73r427,fg73r437,fg73r439,fg73r24,fg73r440],[2,27354642,58772886,204665378,204700258,10000000000,36472022,100,52429539,218836738,233007796,36472022]⟩,⟨[fg73r425,fg73r351,fg73r441,fg73r21,fg73r185,fg73r352,fg73r353,fg73r428,fg73r354,fg73r427,fg73r437,fg73r442],[3,41031963,21259040,88161329,88161782,197632018,109418369,15000000000,54708033,150,23935124,54710336]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r443,fg73r444,fg73r24,fg73r445,fg73r436,fg73r446],[5,68386605,85453528,511750645,25000000000,91180055,109418369,437673226,642960454,60440964,142472075,18238314]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r427,fg73r447,fg73r24,fg73r436,fg73r446,fg73r448],[1,13677321,182364615,102350129,5000000000,18236011,50,80031926,36471972,28494415,91182358,109418369]⟩,⟨[fg73r425,fg73r351,fg73r352,fg73r428,fg73r354,fg73r443,fg73r444,fg73r24,fg73r449,fg73r450,fg73r451,fg73r452],[19,259869099,1944652451,95000000000,346484209,353084259,1412336086,2124124164,89449898,1082787770,762660004,769260054]⟩,⟨[fg73r425,fg73r351,fg73r352,fg73r428,fg73r354,fg73r447,fg73r443,fg73r444,fg73r24,fg73r436,fg73r453,fg73r454],[1,13677321,102350129,5000000000,18236011,80032926,36473123,145892442,36470972,64968038,18237112,72947246]⟩,⟨[fg73r425,fg73r351,fg73r441,fg73r21,fg73r352,fg73r428,fg73r354,fg73r443,fg73r444,fg73r24,fg73r436,fg73r455],[1,13677321,25321590,11152634,102350129,5000000000,18236011,18236011,72943994,116503898,19375258,18238314]⟩]
private theorem fg73k10:WidePrice73.allOkay73 11 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r425,fg73r351,fg73r441,fg73r53,fg73r352,fg73r353,fg73r354,fg73r447,fg73r456,fg73r457,fg73r458,fg73r444,fg73r459],[3,41031963,13680326,71804919,293372061,85483245,54708033,7578714,23935124,71805372,30775212,47870098,15000000000]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r185,fg73r432,fg73r353,fg73r354,fg73r355,fg73r427,fg73r460,fg73r457,fg73r437,fg73r451],[2,27354642,51704646,197632320,7103120,7068240,20036472022,10000000000,197632118,98816009,-98816009,48895419,128219791]⟩,⟨[fg73r425,fg73r351,fg73r185,fg73r353,fg73r354,fg73r355,fg73r427,fg73r447,fg73r460,fg73r461,fg73r457,fg73r462,fg73r463],[6,82063926,1009369110,160028770,60109416066,30000000000,277649006,160133410,227036002,365859749,-138824353,88211649,216098282]⟩,⟨[fg73r425,fg73r351,fg73r441,fg73r21,fg73r352,fg73r354,fg73r355,fg73r464,fg73r457,fg73r444,fg73r453,fg73r462,fg73r465],[1,13677321,189450295,102332689,102350129,10367747705,5000000000,116503898,109418369,218836688,200600727,225922267,28494415]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r353,fg73r354,fg73r355,fg73r427,fg73r460,fg73r457,fg73r466,fg73r306,fg73r467],[2,27354642,88161480,124147445,35951085,20036472022,10000000000,136774212,22300864,-68387056,46086192,2526238,114994185]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r354,fg73r355,fg73r457,fg73r444,fg73r468,fg73r437,fg73r453,fg73r439,fg73r24],[4,54709284,409330756,409400516,40072944044,20000000000,58772886,117545572,58772886,75472635,44601728,378900590,466015592]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r447,fg73r460,fg73r457,fg73r444,fg73r468,fg73r453,fg73r161],[1,13677321,120816494,45361299,5000000000,18236011,75472635,28494415,23935124,47870198,52429539,58128652,-72946397]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r352,fg73r354,fg73r355,fg73r457,fg73r444,fg73r468,fg73r469,fg73r24,fg73r437],[4,54709284,44601728,409330756,409400516,40072944044,20000000000,36472022,72943844,36472022,401201454,466015592,86623067]⟩,⟨[fg73r425,fg73r351,fg73r441,fg73r21,fg73r352,fg73r354,fg73r355,fg73r457,fg73r458,fg73r444,fg73r468,fg73r24,fg73r436],[1,13677321,189450295,102332689,102350129,10018236011,5000000000,109418369,200600727,218836688,109418369,116503898,28494415]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r352,fg73r428,fg73r354,fg73r457,fg73r444,fg73r468,fg73r469,fg73r161,fg73r437],[4,54709284,44601728,409330756,409400516,20000000000,72944044,36472022,72943844,36472022,401201454,466015592,86623067]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r447,fg73r457,fg73r458,fg73r444,fg73r468,fg73r161,fg73r436],[1,13677321,291782984,102350129,5000000000,18236011,189450295,109418369,200600727,218836688,109418369,-72946397,28494415]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r352,fg73r428,fg73r354,fg73r427,fg73r457,fg73r470,fg73r24,fg73r471,fg73r436],[1,13677321,11150432,102332689,102350129,5000000000,18236011,182364766,-91182358,91182358,116503898,200600727,28494415]⟩,⟨[fg73r425,fg73r351,fg73r268,fg73r21,fg73r185,fg73r352,fg73r353,fg73r428,fg73r354,fg73r427,fg73r457,fg73r472,fg73r437],[1,13677321,120571104,65860667,120571154,29403782,72946347,5000000000,18236011,109420722,-54710336,54710336,44451932]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r457,fg73r444,fg73r24,fg73r473,fg73r474,fg73r475,fg73r436],[1,13677321,34110829,102350129,5000000000,18236011,91182358,182364666,82392968,57071428,34110930,72946347,28494415]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r457,fg73r458,fg73r444,fg73r24,fg73r445,fg73r476,fg73r436],[3,41031963,685898657,307050387,15000000000,54708033,328255107,601802181,656510064,538961989,189450295,328255107,85483245]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r457,fg73r458,fg73r444,fg73r24,fg73r436,fg73r477,fg73r478],[1,13677321,102332689,102350129,5000000000,18236011,109418369,200600727,218836688,116503898,28494415,109418369,189450295]⟩,⟨[fg73r425,fg73r351,fg73r185,fg73r432,fg73r353,fg73r428,fg73r354,fg73r427,fg73r447,fg73r461,fg73r457,fg73r479,fg73r437],[1,13677321,395264187,29403883,102350129,5000000000,18236011,168228286,72963686,29403782,-84114118,84114118,73855714]⟩,⟨[fg73r425,fg73r351,fg73r352,fg73r428,fg73r354,fg73r447,fg73r456,fg73r457,fg73r444,fg73r470,fg73r24,fg73r436,fg73r480],[1,13677321,102350129,5000000000,18236011,7085930,36472873,109418369,72945196,250,109417968,28494415,18236511]⟩,⟨[fg73r425,fg73r185,fg73r53,fg73r352,fg73r353,fg73r354,fg73r355,fg73r456,fg73r460,fg73r457,fg73r434,fg73r481,fg73r482],[3,36423830,54338917,266018771,75595957,30054708033,15000000000,23564008,9887288,60804736,11000636,-13678673,-41031963]⟩,⟨[fg73r425,fg73r185,fg73r53,fg73r352,fg73r353,fg73r354,fg73r355,fg73r456,fg73r460,fg73r457,fg73r434,fg73r483,fg73r484],[3,36423830,54338917,266018771,75595957,30054708033,15000000000,23564008,9887288,60804736,11000636,-1352,13677321]⟩,⟨[fg73r425,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r355,fg73r433,fg73r456,fg73r460,fg73r457,fg73r434,fg73r485],[3,54338917,36423830,211679854,75595957,30054708033,15000000000,27353290,23564008,9887288,60804736,11000636,13678673]⟩,⟨[fg73r486,fg73r487,fg73r21,fg73r185,fg73r352,fg73r353,fg73r488,fg73r489,fg73r490,fg73r356,fg73r491,fg73r492,fg73r493],[2,27468662,1735771,43396432,766488031,599,6159548,17609312,12318497,196556677,17609312,-112765892,10047537720]⟩,⟨[fg73r486,fg73r487,fg73r21,fg73r185,fg73r352,fg73r494,fg73r354,fg73r488,fg73r490,fg73r495,fg73r492,fg73r288],[1,13734331,116755536,21697018,383244315,5023768860,196556677,11884430,104437587,599,-56382946,115888549]⟩,⟨[fg73r486,fg73r487,fg73r21,fg73r185,fg73r352,fg73r353,fg73r494,fg73r496,fg73r489,fg73r356,fg73r492,fg73r497,fg73r498],[2,27468662,867038,90934152,754603601,11885029,10035219223,12318497,23768860,208875174,-112765892,23768860,36522023]⟩,⟨[fg73r486,fg73r487,fg73r268,fg73r21,fg73r185,fg73r352,fg73r494,fg73r496,fg73r489,fg73r356,fg73r492,fg73r499,fg73r500],[2,27468662,866936,25504032,41660164,766488630,10035219223,12318497,23768860,208008238,-87261962,25505128,24636994]⟩,⟨[fg73r486,fg73r487,fg73r441,fg73r21,fg73r185,fg73r352,fg73r354,fg73r496,fg73r488,fg73r489,fg73r356,fg73r491,fg73r501],[2,27468662,1198,1735172,43396432,766488630,20070438446,10047537720,12318497,11450363,208876372,11450363,56383545]⟩,⟨[fg73r486,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r502,fg73r495,fg73r503],[6,82405986,430664978,269868238,2067688792,231777098,60211315338,30142613160,71306580,195960544,163074920,144163923]⟩,⟨[fg73r504,fg73r487,fg73r185,fg73r505,fg73r53,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r356,fg73r357],[1,33682650,62808735,7051560,11306328,226110207,26498730,10048742842,5015192552,7596276,96409151,55675542]⟩,⟨[fg73r506,fg73r487,fg73r441,fg73r505,fg73r53,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r356,fg73r357],[10,399434840,102090503,84168437,228681623,841674890,314883453,100554240010,50155188120,77594060,1124620893,641110856]⟩,⟨[fg73r507,fg73r487,fg73r185,fg73r53,fg73r352,fg73r353,fg73r508,fg73r354,fg73r496,fg73r490,fg73r356,fg73r358],[2,17636558,27381584,20995987,143041184,38028665,4360174,20028505294,9991279652,7917325,8280381,25992648]⟩,⟨[fg73r509,fg73r487,fg73r441,fg73r21,fg73r505,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r356,fg73r357],[5,270379685,96235157,174563077,117478623,223245918,147321767,50337812240,25073011850,36505925,671605762,283750454]⟩,⟨[fg73r510,fg73r487,fg73r185,fg73r352,fg73r353,fg73r354,fg73r488,fg73r489,fg73r502,fg73r356,fg73r491,fg73r492,fg73r493],[6,127032864,634762564,947853910,31672526,16564152,7554187,63716921,30208960,698782154,63716921,-413310284,30142542216]⟩]
private theorem fg73k11:WidePrice73.allOkay73 12 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r510,fg73r487,fg73r21,fg73r185,fg73r352,fg73r494,fg73r354,fg73r488,fg73r490,fg73r495,fg73r492,fg73r288],[1,21172144,137702666,89713570,163254406,5023757036,245757730,11878518,121498519,5522682,-73919874,153538929]⟩,⟨[fg73r510,fg73r487,fg73r185,fg73r353,fg73r494,fg73r354,fg73r489,fg73r502,fg73r356,fg73r492,fg73r497,fg73r498,fg73r511],[1,21172144,1060490064,163254406,5023757036,2760692,11878518,309107612,125824148,235187738,11878518,473926955,313433241]⟩,⟨[fg73r510,fg73r487,fg73r21,fg73r185,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r356,fg73r492,fg73r497,fg73r512],[1,21172144,10265537,112636154,154553806,8700600,5023757036,2760692,11878518,115558611,-73919874,11878518,5939908]⟩,⟨[fg73r510,fg73r487,fg73r53,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r502,fg73r492,fg73r500,fg73r304,fg73r512],[6,127032864,790580442,1605361469,164745409,30142542216,16564152,71271108,260719172,-147164518,35635554,355726239,468271942]⟩,⟨[fg73r510,fg73r487,fg73r185,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r502,fg73r492,fg73r500,fg73r513,fg73r514],[2,42344288,995325570,61784945,264723867,10047514072,5521384,550810664,242997038,370562622,275405332,1037904407,527053628]⟩,⟨[fg73r510,fg73r487,fg73r268,fg73r185,fg73r53,fg73r352,fg73r353,fg73r494,fg73r354,fg73r356,fg73r492,fg73r515],[1,21172144,47512774,100758934,16204147,152940825,26517728,5023757036,2760692,73985745,-26407100,11878518]⟩,⟨[fg73r510,fg73r487,fg73r441,fg73r185,fg73r432,fg73r352,fg73r353,fg73r354,fg73r496,fg73r489,fg73r356,fg73r491,fg73r501],[1,21172144,1298,108311823,7552889,160493714,2760692,10050274764,5023757036,11878518,121499817,11878518,36960586]⟩,⟨[fg73r510,fg73r487,fg73r268,fg73r185,fg73r53,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r357,fg73r503],[2,42344288,242997038,201517868,32408294,305881650,53035456,20100549528,10047514072,23757036,147971490,47578645]⟩]
private theorem fg73k12:WidePrice73.allOkay73 12 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r516,fg73r447,fg73r457,fg73r444,fg73r474,fg73r517,fg73r436,fg73r473],[4,54709284,291782631,409400516,20000000000,72944044,97261796,271494353,170205840,340411480,194521239,97261796,113977660,72946397]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r516,fg73r447,fg73r457,fg73r444,fg73r474,fg73r517,fg73r436,fg73r445],[4,54709284,291782631,409400516,20000000000,72944044,97261796,271494353,170205840,340411480,267467636,97261796,113977660,72946397]⟩,⟨[fg73r425,fg73r351,fg73r21,fg73r352,fg73r428,fg73r354,fg73r516,fg73r447,fg73r457,fg73r444,fg73r474,fg73r517,fg73r479,fg73r450],[12,164127852,1217280873,1228201548,60000000000,218832132,63830068,928460719,282662200,565323800,469586057,63830068,123093789,683865960]⟩,⟨[fg73r425,fg73r351,fg73r432,fg73r352,fg73r428,fg73r354,fg73r516,fg73r457,fg73r443,fg73r444,fg73r24,fg73r436,fg73r518,fg73r480],[7,95741247,230922652,716450903,35000000000,127652077,181322892,-181322892,189450295,395155046,584604634,199460905,181322892,300847566]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r185,fg73r352,fg73r353,fg73r520,fg73r354,fg73r496,fg73r488,fg73r521,fg73r358,fg73r35],[1,13734331,5226095,41826368,325993184,57251131,45800768,10035219223,5023768860,11884430,558776,2253873,58118717]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r521,fg73r358,fg73r24,fg73r364],[1,13734331,51026863,45800768,371793952,11450363,10035219223,5023768860,11884430,558776,48054641,141376704,33482819]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r488,fg73r521,fg73r161,fg73r429,fg73r430,fg73r101,fg73r168],[1,13734331,51026863,116756135,383244315,5023768860,11884430,558776,187178156,48054641,59505004,12318497,62626463]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r488,fg73r521,fg73r161,fg73r429,fg73r101,fg73r522,fg73r523],[1,13734331,51026863,116756135,383244315,5023768860,11884430,558776,187178156,48054641,12318497,59505004,56383545]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r432,fg73r352,fg73r353,fg73r494,fg73r488,fg73r521,fg73r89,fg73r161,fg73r101,fg73r512],[1,13734331,2972222,2253873,323739311,59505004,5023768860,11884430,558776,62626463,-53095733,12318497,48054641]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r521,fg73r138,fg73r511,fg73r524],[1,13734331,62477226,116756135,383244315,10222397379,5023768860,187178156,11884430,558776,115888549,11450363,29752502]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r53,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r521,fg73r358,fg73r511,fg73r525],[2,27468662,124954452,1735172,768223802,20444794758,10047537720,374356312,23768860,1117552,231777098,22900726,56383545]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r521,fg73r358,fg73r138,fg73r24],[1,13734331,51026863,45800768,371793952,11450363,10035219223,5023768860,11884430,558776,48054641,33482819,141376704]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r488,fg73r521,fg73r138,fg73r161,fg73r430,fg73r101,fg73r524],[2,27468662,102053726,233512270,766488630,10047537720,23768860,1117552,163074920,374356312,22900726,24636994,48054641]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r521,fg73r103,fg73r526,fg73r524],[1,13734331,62477226,116756135,383244315,10222397379,5023768860,187178156,11884430,558776,115888549,11450363,29752502]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r53,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r521,fg73r358,fg73r526,fg73r525],[2,27468662,124954452,1735172,768223802,20444794758,10047537720,374356312,23768860,1117552,231777098,22900726,56383545]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r521,fg73r358,fg73r103,fg73r24],[1,13734331,51026863,45800768,371793952,11450363,10035219223,5023768860,11884430,558776,48054641,33482819,141376704]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r488,fg73r521,fg73r527,fg73r347,fg73r161,fg73r430,fg73r101],[1,13734331,2972222,116756135,383244315,5023768860,11884430,558776,48054641,62626463,187178156,59505004,12318497]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r521,fg73r358,fg73r200,fg73r528],[1,13734331,62477226,57251131,383244315,10222397379,5023768860,187178156,11884430,558776,59505004,56383545,11450363]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r431,fg73r488,fg73r521,fg73r358,fg73r529],[2,27468662,68570907,58118717,710105085,56383545,20219260578,10047537720,148822132,23768860,1117552,62626463,33482819]⟩,⟨[fg73r519,fg73r268,fg73r185,fg73r351,fg73r352,fg73r354,fg73r496,fg73r488,fg73r530,fg73r521,fg73r531,fg73r434,fg73r435,fg73r436],[6,1078870510,1658256240,5205516,2299465890,60211315338,30142613160,71306580,82405986,92699330,1735172,695331294,774444504,169150635]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r521,fg73r532,fg73r533,fg73r24,fg73r437],[2,27468662,69438742,57250882,645742952,55515710,20070438446,10047537720,23768860,66347520,32614984,-32614984,21833536,31747149]⟩,⟨[fg73r519,fg73r487,fg73r21,fg73r352,fg73r354,fg73r496,fg73r489,fg73r531,fg73r533,fg73r534,fg73r24,fg73r458,fg73r535,fg73r436],[4,54937324,51008064,1532977260,40140876892,20095075440,47537720,118470527,402949301,12120979,748712624,61394967,378265306,112767090]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r531,fg73r532,fg73r533,fg73r24,fg73r536,fg73r537],[4,117712718,82754615,1386727351,79284271,40140876892,20095075440,47537720,52911915,33482819,125252926,297644264,-18314236,-54937324]⟩,⟨[fg73r519,fg73r185,fg73r352,fg73r494,fg73r538,fg73r488,fg73r447,fg73r531,fg73r532,fg73r434,fg73r539,fg73r540,fg73r541,fg73r542],[18,1047358896,5883493860,90427839480,73910982,213919740,58294434,193787629,507451905,563638167,-950020456,82405986,1700557004,275538434]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r538,fg73r489,fg73r531,fg73r533,fg73r24,fg73r539,fg73r540,fg73r543,fg73r493],[18,777273731,663077211,6390945765,507451905,73910982,213919740,141209803,563638167,1265488206,387567182,82405986,581362887,90427839480]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r532,fg73r533,fg73r24,fg73r539,fg73r540,fg73r544],[6,208316226,171752646,1937228856,166547130,60211315338,30142613160,71306580,97844952,-97844952,65500608,-253979884,27468662,95241447]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r488,fg73r533,fg73r24,fg73r539,fg73r540,fg73r543,fg73r545,fg73r546],[6,306161178,700536810,2299465890,60211315338,30142613160,71306580,695331294,1123068936,1332372608,27468662,1321960410,695331294,169150635]⟩,⟨[fg73r519,fg73r441,fg73r21,fg73r352,fg73r353,fg73r494,fg73r496,fg73r489,fg73r533,fg73r24,fg73r539,fg73r540,fg73r547,fg73r548],[6,11310312,44764050,2130315255,169150635,30105657669,36955491,71306580,29143644,287730651,-2692,27468662,200898681,158735745]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r496,fg73r531,fg73r533,fg73r24,fg73r539,fg73r540,fg73r547,fg73r549],[12,453586611,248263845,4260630510,338301270,60211315338,73910982,158735745,375758778,892932792,-5384,54937324,100448457,142613160]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r530,fg73r531,fg73r532,fg73r533,fg73r24,fg73r550],[4,117712718,82754615,1386727351,79284271,40140876892,20095075440,47537720,36623088,52911915,33482819,125252926,297644264,18314236]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r488,fg73r530,fg73r521,fg73r533,fg73r161,fg73r551,fg73r101,fg73r437],[2,102053726,57250882,678357936,88130694,10047537720,23768860,27468662,93816182,-32614984,21833536,-32614984,24636994,31747149]⟩,⟨[fg73r519,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r101,fg73r436,fg73r535],[2,27468662,102053726,86627780,766488630,10047537720,23768860,84892608,146884490,-213181648,84892608,24636994,56383545,168667664]⟩]
private theorem fg73k13:WidePrice73.allOkay73 13 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r101,fg73r536,fg73r537],[2,102053726,67833265,710105085,56383545,10047537720,23768860,9714548,52911915,-62825528,9714548,24636994,-9157118,-27468662]⟩,⟨[fg73r519,fg73r21,fg73r352,fg73r353,fg73r494,fg73r488,fg73r447,fg73r533,fg73r161,fg73r551,fg73r101,fg73r539,fg73r540,fg73r552],[6,532281597,2130315255,169150635,30142613160,71306580,170046057,187879389,276420339,187879389,73910982,317468798,27468662,476207235]⟩,⟨[fg73r519,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r488,fg73r530,fg73r533,fg73r434,fg73r161,fg73r551,fg73r101,fg73r550],[2,102053726,67833265,710105085,56383545,10047537720,23768860,18311544,9714548,52911915,-62825528,9714548,24636994,9157118]⟩,⟨[fg73r553,fg73r487,fg73r21,fg73r185,fg73r353,fg73r354,fg73r496,fg73r426,fg73r488,fg73r554,fg73r358,fg73r35,fg73r22],[1,33682650,6661566,172481993,129959391,10145151943,5015192552,96409101,7596276,50,7051610,123039540,111343218]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r185,fg73r352,fg73r353,fg73r520,fg73r354,fg73r496,fg73r488,fg73r554,fg73r555,fg73r37],[3,101047950,115987930,53494259,678330621,273890243,173239373,30146228526,15045577656,22788828,150,68571380,228313037]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r488,fg73r554,fg73r358,fg73r24,fg73r364,fg73r511],[1,33682650,129959391,121686840,241302609,10048742842,5015192552,7596276,50,137011001,347355571,136879242,33550290]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r554,fg73r358,fg73r24,fg73r512],[1,33682650,61519770,53247219,172862988,68439621,10048742842,5015192552,7596276,50,68571380,73597087,34889331]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r554,fg73r161,fg73r429,fg73r522],[1,33682650,96409101,121818599,172862988,68439621,5015192552,18357738,7596276,50,73597087,103460711,68571380]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r554,fg73r161,fg73r555,fg73r556],[2,67365300,192818202,36715776,242265265,240339953,10030385104,36715476,15192552,100,-266648670,103460711,173239373]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r554,fg73r138,fg73r511,fg73r555],[2,67365300,259918782,517395682,482605218,20792196826,10030385104,694711142,15192552,100,547780486,67100580,137011001]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r432,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r554,fg73r358,fg73r511,fg73r557],[1,33682650,129959391,15192402,241302609,10380906011,5015192552,332163169,7596276,50,273890243,33550290,68439621]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r554,fg73r358,fg73r138,fg73r24],[1,33682650,96409101,88136550,207752319,33550290,10048742842,5015192552,7596276,50,103460711,69778662,213154411]⟩,⟨[fg73r553,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r554,fg73r447,fg73r512,fg73r558,fg73r161,fg73r430],[1,33682650,265749451,241302609,5015192552,18357738,7596276,50,7051610,103460711,137142760,340303961,137011001]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r554,fg73r358,fg73r103,fg73r526],[1,33682650,129959391,121686840,241302609,10396098413,5015192552,347355571,7596276,50,137011001,136879242,33550290]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r431,fg73r488,fg73r554,fg73r358,fg73r527],[1,33682650,61519770,53247219,172862988,68439621,10122339929,5015192552,73597087,7596276,50,68571380,34889331]⟩,⟨[fg73r553,fg73r268,fg73r185,fg73r432,fg73r352,fg73r354,fg73r496,fg73r488,fg73r559,fg73r554,fg73r434,fg73r560,fg73r561],[1,403849634,763397803,15192402,241302609,10048742842,5015192552,7596276,33682650,33682700,273890243,307440533,68439621]⟩,⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r554,fg73r532,fg73r533,fg73r562],[5,168413250,308806132,265028813,320142929,519043476,340990823,50243714210,25075962760,37981380,346478996,173239373,-173239373,172032091]⟩,⟨[fg73r553,fg73r487,fg73r352,fg73r354,fg73r489,fg73r447,fg73r531,fg73r533,fg73r534,fg73r24,fg73r164,fg73r563,fg73r561,fg73r493],[1,33682650,241302609,18357738,7596276,7596126,46766769,147896583,25198732,339759445,6840994,209520968,68439621,5015192552]⟩,⟨[fg73r553,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r164,fg73r563,fg73r561,fg73r564,fg73r548],[2,67365300,364373230,482605218,10030385104,36715476,15192552,281486519,618199916,229578491,562972938,136879242,189782741,76511226]⟩,⟨[fg73r553,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r563,fg73r561,fg73r445,fg73r547,fg73r548],[9,303143850,721365571,2171723481,45136732968,165219642,68366484,922321599,2322742640,1844642748,615956589,739233089,688735473,1542690588]⟩,⟨[fg73r553,fg73r487,fg73r21,fg73r494,fg73r354,fg73r489,fg73r531,fg73r533,fg73r534,fg73r24,fg73r164,fg73r563,fg73r561,fg73r22],[2,67365300,467412966,10030385104,36715476,15192552,112523853,352764111,39003275,694711142,2287799,411445810,136879242,482605218]⟩,⟨[fg73r553,fg73r487,fg73r352,fg73r494,fg73r354,fg73r489,fg73r531,fg73r533,fg73r24,fg73r164,fg73r563,fg73r561,fg73r449,fg73r514],[19,639970350,4584749571,95288658488,348797022,368707478,1611735713,5203914617,6559729929,99959446,3960885432,1300352799,40025920,224378234]⟩,⟨[fg73r553,fg73r487,fg73r432,fg73r352,fg73r494,fg73r354,fg73r565,fg73r447,fg73r531,fg73r534,fg73r24,fg73r563,fg73r561,fg73r515],[30,1010479500,273639760,7239078270,150455776560,550732140,318416379,500548679,106138793,1643341458,9646478691,6148809160,2053188630,546304659]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r531,fg73r532,fg73r533,fg73r24,fg73r566,fg73r537],[6,301754522,214815321,932509935,305969733,60292457052,30091155312,45577656,172032091,104667993,411428280,441582522,-67368004,-202095900]⟩,⟨[fg73r553,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r447,fg73r531,fg73r532,fg73r533,fg73r24,fg73r567,fg73r540,fg73r568],[1,111948722,7525355,10048742842,5015192552,7596276,7667047,43161882,60914266,68571380,65930040,-57959918,11227550,86939201]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r489,fg73r531,fg73r533,fg73r24,fg73r567,fg73r540,fg73r569,fg73r493],[3,228252199,182530485,518588964,205318863,55073214,22788828,60975104,205714140,220791261,100162414,33682650,150245649,15045577656]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r533,fg73r24,fg73r567,fg73r540,fg73r569,fg73r545],[1,96409101,121818599,172862988,68439621,10048742842,5015192552,7596276,68571380,73597087,114687610,11227550,172032091,68571380]⟩,⟨[fg73r553,fg73r441,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r567,fg73r540,fg73r547,fg73r548],[3,54836879,21391615,518588964,205318863,15045577656,55073214,22788828,33682049,48759170,-1352,33682650,161138870,172032091]⟩,⟨[fg73r553,fg73r268,fg73r185,fg73r352,fg73r353,fg73r494,fg73r354,fg73r531,fg73r533,fg73r567,fg73r540,fg73r569,fg73r549,fg73r570],[3,273903142,418175367,358847307,365060520,15045577656,55073214,15324161,45972483,-36717128,33682650,264409650,22788828,319483314]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r534,fg73r24,fg73r567,fg73r540,fg73r549,fg73r571],[9,386738485,1125922009,2171723481,45136732968,165219642,30740449,30740449,240471712,3126200139,821271396,101047950,37626035,1231913178]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r559,fg73r531,fg73r532,fg73r533,fg73r24,fg73r572],[6,301754522,214815321,932509935,305969733,60292457052,30091155312,45577656,134727896,172032091,104667993,411428280,441582522,67368004]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r559,fg73r554,fg73r533,fg73r161,fg73r551,fg73r562],[5,482045505,265028813,692282849,514230196,25075962760,91788690,37981380,168413250,514892246,-173239373,-320142929,-173239373,172032091]⟩]
private theorem fg73k14:WidePrice73.allOkay73 13 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r553,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r561,fg73r563],[3,101047950,289227303,261863327,723907827,15045577656,55073214,22788828,307440533,514230196,-1014854071,307440533,205318863,614880916]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r566,fg73r537],[3,289227303,193423706,518588964,205318863,15045577656,55073214,22788828,33682049,172032091,-467337103,33682049,-33684002,-101047950]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r567,fg73r540],[3,289227303,193423706,518588964,205318863,15045577656,55073214,22788828,33682049,172032091,-467337103,33682049,-1352,33682650]⟩,⟨[fg73r553,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r559,fg73r533,fg73r434,fg73r161,fg73r551,fg73r572],[3,289227303,193423706,518588964,205318863,15045577656,55073214,22788828,67363948,33682049,172032091,-467337103,33682049,33684002]⟩,⟨[fg73r573,fg73r351,fg73r441,fg73r432,fg73r296,fg73r352,fg73r353,fg73r494,fg73r354,fg73r490,fg73r492,fg73r487,fg73r574,fg73r459],[3,14322618,2847801,10981547,5492575,88458371,9440665,6874845,25525203,21577113,-4732162,1000929,1145799,15000000000]⟩,⟨[fg73r573,fg73r351,fg73r441,fg73r185,fg73r432,fg73r353,fg73r494,fg73r428,fg73r354,fg73r490,fg73r492,fg73r487,fg73r574,fg73r575],[1,4774206,32266249,239550706,62632763,32633012,2291615,5000000000,71142365,38509353,-31063511,333643,381933,88458371]⟩,⟨[fg73r573,fg73r351,fg73r21,fg73r296,fg73r352,fg73r494,fg73r428,fg73r520,fg73r355,fg73r356,fg73r487,fg73r574,fg73r576,fg73r24],[2,9548412,2127520,2405476,65266024,4583230,9994123659,9347206,5876341,3139002,667286,763866,15742328,54987618]⟩,⟨[fg73r573,fg73r351,fg73r441,fg73r432,fg73r296,fg73r352,fg73r353,fg73r354,fg73r490,fg73r492,fg73r487,fg73r577,fg73r578,fg73r459],[3,14322618,2847801,10981547,5492575,88458371,9440665,25525203,21577113,-4732162,1000929,6874845,1145799,15000000000]⟩,⟨[fg73r573,fg73r351,fg73r441,fg73r185,fg73r432,fg73r353,fg73r428,fg73r354,fg73r490,fg73r492,fg73r487,fg73r577,fg73r578,fg73r575],[1,4774206,32266249,239550706,62632763,32633012,5000000000,71142365,38509353,-31063511,333643,2291615,381933,88458371]⟩,⟨[fg73r573,fg73r351,fg73r21,fg73r296,fg73r352,fg73r428,fg73r520,fg73r355,fg73r356,fg73r487,fg73r577,fg73r578,fg73r576,fg73r24],[2,9548412,2127520,2405476,65266024,9994123659,9347206,5876341,3139002,667286,4583230,763866,15742328,54987618]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r441,fg73r432,fg73r296,fg73r352,fg73r494,fg73r354,fg73r355,fg73r490,fg73r356,fg73r580,fg73r581],[2,9548412,667286,11339199,13614808,6808605,65266024,4583230,19998135472,10000000000,4944077,18881330,-3935582,763866]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r441,fg73r432,fg73r296,fg73r352,fg73r354,fg73r355,fg73r490,fg73r356,fg73r580,fg73r577,fg73r578],[2,9548412,667286,11339199,13614808,6808605,65266024,19998135472,10000000000,4944077,18881330,-3935582,4583230,763866]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r441,fg73r432,fg73r296,fg73r352,fg73r494,fg73r354,fg73r355,fg73r490,fg73r356,fg73r582,fg73r578],[2,9548412,667286,11339199,13614808,6808605,65266024,4583230,19998135472,10000000000,4944077,18881330,3935582,763866]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r441,fg73r432,fg73r352,fg73r353,fg73r494,fg73r583,fg73r584,fg73r581,fg73r585,fg73r24,fg73r459],[4,19096824,1334572,3285380,22477184,125779616,4752432,9166460,23505364,381393,1527732,28257796,81044332,20000000000]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r441,fg73r185,fg73r432,fg73r353,fg73r494,fg73r428,fg73r355,fg73r584,fg73r581,fg73r585,fg73r575],[4,19096824,1334572,129064996,650128000,250531052,130532048,9166460,19988247318,11752682,-31063511,1527732,154037412,353833484]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r21,fg73r352,fg73r353,fg73r494,fg73r428,fg73r355,fg73r584,fg73r581,fg73r585,fg73r24,fg73r576],[2,9548412,667286,3799470,64532498,733526,4583230,9994123659,5876341,601369,763866,12486208,58331518,16680752]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r21,fg73r352,fg73r494,fg73r428,fg73r584,fg73r581,fg73r586,fg73r161,fg73r430,fg73r101,fg73r587],[2,9548412,667286,5266522,65266024,4583230,10000000000,3722921,763866,27069688,61265622,15317006,11752682,12486208]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r584,fg73r581,fg73r585,fg73r522,fg73r588,fg73r24],[2,9548412,667286,5266522,65266024,4583230,19988247318,10000000000,601369,763866,12486208,18881330,18147804,43117818]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r431,fg73r584,fg73r581,fg73r522,fg73r589],[1,4774206,333643,9073902,2633261,32633012,2291615,10024756470,5000000000,30632811,-1967791,381933,9440665,15317006]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r432,fg73r352,fg73r353,fg73r354,fg73r355,fg73r502,fg73r357,fg73r495,fg73r584,fg73r577,fg73r578],[2,9548412,667286,12881282,64333760,932264,19988247318,10000000000,12486208,16084538,12684946,3722921,4583230,763866]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r432,fg73r352,fg73r353,fg73r494,fg73r354,fg73r355,fg73r502,fg73r357,fg73r495,fg73r590,fg73r591],[2,9548412,667286,12881282,64333760,932264,4583230,19988247318,10000000000,12486208,16084538,12684946,3722921,763866]⟩,⟨[fg73r592,fg73r487,fg73r185,fg73r296,fg73r352,fg73r353,fg73r508,fg73r520,fg73r354,fg73r496,fg73r593,fg73r358,fg73r35],[1,8818279,39485060,6357853,50524605,29512326,2180087,8098803,10006335322,4995639826,50,6638521,20995987]⟩,⟨[fg73r592,fg73r487,fg73r268,fg73r21,fg73r352,fg73r508,fg73r354,fg73r496,fg73r593,fg73r358,fg73r24,fg73r364,fg73r511],[1,8818279,23154473,29512326,80036931,2180087,10006335322,4995639826,50,36150847,78564244,38028665,15055670]⟩,⟨[fg73r592,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r508,fg73r354,fg73r496,fg73r593,fg73r358,fg73r24,fg73r512],[2,17636558,8280281,20995987,122045197,38028665,4360174,20012670644,9991279652,100,34273029,5013828,7917325]⟩,⟨[fg73r592,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r593,fg73r161,fg73r429,fg73r430,fg73r594,fg73r89],[1,8818279,8098803,70023347,80036931,4995639826,15055670,50,78564244,25455351,36150847,2180087,34273029]⟩,⟨[fg73r592,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r593,fg73r358,fg73r161,fg73r594,fg73r138],[1,8818279,8098803,23177004,69341435,10695496,4995639826,15055670,50,25455351,35782260,2180087,16637673]⟩,⟨[fg73r592,fg73r268,fg73r185,fg73r432,fg73r352,fg73r354,fg73r496,fg73r595,fg73r593,fg73r532,fg73r533,fg73r596,fg73r594,fg73r597],[2,37588598,147901890,8312330,11714838,20012670644,9991279652,17636558,165995682,74179512,-74179512,36150847,4360174,95570504]⟩,⟨[fg73r592,fg73r487,fg73r441,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r489,fg73r447,fg73r533,fg73r594,fg73r598,fg73r599],[2,17636558,63972297,69003192,122045197,38028665,20012670644,9991279652,34273029,5013828,34273029,38633203,85183731,68545958]⟩,⟨[fg73r592,fg73r185,fg73r432,fg73r353,fg73r354,fg73r496,fg73r447,fg73r532,fg73r461,fg73r533,fg73r596,fg73r594,fg73r600,fg73r537],[6,1157706750,172847298,202855846,60038011932,29973838956,90090052,138682870,440856206,-138682870,227452721,13080522,-330275714,-52909674]⟩,⟨[fg73r592,fg73r268,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r565,fg73r595,fg73r593,fg73r533,fg73r596,fg73r549,fg73r601],[2,16197606,122964900,90050515,70023347,20012670644,9991279652,61711017,17636558,141058692,-61711017,31994682,57350843,74789679]⟩,⟨[fg73r592,fg73r268,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r595,fg73r593,fg73r596,fg73r602,fg73r514],[2,16197606,41140678,40683544,110620854,49453008,20012670644,9991279652,17636558,17636658,11424343,28062016,4360174]⟩,⟨[fg73r592,fg73r268,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r565,fg73r595,fg73r593,fg73r533,fg73r596,fg73r515],[10,80988030,149579358,315665784,525042254,275327056,100063353220,49956398260,84186048,88182790,256555386,-84186048,85183731,62385178]⟩]
private theorem fg73k15:WidePrice73.allOkay73 13 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r592,fg73r487,fg73r441,fg73r352,fg73r354,fg73r565,fg73r447,fg73r531,fg73r533,fg73r534,fg73r603,fg73r599,fg73r24,fg73r493],[6,52909674,96220208,480221586,90334020,13080522,38017512,2162498,-6593028,90334020,114085995,339499732,433367952,29973838956]⟩,⟨[fg73r592,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r565,fg73r531,fg73r533,fg73r603,fg73r599,fg73r24,fg73r564,fg73r548],[18,158729022,335090944,1440664758,89921516868,271002060,39241566,277489554,1064229156,342257985,1018499196,1367726072,224571740,46430320]⟩,⟨[fg73r592,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r565,fg73r531,fg73r533,fg73r534,fg73r603,fg73r599,fg73r24,fg73r445],[18,158729022,154422904,1440664758,89921516868,271002060,39241566,6487494,-19779084,271002060,342257985,1018499196,1548394112,134237720]⟩,⟨[fg73r592,fg73r487,fg73r352,fg73r494,fg73r354,fg73r565,fg73r447,fg73r531,fg73r533,fg73r534,fg73r603,fg73r599,fg73r24,fg73r604],[2,17636558,160073862,9991279652,30111340,4360174,12672504,40812586,118077584,6056288,38028665,97129876,144455984,24055052]⟩,⟨[fg73r592,fg73r487,fg73r441,fg73r352,fg73r494,fg73r354,fg73r565,fg73r447,fg73r533,fg73r534,fg73r603,fg73r599,fg73r24,fg73r605],[1,8818279,16757534,80036931,4995639826,15055670,2180087,5255003,-2180087,15055670,18473708,55862456,73309241,1081249]⟩,⟨[fg73r592,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r565,fg73r533,fg73r434,fg73r603,fg73r599,fg73r161,fg73r551],[6,52909674,48592818,144813026,480221586,29973838956,90334020,13080522,169750016,275327056,114085995,339499732,-629922760,182830538]⟩,⟨[fg73r592,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r565,fg73r531,fg73r532,fg73r533,fg73r434,fg73r600,fg73r537],[2,22376671,2819552,119065707,35049175,20012670644,9991279652,4360174,13218116,2979490,32314684,1958345,-5879754,-17636558]⟩,⟨[fg73r592,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r565,fg73r531,fg73r532,fg73r533,fg73r434,fg73r606,fg73r540],[6,67130013,8458656,357197121,105147525,60038011932,29973838956,13080522,39654348,8938470,96944052,5875035,-2704,17636558]⟩,⟨[fg73r592,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r565,fg73r595,fg73r531,fg73r532,fg73r533,fg73r434,fg73r607],[2,22376671,2819552,119065707,35049175,20012670644,9991279652,4360174,11756804,13218116,2979490,32314684,1958345,5879754]⟩,⟨[fg73r608,fg73r487,fg73r185,fg73r296,fg73r53,fg73r353,fg73r520,fg73r354,fg73r496,fg73r488,fg73r593,fg73r35,fg73r2],[1,54075937,343107920,42742806,136663418,210776955,115074071,10067562448,5014602370,7301185,50,211892214,132330415]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r53,fg73r353,fg73r520,fg73r354,fg73r496,fg73r488,fg73r593,fg73r358,fg73r24,fg73r609],[1,54075937,63203301,30717311,104830848,51870770,10067562448,5014602370,7301185,50,105946107,80676508,79561799]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r488,fg73r593,fg73r358,fg73r24,fg73r364,fg73r511],[1,54075937,168034149,215109958,74113537,10067562448,5014602370,7301185,50,210776955,499999900,209661696,52960078]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r593,fg73r358,fg73r24,fg73r512],[1,54075937,63203301,79561799,30717311,104830848,10067562448,5014602370,7301185,50,105946107,80676508,51870770]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r488,fg73r593,fg73r161,fg73r429,fg73r610],[1,54075937,115074071,79561799,66032680,140146217,5014602370,38357708,7301185,50,-60584968,87186139,35315369]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r593,fg73r138,fg73r511,fg73r610],[2,108151874,336068298,851773826,148227074,21135124696,10029204740,999999800,14602370,100,840877302,105920156,210776955]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r488,fg73r593,fg73r358,fg73r511,fg73r611],[1,54075937,168034149,5448262,74113537,10567562348,5014602370,499999900,7301185,50,420438651,52960078,104830848]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r593,fg73r358,fg73r138,fg73r24],[1,54075937,115074071,162149880,21153459,52960078,10067562448,5014602370,7301185,50,157816877,103741540,288159588]⟩,⟨[fg73r608,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r593,fg73r447,fg73r512,fg73r558,fg73r161,fg73r430],[1,54075937,468629719,74113537,5014602370,38357708,7301185,50,42742806,157816877,211892214,457257094,210776955]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r431,fg73r488,fg73r593,fg73r358,fg73r103],[1,54075937,115074071,162149880,21153459,52960078,10355722036,5014602370,288159588,7301185,50,157816877,103741540]⟩,⟨[fg73r608,fg73r268,fg73r351,fg73r352,fg73r354,fg73r496,fg73r488,fg73r595,fg73r593,fg73r533,fg73r24,fg73r612,fg73r609,fg73r613],[1,115074071,367478573,74113537,10067562448,5014602370,7301185,54075937,789033133,-367478573,499999900,787917224,425886913,104830848]⟩,⟨[fg73r608,fg73r441,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r595,fg73r593,fg73r24,fg73r612,fg73r598],[1,42742806,185507906,30717311,104830848,10067562448,5014602370,7301185,54075937,54075987,80676508,105946107,157816877]⟩,⟨[fg73r608,fg73r268,fg73r185,fg73r432,fg73r53,fg73r353,fg73r354,fg73r489,fg73r595,fg73r593,fg73r533,fg73r596,fg73r614,fg73r493],[1,115074071,311728803,62169187,113276342,187389879,38357708,7301185,54075937,39473617,7301185,82559031,149032171,5014602370]⟩,⟨[fg73r608,fg73r268,fg73r185,fg73r351,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r532,fg73r533,fg73r596,fg73r600,fg73r537],[5,439119777,651669396,125307839,553600117,651666646,50337812240,25073011850,36505925,136250578,-261558417,263762984,-793496769,-270379685]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r185,fg73r53,fg73r353,fg73r494,fg73r354,fg73r489,fg73r595,fg73r593,fg73r533,fg73r596,fg73r598],[3,47157871,260588952,152550164,190796855,413137466,15043807110,115073124,21903555,162227811,118420851,21903555,98644922,298064342]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r185,fg73r53,fg73r353,fg73r494,fg73r354,fg73r489,fg73r595,fg73r593,fg73r533,fg73r596,fg73r615],[1,711202755,86862984,547623958,262308513,336422050,5014602370,38357708,7301185,54075937,635602301,-290763157,231591202,298064342]⟩,⟨[fg73r608,fg73r487,fg73r441,fg73r21,fg73r352,fg73r354,fg73r489,fg73r531,fg73r533,fg73r534,fg73r24,fg73r603,fg73r599,fg73r493],[3,162227811,106272961,38248341,222340611,115073124,21903555,221348926,685950333,115073124,1499999700,314492544,946797308,15043807110]⟩,⟨[fg73r608,fg73r487,fg73r352,fg73r494,fg73r354,fg73r488,fg73r533,fg73r24,fg73r603,fg73r599,fg73r564,fg73r548,fg73r616,fg73r617],[8,432607496,592908296,40116818960,306861664,58409480,740162163,2296451548,838646784,1480323926,919799393,1703547652,1566703343,1883184882]⟩,⟨[fg73r608,fg73r487,fg73r351,fg73r352,fg73r494,fg73r354,fg73r488,fg73r593,fg73r531,fg73r533,fg73r24,fg73r548,fg73r616,fg73r605],[7,378531559,1505769706,518794759,35102216590,268503956,51108295,111483980,81152609,106563403,2131124018,1368875282,2013384676,1467631872]⟩,⟨[fg73r608,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r603,fg73r599,fg73r564,fg73r548,fg73r618],[3,162227811,970797181,222340611,15043807110,115073124,21903555,641609754,1346567921,314492544,1283219358,466274420,153431779,504633075]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r599,fg73r605,fg73r214],[1,54075937,44815086,215109958,74113537,5014602370,38357708,7301185,70258985,210776955,499999900,140517920,209661696,52960078]⟩,⟨[fg73r608,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r603,fg73r599,fg73r445,fg73r547,fg73r548],[9,486683433,1566703343,667021833,45131421330,345219372,65710665,1420196187,3366859663,943477632,2840391924,1230612235,1009266150,2363751672]⟩,⟨[fg73r608,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r603,fg73r599,fg73r445,fg73r619,fg73r620],[1,54075937,874449015,74113537,5014602370,38357708,7301185,420438651,724280951,104830848,840877252,224281051,787917224,413137466]⟩]
private theorem fg73k16:WidePrice73.allOkay73 13 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r608,fg73r487,fg73r352,fg73r494,fg73r354,fg73r565,fg73r533,fg73r534,fg73r24,fg73r603,fg73r599,fg73r605,fg73r621,fg73r478],[20,1081518740,1482270740,100292047400,767154160,322173046,-322173046,1703547652,9999998000,1990013057,6169843516,213207806,468196746,1105613884]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r603,fg73r599,fg73r344,fg73r514],[1,54075937,115074071,425886913,74113537,5014602370,38357708,420438651,420438651,499999900,104830848,840877252,787917224,413137466]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r593,fg73r24,fg73r344,fg73r515,fg73r605,fg73r622],[1,54075937,115074071,425886913,74113537,5014602370,38357708,50,499999900,157816877,7301185,209661696,210776955]⟩,⟨[fg73r608,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r603,fg73r599,fg73r478,fg73r619,fg73r623],[1,54075937,425886913,74113537,5014602370,38357708,420438651,420438651,499999900,104830848,840877252,672843153,787917224,413137466]⟩,⟨[fg73r608,fg73r487,fg73r352,fg73r494,fg73r354,fg73r565,fg73r533,fg73r534,fg73r24,fg73r603,fg73r599,fg73r478,fg73r605,fg73r621],[20,1081518740,1482270740,100292047400,767154160,322173046,-322173046,1703547652,9999998000,1990013057,6169843516,1105613884,213207806,468196746]⟩,⟨[fg73r608,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r531,fg73r533,fg73r24,fg73r599,fg73r514,fg73r605,fg73r191],[3,162227811,724769991,222340611,15043807110,115073124,79440117,184296916,632330865,1499999700,527473916,57536562,628985088,160925297]⟩,⟨[fg73r608,fg73r487,fg73r352,fg73r494,fg73r354,fg73r489,fg73r531,fg73r533,fg73r24,fg73r599,fg73r449,fg73r514,fg73r605,fg73r478],[6,324455622,444681222,30087614220,230146248,158880234,368593832,1264661730,2275229409,1054947832,724769991,115073124,1257970176,1852459379]⟩,⟨[fg73r608,fg73r487,fg73r352,fg73r494,fg73r354,fg73r593,fg73r24,fg73r603,fg73r449,fg73r515,fg73r604,fg73r344,fg73r624],[2,108151874,148227074,10029204740,76715416,100,574112887,209661696,425886913,14602370,1047512597,1782469743,840877302]⟩,⟨[fg73r608,fg73r487,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r599,fg73r619,fg73r605,fg73r624],[1,54075937,50043991,425886913,74113537,5014602370,38357708,7301185,7301185,499999900,14602320,165118062,209661696,203475770]⟩,⟨[fg73r608,fg73r487,fg73r352,fg73r494,fg73r354,fg73r565,fg73r533,fg73r534,fg73r24,fg73r599,fg73r449,fg73r605,fg73r621,fg73r625],[29,1568202173,2149292573,145423468730,1112373532,2810969610,-2810969610,1784700261,12786387514,1516860374,1713609586,6080189184,3022703975,5373081221]⟩,⟨[fg73r608,fg73r487,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r24,fg73r603,fg73r599,fg73r626,fg73r627],[1,54075937,672843153,425886913,74113537,5014602370,38357708,420438651,420438651,499999900,104830848,840877252,787917224,413137466]⟩,⟨[fg73r608,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r565,fg73r533,fg73r534,fg73r24,fg73r603,fg73r599,fg73r605,fg73r628],[8,432607496,1105613884,592908296,40116818960,306861664,18307830,-18307830,460296284,3999999200,298478975,1804569076,1080335618,76717310]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r531,fg73r532,fg73r533,fg73r24,fg73r600,fg73r537],[3,135534566,83073087,169958088,236686389,30202687344,15043807110,21903555,131881492,77806155,317838321,242029524,-54077287,-162227811]⟩,⟨[fg73r608,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r531,fg73r532,fg73r533,fg73r24,fg73r606,fg73r540,fg73r629],[3,83073087,373259937,33384540,30202687344,15043807110,21903555,64114209,281108004,-88765377,242029524,-542139614,54075937,406603698]⟩,⟨[fg73r608,fg73r268,fg73r53,fg73r353,fg73r354,fg73r496,fg73r489,fg73r531,fg73r533,fg73r24,fg73r606,fg73r540,fg73r630,fg73r631],[3,180104151,112541777,334882388,30202687344,15043807110,21903555,165118062,517257741,160470148,265891210,54075937,219809264,40779688]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r352,fg73r354,fg73r496,fg73r489,fg73r531,fg73r533,fg73r534,fg73r24,fg73r606,fg73r540,fg73r632],[3,103388735,667233429,222340611,30202687344,15043807110,21903555,11687230,56965245,115073124,1499999700,419322042,54075937,628985088]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r595,fg73r531,fg73r532,fg73r533,fg73r24,fg73r607],[3,135534566,83073087,169958088,236686389,30202687344,15043807110,21903555,108150524,131881492,77806155,317838321,242029524,54077287]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r488,fg73r595,fg73r593,fg73r533,fg73r161,fg73r551,fg73r596],[5,575370355,136250578,417349539,787917224,25073011850,191788540,36505925,270379685,793496769,-261558417,-651669396,-261558417,263762984]⟩,⟨[fg73r608,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r603,fg73r599],[3,162227811,345222213,489743515,222340611,15043807110,115073124,21903555,473398729,787917224,-1651669196,473398729,314492544,946797308]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r600,fg73r537],[3,345222213,292760734,92151933,314492544,15043807110,115073124,21903555,54075337,263762984,-813022412,54075337,-54077287,-162227811]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r488,fg73r533,fg73r434,fg73r161,fg73r551,fg73r606,fg73r540],[3,345222213,292760734,92151933,314492544,15043807110,115073124,21903555,54075337,263762984,-813022412,54075337,-1350,54075937]⟩,⟨[fg73r608,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r488,fg73r595,fg73r533,fg73r434,fg73r161,fg73r551,fg73r607],[3,345222213,292760734,92151933,314492544,15043807110,115073124,21903555,108150524,54075337,263762984,-813022412,54075337,54077287]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r296,fg73r505,fg73r53,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r521,fg73r358],[2,42344288,32084762,25006689,1400411,56014572,305881650,76641734,20100549528,10047514072,23757036,100,68750190]⟩,⟨[fg73r633,fg73r268,fg73r185,fg73r353,fg73r354,fg73r496,fg73r488,fg73r530,fg73r521,fg73r447,fg73r532,fg73r461,fg73r533,fg73r463],[3,91513215,1228632792,216289862,30150824292,15071271108,35635554,63516432,336989938,276377036,136736678,461726155,-136736678,233862706]⟩,⟨[fg73r633,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r538,fg73r488,fg73r530,fg73r521,fg73r447,fg73r533,fg73r467,fg73r465],[1,149047843,158144463,5109943,10400678709,5023757036,116801315,11878518,21172144,254774824,16042381,-116801315,255010415,34611335]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r489,fg73r533,fg73r437,fg73r634,fg73r535,fg73r493],[2,42344288,32084762,8651258,249031940,187609093,138899719,5521384,23757036,23757036,59457163,133378335,47513972,10047514072]⟩,⟨[fg73r633,fg73r487,fg73r268,fg73r185,fg73r432,fg73r351,fg73r354,fg73r496,fg73r488,fg73r521,fg73r532,fg73r533,fg73r437,fg73r451],[1,21172144,29906301,193254402,20029058,9715477,10050274764,5023757036,11878518,182685410,81627203,-91342680,41905925,127575885]⟩,⟨[fg73r633,fg73r487,fg73r185,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r533,fg73r535,fg73r549,fg73r440,fg73r306,fg73r438],[1,21172144,133167228,91641732,71612674,5023757036,2760692,2483699,2483699,4967348,9394819,16042381,63782792,66104725]⟩,⟨[fg73r633,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r521,fg73r437,fg73r549,fg73r440,fg73r439,fg73r24],[2,42344288,20950694,286450696,326508812,10047514072,5521384,100,74096373,23757036,53035456,307077858,306566936]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r185,fg73r53,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r533,fg73r535,fg73r442,fg73r514],[1,21172144,97996121,5601644,63782792,187315920,39721278,5023757036,2760692,34375095,34375095,68750140,81953740,22496577]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r185,fg73r53,fg73r352,fg73r353,fg73r494,fg73r354,fg73r565,fg73r521,fg73r533,fg73r437,fg73r515],[1,21172144,16042381,71164636,31001296,138143676,56112026,5023757036,2760692,14797149,29594348,-14797149,16390748,26675667]⟩,⟨[fg73r633,fg73r487,fg73r268,fg73r185,fg73r53,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r521,fg73r533,fg73r437,fg73r615],[1,21172144,250714289,257894305,137703964,164819343,136139027,5023757036,2760692,11878518,242999684,-121499817,96417749,133378335]⟩]
private theorem fg73k17:WidePrice73.allOkay73 13 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r633,fg73r268,fg73r185,fg73r353,fg73r354,fg73r496,fg73r488,fg73r447,fg73r532,fg73r461,fg73r533,fg73r437,fg73r536,fg73r537],[3,91513215,1228632792,216289862,30150824292,15071271108,35635554,276377036,136736678,461726155,-136736678,233862706,-336989938,-63516432]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r21,fg73r352,fg73r354,fg73r489,fg73r531,fg73r533,fg73r534,fg73r436,fg73r535,fg73r24,fg73r493],[3,63516432,192548246,4694811,489763218,8282076,35635554,127856951,419206407,8282076,119163834,360113164,459850404,15071271108]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r21,fg73r352,fg73r354,fg73r488,fg73r531,fg73r533,fg73r436,fg73r535,fg73r24,fg73r545,fg73r493],[3,63516432,188407208,8835849,489763218,8282076,35635554,140280065,460616787,119163834,360113164,459850404,39776592,15071271108]⟩,⟨[fg73r633,fg73r487,fg73r351,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r436,fg73r535,fg73r24,fg73r564,fg73r435],[12,254065728,223598614,1959052872,60285084432,33128304,142542216,572901392,1668786355,476655336,1045966542,1839401616,173680793,591729171]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r533,fg73r436,fg73r535,fg73r24,fg73r545,fg73r564,fg73r458],[4,84688576,572901392,653017624,20095028144,11042768,47514072,317553205,158885112,635106210,613133872,20950694,296602511,232432987]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r436,fg73r535,fg73r24,fg73r545,fg73r445],[9,190549296,403321963,1469289654,45213813324,24846228,106906662,420840195,1381850361,357491502,1080339492,1567958420,119329776,188407208]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r436,fg73r535,fg73r24,fg73r547,fg73r548,fg73r564],[9,190549296,824162158,1469289654,45213813324,24846228,106906662,540169971,357491502,1080339492,1147118225,408417081,232432987,609247403]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r436,fg73r535,fg73r24,fg73r547,fg73r548,fg73r445],[9,190549296,824162158,1469289654,45213813324,24846228,106906662,540169971,357491502,1080339492,1147118225,408417081,841680390,609247403]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r533,fg73r535,fg73r24,fg73r548,fg73r549,fg73r450,fg73r475],[1,21172144,111199671,48068058,163254406,5023757036,2760692,47578645,95157240,105704823,47578645,11878518,79442556,21060917]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r436,fg73r535,fg73r24,fg73r547,fg73r564,fg73r548],[9,190549296,824162158,1469289654,45213813324,24846228,106906662,540169971,357491502,1080339492,1147118225,408417081,609247403,232432987]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r531,fg73r533,fg73r534,fg73r436,fg73r535,fg73r24,fg73r478],[3,63516432,4694811,489763218,15071271108,8282076,35635554,127856951,419206407,8282076,119163834,360113164,459850404,192548246]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r534,fg73r436,fg73r535,fg73r24,fg73r445,fg73r635],[27,571647888,1069685824,4407868962,135641439972,74538684,320719986,-62850867,841680390,1072474506,3241018476,4844155325,705501689,383570853]⟩,⟨[fg73r633,fg73r487,fg73r352,fg73r494,fg73r354,fg73r489,fg73r447,fg73r531,fg73r533,fg73r436,fg73r535,fg73r24,fg73r514,fg73r636],[4,84688576,653017624,20095028144,11042768,53035456,382704982,318535458,1008641830,356128169,743141628,230428890,5521384,394486114]⟩,⟨[fg73r633,fg73r487,fg73r352,fg73r494,fg73r354,fg73r531,fg73r533,fg73r535,fg73r24,fg73r547,fg73r637,fg73r480,fg73r549,fg73r450],[12,254065728,1959052872,60285084432,33128304,572901392,1192131019,92655870,1839401616,223598614,302974543,1068384507,142542216,953310672]⟩,⟨[fg73r633,fg73r487,fg73r352,fg73r494,fg73r354,fg73r565,fg73r447,fg73r533,fg73r534,fg73r436,fg73r535,fg73r24,fg73r515,fg73r480],[12,254065728,1959052872,60285084432,33128304,356672147,480435119,-356672147,439827859,476655336,1045966542,1358966497,499214363,591729171]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r521,fg73r24,fg73r515,fg73r446,fg73r450,fg73r448],[1,21172144,63621026,143225348,163254406,5023757036,2760692,50,153283468,11878518,47578645,79442556,74096373]⟩,⟨[fg73r633,fg73r487,fg73r352,fg73r494,fg73r354,fg73r489,fg73r447,fg73r533,fg73r534,fg73r535,fg73r24,fg73r450,fg73r452,fg73r451],[7,148205008,1142780842,35166299252,19324844,83149626,91047024,83149626,218724892,1041198470,981937252,556097892,658099475,458699427]⟩,⟨[fg73r633,fg73r487,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r534,fg73r436,fg73r535,fg73r24,fg73r453],[5,105860720,491389678,7824685,816272030,25118785180,13803460,59392590,59392590,141660411,198606390,685426574,766417340,127856951]⟩,⟨[fg73r633,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r447,fg73r533,fg73r434,fg73r436,fg73r535,fg73r161,fg73r551],[3,63516432,197243057,489763218,15071271108,8282076,35635554,48127143,180056657,280560130,119163834,360113164,-710517259,180056657]⟩,⟨[fg73r633,fg73r441,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r531,fg73r533,fg73r434,fg73r536,fg73r537],[3,69298688,88223091,175247532,370599384,119163834,30150824292,15071271108,35635554,21171545,63514635,39610650,-21173492,-63516432]⟩,⟨[fg73r633,fg73r441,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r531,fg73r533,fg73r434,fg73r539,fg73r540],[3,69298688,88223091,175247532,370599384,119163834,30150824292,15071271108,35635554,21171545,63514635,39610650,-1348,21172144]⟩,⟨[fg73r633,fg73r441,fg73r21,fg73r185,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r530,fg73r531,fg73r533,fg73r434,fg73r550],[3,69298688,88223091,175247532,370599384,119163834,30150824292,15071271108,35635554,42342940,21171545,63514635,39610650,21173492]⟩,⟨[fg73r638,fg73r351,fg73r352,fg73r353,fg73r494,fg73r520,fg73r354,fg73r502,fg73r490,fg73r356,fg73r492,fg73r487,fg73r574,fg73r459],[6,15524838,181213108,14584964,120,14586767,32347572,29166328,32349375,15795966,-12713126,2024568,862476,30000000000]⟩,⟨[fg73r638,fg73r351,fg73r441,fg73r185,fg73r296,fg73r353,fg73r494,fg73r428,fg73r355,fg73r502,fg73r492,fg73r487,fg73r574,fg73r575],[2,5174946,94632714,325064000,76049750,65266024,40,9994608137,5391863,125265526,-59376756,674856,287492,175947786]⟩,⟨[fg73r638,fg73r351,fg73r21,fg73r352,fg73r494,fg73r428,fg73r520,fg73r354,fg73r490,fg73r492,fg73r487,fg73r574,fg73r51,fg73r576],[2,5174946,5266522,65266024,40,10000000000,1,50481896,30632811,5889268,674856,287492,19849086,19850286]⟩,⟨[fg73r638,fg73r351,fg73r432,fg73r352,fg73r353,fg73r494,fg73r428,fg73r355,fg73r492,fg73r487,fg73r574,fg73r55,fg73r24,fg73r191],[2,5174946,7967002,58649262,6616762,40,9994608137,5391863,-727494,674856,287492,17400488,26831572,30632812]⟩,⟨[fg73r638,fg73r351,fg73r352,fg73r494,fg73r428,fg73r355,fg73r502,fg73r356,fg73r492,fg73r487,fg73r574,fg73r55,fg73r24,fg73r478],[2,5174946,65266024,40,9994608137,5391863,14583764,19850286,-13961018,674856,287492,10783726,6981286,3801238]⟩,⟨[fg73r638,fg73r351,fg73r579,fg73r441,fg73r185,fg73r432,fg73r352,fg73r494,fg73r354,fg73r355,fg73r490,fg73r356,fg73r639,fg73r640],[4,10349892,1349712,2400,29172332,29167528,130532048,80,40021567452,20000000000,21567452,39700572,1805653,574984]⟩,⟨[fg73r638,fg73r351,fg73r579,fg73r268,fg73r352,fg73r494,fg73r354,fg73r355,fg73r583,fg73r502,fg73r357,fg73r495,fg73r641,fg73r642],[4,10349892,1349712,10530644,130532048,80,39982234988,20000000000,3802440,50734980,35898132,21567452,574984,2011673]⟩,⟨[fg73r638,fg73r351,fg73r579,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r355,fg73r502,fg73r641,fg73r585,fg73r643,fg73r586],[2,5174946,674856,5265322,55054887,10211137,40,19989216274,10000000000,20421074,287492,10211738,1547098,10783125]⟩,⟨[fg73r638,fg73r351,fg73r579,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r502,fg73r644,fg73r641,fg73r585,fg73r522,fg73r588],[8,20699784,2699424,143594932,261064096,160,79956865096,40000000000,122528844,4022745,1149968,2404,79401144,122533644]⟩,⟨[fg73r645,fg73r351,fg73r441,fg73r21,fg73r505,fg73r352,fg73r353,fg73r494,fg73r354,fg73r355,fg73r490,fg73r357,fg73r487,fg73r574],[10,38441840,10442051,95330802,1199,145512958,11244792,18452040,100072673352,50000000000,61427361,38932680,3055040,3075310]⟩]
private theorem fg73k18:WidePrice73.allOkay73 13 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r646,fg73r351,fg73r21,fg73r185,fg73r352,fg73r494,fg73r354,fg73r355,fg73r490,fg73r356,fg73r357,fg73r492,fg73r487,fg73r574,fg73r647],[1,594366,5669498,1199,15675775,54700,10002279034,5000000000,2279034,7267118,2739410,-3304559,123911,247615,297267]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r649,fg73r53,fg73r352,fg73r353,fg73r354,fg73r496,fg73r431,fg73r488,fg73r650,fg73r651,fg73r652],[2,79886968,204505978,403647412,62570012,168334978,79810378,20749805952,10031037624,638957950,15518812,120879033,100,120878933]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r352,fg73r354,fg73r496,fg73r431,fg73r426,fg73r488,fg73r650,fg73r651,fg73r447,fg73r522,fg73r653],[2,79886968,421332202,185575344,21273553442,10031037624,599437272,563268168,15518812,100,100,358762190,643078546,160755151]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r649,fg73r505,fg73r352,fg73r354,fg73r496,fg73r426,fg73r488,fg73r650,fg73r651,fg73r24,fg73r288],[1,39943484,12659062,86251375,18625944,92787672,10157676990,5015518812,102252989,7759406,50,50,479099731,123532234]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r496,fg73r488,fg73r650,fg73r651,fg73r654,fg73r24,fg73r364],[2,79886968,204505978,466217424,105764966,79810378,20110848002,10031037624,15518812,100,100,120878933,638957950,403647412]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r53,fg73r353,fg73r520,fg73r354,fg73r496,fg73r488,fg73r650,fg73r651,fg73r654,fg73r24,fg73r609],[6,239660904,209870522,86352514,643078546,403647412,60332544006,30093112872,46556436,300,300,160813093,302284202,505004934]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r488,fg73r650,fg73r651,fg73r654,fg73r161,fg73r655],[6,239660904,209870522,505004934,86352514,643078546,30093112872,146318262,46556436,300,300,362636799,302284202,403647412]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r53,fg73r352,fg73r353,fg73r354,fg73r496,fg73r431,fg73r488,fg73r650,fg73r651,fg73r358,fg73r656],[2,79886968,204505978,62570012,168334978,79810378,20749805952,10031037624,638957950,15518812,80944873,100,403647412,80944773]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r185,fg73r53,fg73r354,fg73r496,fg73r488,fg73r650,fg73r651,fg73r532,fg73r533,fg73r657,fg73r658,fg73r2],[2,79886968,16749922,327957630,457503202,20110848002,10031037624,15518812,53943968,375512212,321539273,-321539273,160784122,133783217,474743568]⟩,⟨[fg73r648,fg73r268,fg73r53,fg73r353,fg73r354,fg73r496,fg73r489,fg73r659,fg73r651,fg73r533,fg73r24,fg73r657,fg73r609,fg73r660,fg73r661],[2,364919802,23611234,209186578,20110848002,10031037624,15518812,79886968,209263268,-64688100,121453150,88534883,183853790,80206912,47693466]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r489,fg73r651,fg73r533,fg73r24,fg73r657,fg73r662,fg73r663],[1,39943484,88363768,12993326,105780998,10055424001,5015518812,3563127,4196279,21745520,33257604,55975739,10872760,44130339,29061325]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r489,fg73r659,fg73r651,fg73r533,fg73r24,fg73r657,fg73r664,fg73r661],[2,364919802,183853790,23611234,209186578,20110848002,10031037624,15518812,79886968,209263268,-64688100,121453150,88534883,80206912,47693466]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r489,fg73r651,fg73r533,fg73r24,fg73r657,fg73r665,fg73r666],[2,79886968,44092154,183853790,23611234,209186578,20110848002,10031037624,15518812,129376300,-64688100,121453150,48431427,32513446,80206912]⟩,⟨[fg73r648,fg73r268,fg73r185,fg73r351,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r659,fg73r651,fg73r533,fg73r657,fg73r667,fg73r668],[6,1051545412,371055710,505004934,254687492,811413524,60332544006,30093112872,46556436,239660904,811643594,-285991195,329148071,219013739,86313452]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r21,fg73r185,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r651,fg73r532,fg73r533,fg73r657,fg73r669],[10,399434840,618882478,34380066,34389546,682117406,802699302,100554240010,50155188120,77594060,807295324,403647412,-403647412,402570959,2153406]⟩,⟨[fg73r648,fg73r487,fg73r441,fg73r352,fg73r354,fg73r489,fg73r650,fg73r447,fg73r531,fg73r533,fg73r534,fg73r24,fg73r670,fg73r671,fg73r493],[6,239660904,57649892,556726032,146318262,46556436,1018811,5164662,383695964,1197644328,146318262,2869433724,482265453,1445777548,30093112872]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r650,fg73r531,fg73r533,fg73r24,fg73r670,fg73r671,fg73r564,fg73r548],[18,718982712,542440954,1670178096,90279338616,438954786,139669308,3056433,1450373370,5069413512,8254303880,1446796359,4337332644,348802124,369491278]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r488,fg73r650,fg73r531,fg73r533,fg73r24,fg73r670,fg73r671,fg73r545],[6,239660904,10344577,67994469,556726032,30093112872,146318262,46556436,1018811,603173357,1929235638,2874598386,482265453,1445777548,119715567]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r650,fg73r533,fg73r24,fg73r670,fg73r671,fg73r445,fg73r547,fg73r548],[18,718982712,1992814324,1670178096,90279338616,438954786,139669308,3056433,2168666772,6803930510,1446796359,4337332644,1799175494,1590042678,3619040142]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r533,fg73r534,fg73r24,fg73r670,fg73r671,fg73r445,fg73r672,fg73r673],[15,599152260,257782759,1391815080,75232782180,365795655,116391090,-171380883,941339601,7321843172,1140865296,3422595888,135347207,129596673,158175300]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r494,fg73r354,fg73r489,fg73r531,fg73r533,fg73r534,fg73r24,fg73r670,fg73r671,fg73r665,fg73r478,fg73r22],[6,239660904,551561370,30093112872,146318262,46556436,383695964,1197644328,146318262,2874598386,482265453,1445777548,1018811,62814554,556726032]⟩,⟨[fg73r648,fg73r487,fg73r352,fg73r494,fg73r354,fg73r489,fg73r650,fg73r447,fg73r531,fg73r533,fg73r24,fg73r670,fg73r671,fg73r191,fg73r674],[6,239660904,556726032,30093112872,146318262,46556436,1018811,5164662,627559734,1929235638,2869433724,482265453,1445777548,39895616,48772754]⟩,⟨[fg73r648,fg73r487,fg73r352,fg73r494,fg73r354,fg73r489,fg73r650,fg73r531,fg73r533,fg73r24,fg73r670,fg73r671,fg73r449,fg73r514,fg73r478],[12,479321808,1113452064,60186225744,292636524,239431134,2037622,1206346714,3858471276,5681202303,964530906,2891555096,67994469,146318262,183294253]⟩,⟨[fg73r648,fg73r487,fg73r432,fg73r352,fg73r494,fg73r354,fg73r565,fg73r650,fg73r533,fg73r534,fg73r24,fg73r670,fg73r671,fg73r515,fg73r478],[18,718982712,399189950,1670178096,90279338616,438954786,244026656,3056433,-244026656,1206346714,8224605208,1446796359,4337332644,383695964,572139626]⟩,⟨[fg73r648,fg73r487,fg73r432,fg73r352,fg73r494,fg73r354,fg73r447,fg73r531,fg73r534,fg73r24,fg73r670,fg73r671,fg73r515,fg73r675,fg73r668],[66,2636269944,341957812,6123986352,331024241592,1609500882,226974266,244026656,4097902410,31051650168,4938879999,15415499716,512120796,732079968,598859719]⟩,⟨[fg73r648,fg73r487,fg73r441,fg73r352,fg73r494,fg73r354,fg73r565,fg73r447,fg73r531,fg73r534,fg73r24,fg73r670,fg73r671,fg73r515,fg73r669],[30,1198304520,288249460,2783630160,150465564360,731591310,366039984,624645474,122013328,1929235638,13748346456,2411327265,7228887740,598822164,5094055]⟩,⟨[fg73r648,fg73r487,fg73r441,fg73r352,fg73r494,fg73r354,fg73r489,fg73r650,fg73r447,fg73r533,fg73r534,fg73r24,fg73r670,fg73r671,fg73r676],[10,399434840,607677772,927876720,50155188120,243863770,77594060,129596673,8607770,77594060,627559734,4782389540,803775755,2281730592,383695964]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r650,fg73r531,fg73r532,fg73r533,fg73r24,fg73r677,fg73r537],[12,581630590,524341230,93913161,721696587,120665088012,60186225744,93112872,319698256,402570959,242834319,964878558,1891073148,-159849128,-479321808]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r185,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r659,fg73r650,fg73r532,fg73r533,fg73r678,fg73r679],[10,618882478,34380066,34389546,682117406,802699302,100554240010,50155188120,77594060,399434840,402758939,403647412,-403647412,-1206730164,402570959]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r352,fg73r353,fg73r354,fg73r489,fg73r659,fg73r650,fg73r531,fg73r533,fg73r24,fg73r678,fg73r680,fg73r493],[2,44092154,47051200,136802590,48772754,48772754,15518812,79886968,37596,160413824,496760284,763108446,271978204,111982397,10031037624]⟩,⟨[fg73r648,fg73r268,fg73r353,fg73r354,fg73r488,fg73r659,fg73r650,fg73r531,fg73r532,fg73r533,fg73r24,fg73r678,fg73r680,fg73r681,fg73r493],[6,84730498,51721098,146318262,46556436,239660904,112788,423022470,252502467,1016564943,1657704126,394853804,178041888,146737501,30093112872]⟩,⟨[fg73r648,fg73r21,fg73r351,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r659,fg73r650,fg73r533,fg73r24,fg73r678,fg73r564,fg73r191],[6,912983634,322702639,74460579,482265453,30093112872,146318262,46556436,239660904,112788,79868320,945536574,-79924564,402570959,1016088893]⟩]
private theorem fg73k19:WidePrice73.allOkay73 14 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r648,fg73r351,fg73r352,fg73r494,fg73r354,fg73r488,fg73r659,fg73r650,fg73r533,fg73r24,fg73r678,fg73r680,fg73r548,fg73r2,fg73r478],[6,483457790,556726032,30093112872,146318262,46556436,239660904,112788,722888924,1668251672,1206116644,482265453,1206346714,535178888,1799175494]⟩,⟨[fg73r648,fg73r268,fg73r351,fg73r494,fg73r354,fg73r488,fg73r659,fg73r650,fg73r532,fg73r533,fg73r24,fg73r678,fg73r680,fg73r564,fg73r609],[6,1077563272,112307102,30093112872,146318262,46556436,239660904,112788,278363016,351738236,1761146322,463815268,203902437,742408354,1320788508]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r682,fg73r661],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r683,fg73r668],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r684,fg73r685],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r686,fg73r687],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r688,fg73r689],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r690,fg73r691],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r692,fg73r693],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r694,fg73r695],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r696,fg73r697],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r698,fg73r699],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r700,fg73r701],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r352,fg73r494,fg73r354,fg73r488,fg73r531,fg73r533,fg73r24,fg73r678,fg73r540,fg73r681,fg73r2,fg73r702,fg73r703],[3,1311166091,278363016,15046556436,73159131,23278218,321539273,482352366,1437299193,321491504,39943484,361415491,25860549,482265453,964474512]⟩,⟨[fg73r648,fg73r268,fg73r53,fg73r494,fg73r354,fg73r488,fg73r659,fg73r531,fg73r532,fg73r533,fg73r24,fg73r678,fg73r681,fg73r2,fg73r704],[6,50249766,407804874,30093112872,146318262,46556436,239660904,321568244,482265453,482439279,945536574,-79924564,240565529,459525972,112788]⟩,⟨[fg73r648,fg73r441,fg73r21,fg73r352,fg73r354,fg73r496,fg73r488,fg73r659,fg73r650,fg73r533,fg73r24,fg73r678,fg73r680,fg73r545,fg73r705],[6,592828780,1877514540,556726032,60332544006,30093112872,46556436,239660904,112788,1929235638,2874598386,1206116644,482265453,1929235638,1206346714]⟩,⟨[fg73r648,fg73r441,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r659,fg73r650,fg73r533,fg73r24,fg73r678,fg73r547,fg73r548],[6,191623984,107841716,74460579,482265453,30093112872,146318262,46556436,239660904,112788,79868320,542965615,-79924564,369259075,402570959]⟩,⟨[fg73r648,fg73r268,fg73r53,fg73r353,fg73r494,fg73r354,fg73r659,fg73r650,fg73r531,fg73r24,fg73r678,fg73r547,fg73r706,fg73r549,fg73r707],[18,1941911324,259057542,1929235638,90279338616,438954786,718982712,338364,505004934,906852606,-1526278436,1515014802,482439279,139669308,606362456]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r659,fg73r650,fg73r24,fg73r678,fg73r706,fg73r549,fg73r708],[18,1436906390,1515014802,259057542,1929235638,90279338616,438954786,718982712,338364,906852606,-1526278436,482439279,139669308,403647412]⟩,⟨[fg73r648,fg73r441,fg73r352,fg73r494,fg73r354,fg73r489,fg73r659,fg73r650,fg73r447,fg73r531,fg73r533,fg73r534,fg73r24,fg73r678,fg73r709],[6,57649892,556726032,30093112872,146318262,46556436,239660904,482378241,5164662,383695964,1197644328,146318262,2869433724,1206116644,482265453]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r53,fg73r353,fg73r354,fg73r496,fg73r488,fg73r659,fg73r650,fg73r531,fg73r532,fg73r533,fg73r24,fg73r710],[12,581630590,524341230,93913161,721696587,120665088012,60186225744,93112872,319472680,319923832,402570959,242834319,964878558,1891073148,159849128]⟩,⟨[fg73r648,fg73r487,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r650,fg73r651,fg73r447,fg73r533,fg73r161,fg73r551,fg73r711],[4,159773936,1004785718,49640386,321510302,20062075248,97545508,31037624,161889746,161889746,396129962,-80944773,234227754,321626186,402570959]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r21,fg73r53,fg73r353,fg73r494,fg73r354,fg73r488,fg73r651,fg73r533,fg73r161,fg73r551,fg73r657,fg73r665],[10,399434840,1022529890,438027478,278469994,1206346714,50155188120,243863770,77594060,807295324,-403647412,-34389546,-403647412,402570959,2153406]⟩,⟨[fg73r648,fg73r487,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r489,fg73r650,fg73r533,fg73r434,fg73r161,fg73r551,fg73r670,fg73r671],[6,239660904,613517934,671167826,556726032,30093112872,146318262,46556436,1018811,722888924,1206346714,-1950788470,676332488,482265453,1445777548]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r650,fg73r533,fg73r434,fg73r161,fg73r551,fg73r677,fg73r537],[6,613517934,510412675,74460579,482265453,30093112872,146318262,46556436,159849128,79868320,402570959,-664747262,33311884,-79924564,-239660904]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r489,fg73r659,fg73r650,fg73r533,fg73r434,fg73r161,fg73r551,fg73r678],[6,613517934,510412675,74460579,482265453,30093112872,146318262,46556436,239660904,112788,79868320,402570959,-664747262,33311884,-79924564]⟩,⟨[fg73r648,fg73r268,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r488,fg73r659,fg73r650,fg73r533,fg73r434,fg73r161,fg73r551,fg73r710],[6,613517934,510412675,74460579,482265453,30093112872,146318262,46556436,159736340,159961916,79868320,402570959,-664747262,79868320,79924564]⟩,⟨[fg73r573,fg73r351,fg73r21,fg73r352,fg73r494,fg73r428,fg73r492,fg73r487,fg73r574,fg73r712,fg73r161,fg73r713,fg73r101,fg73r587,fg73r331],[1,4774206,2633261,32633012,2291615,5000000000,-17311829,333643,381933,9440665,30632811,9440665,5876341,6243104,24757671]⟩,⟨[fg73r573,fg73r351,fg73r441,fg73r432,fg73r352,fg73r353,fg73r494,fg73r428,fg73r354,fg73r490,fg73r492,fg73r487,fg73r574,fg73r714,fg73r715],[3,14322618,2847801,10981547,88458371,9440665,6874845,15000000000,25525203,21577113,6252988,1000929,1145799,10985150,5492575]⟩,⟨[fg73r573,fg73r351,fg73r21,fg73r352,fg73r428,fg73r492,fg73r487,fg73r577,fg73r578,fg73r712,fg73r161,fg73r713,fg73r101,fg73r587,fg73r331],[1,4774206,2633261,32633012,5000000000,-17311829,333643,2291615,381933,9440665,30632811,9440665,5876341,6243104,24757671]⟩,⟨[fg73r573,fg73r351,fg73r441,fg73r432,fg73r352,fg73r353,fg73r428,fg73r354,fg73r490,fg73r492,fg73r487,fg73r577,fg73r578,fg73r714,fg73r715],[3,14322618,2847801,10981547,88458371,9440665,15000000000,25525203,21577113,6252988,1000929,6874845,1145799,10985150,5492575]⟩,⟨[fg73r573,fg73r351,fg73r579,fg73r268,fg73r352,fg73r353,fg73r494,fg73r428,fg73r355,fg73r502,fg73r584,fg73r581,fg73r24,fg73r714,fg73r715],[6,28645236,2001858,15495530,176916742,18881330,13749690,29982370977,17629023,21963094,24703607,2291598,86308452,108278752,54139376]⟩]
private theorem fg73k20:WidePrice73.allOkay73 14 fg73c20=true:=by decide +kernel
@[reducible] private noncomputable def fg73c21:List FQ.C:=[⟨[fg73r716,fg73r717,fg73r268,fg73r432,fg73r649,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r577,fg73r719,fg73r720],[1,333643,6243054,12683745,4732162,31063511,1569501,2291615,10005794721,5000000000,11671062,4774206,12602381,381933,7445842]⟩,⟨[fg73r716,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r577,fg73r721,fg73r722,fg73r720],[6,2001858,37458324,76102470,176916742,18881330,13749690,59996911030,30000000000,32169076,28645236,94542934,2366081,2291598,54139376]⟩,⟨[fg73r716,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r447,fg73r723,fg73r724,fg73r725,fg73r574,fg73r722],[6,19017860,176916742,18881330,13749690,60051050406,30000000000,86308452,28645236,2945234,13735818,40403558,-2366081,2001858,2291598]⟩,⟨[fg73r716,fg73r717,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r723,fg73r724,fg73r726,fg73r727,fg73r722],[1,333643,2656016,2633261,32633012,2291615,10024756470,5000000000,30632811,4774206,2289303,3587038,9440665,1967791,381933]⟩,⟨[fg73r716,fg73r351,fg73r21,fg73r296,fg73r352,fg73r487,fg73r520,fg73r354,fg73r355,fg73r728,fg73r729,fg73r730,fg73r731,fg73r24,fg73r576],[1,4774206,1063760,156454,32633012,2291615,6243054,9994123659,5000000000,523167,7063509,333643,381933,28540143,7871164]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r185,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r732,fg73r729,fg73r730,fg73r731,fg73r513],[1,4774206,6243054,12684946,12683745,24974509,7658503,2291615,9994123659,5000000000,7445842,7063509,333643,381933,13534844]⟩,⟨[fg73r716,fg73r351,fg73r432,fg73r352,fg73r353,fg73r487,fg73r428,fg73r447,fg73r732,fg73r729,fg73r730,fg73r731,fg73r161,fg73r101,fg73r512],[3,14322618,2641021,88458371,9440665,6874845,15000000000,8340526,-4732162,21190527,1000929,1145799,43154226,17629023,27069688]⟩,⟨[fg73r716,fg73r351,fg73r717,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r447,fg73r729,fg73r733,fg73r734,fg73r619],[6,28645236,2001858,5282042,176916742,18881330,13749690,60051050406,30000000000,86308452,16681052,42381054,-2366081,2291598,54139376]⟩,⟨[fg73r638,fg73r351,fg73r21,fg73r352,fg73r494,fg73r428,fg73r492,fg73r487,fg73r574,fg73r712,fg73r161,fg73r713,fg73r101,fg73r587,fg73r331],[1,2587473,2633261,32633012,20,5000000000,-16905652,337428,143746,9925143,30632811,9925143,5391863,15316406,25242149]⟩,⟨[fg73r638,fg73r351,fg73r432,fg73r352,fg73r494,fg73r428,fg73r355,fg73r735,fg73r502,fg73r356,fg73r492,fg73r487,fg73r574,fg73r714,fg73r715],[8,20699784,29167524,261064096,160,39988904477,11095523,6981286,36148818,86382430,9481878,2699424,1149968,65325950,29172332]⟩,⟨[fg73r736,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r577,fg73r644,fg73r737,fg73r738],[4,1349712,20139816,50734980,117298524,13233524,80,39997294716,20000000000,18862168,10349892,57303712,10711917,574984,34800976]⟩,⟨[fg73r736,fg73r717,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r447,fg73r723,fg73r724,fg73r721,fg73r739],[4,1349712,13571084,117298524,13233524,80,40032095692,20000000000,53663144,10349892,2362920,12298240,22502736,363747,574984]⟩,⟨[fg73r736,fg73r351,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r447,fg73r732,fg73r729,fg73r740,fg73r741,fg73r742],[1,2587473,318211,29324631,3308381,20,10008023923,5000000000,13415786,3665290,-363747,5662033,337428,143746,8700244]⟩,⟨[fg73r736,fg73r351,fg73r296,fg73r352,fg73r487,fg73r520,fg73r354,fg73r355,fg73r732,fg73r728,fg73r729,fg73r730,fg73r743,fg73r24,fg73r576],[3,7762419,3703988,97899036,60,15104862,29983824411,15000000000,934119,2633261,16986099,1012284,431238,81365389,21875646]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r185,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r732,fg73r729,fg73r730,fg73r743,fg73r513],[1,2587473,5034954,12684946,12683745,24974509,7658503,20,9994608137,5000000000,8336497,5662033,337428,143746,13050366]⟩,⟨[fg73r736,fg73r351,fg73r432,fg73r352,fg73r353,fg73r487,fg73r428,fg73r447,fg73r732,fg73r729,fg73r730,fg73r743,fg73r161,fg73r101,fg73r512],[1,2587473,318211,29324631,3308381,20,5000000000,3665290,-363747,5662033,337428,143746,13415786,5391863,8700244]⟩,⟨[fg73r736,fg73r351,fg73r717,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r447,fg73r729,fg73r733,fg73r744,fg73r619],[4,10349892,1349712,1272844,117298524,13233524,80,40032095692,20000000000,53663144,14661160,22648132,-363747,574984,34800976]⟩,⟨[fg73r645,fg73r351,fg73r441,fg73r21,fg73r505,fg73r352,fg73r353,fg73r354,fg73r355,fg73r745,fg73r490,fg73r357,fg73r487,fg73r746,fg73r747],[10,38441840,10442051,95330802,1199,145512958,11244792,100072673352,50000000000,180,61427361,38932680,3055040,18452040,3075310]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r441,fg73r21,fg73r296,fg73r352,fg73r494,fg73r354,fg73r355,fg73r745,fg73r490,fg73r356,fg73r749,fg73r750],[2,7688368,611008,14372863,16817202,1199,31351550,3690408,20010033876,10000000000,97,10035075,14534850,-3071353,615062]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r441,fg73r21,fg73r296,fg73r352,fg73r354,fg73r355,fg73r745,fg73r490,fg73r356,fg73r749,fg73r746,fg73r747],[2,7688368,611008,14372863,16817202,1199,31351550,20010033876,10000000000,2460381,10035075,14534850,-3071353,3690408,615062]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r745,fg73r490,fg73r356,fg73r358,fg73r751,fg73r747],[2,7688368,611008,14372863,16817202,31351550,3690408,20010036274,10000000000,1841326,10036274,14533651,1199,3071353,615062]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r355,fg73r745,fg73r752,fg73r750,fg73r586,fg73r753,fg73r24],[2,7688368,611008,16977990,24164519,7187031,3690408,19989963726,10000000000,172,3071428,615062,7026243,10197062,20391726]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r21,fg73r352,fg73r494,fg73r428,fg73r745,fg73r752,fg73r750,fg73r586,fg73r161,fg73r430,fg73r101,fg73r587],[1,3844184,305504,15676026,15675775,1845204,5000000000,86,1535714,307531,11160918,24569925,6142781,5018137,5098531]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r268,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r745,fg73r752,fg73r750,fg73r522,fg73r588,fg73r24],[1,3844184,305504,5098531,15676026,15675775,1845204,9994981863,5000000000,86,1535714,307531,7267425,12285562,12284363]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r431,fg73r745,fg73r752,fg73r750,fg73r522,fg73r655],[1,3844184,305504,7187031,15676026,15675775,1845204,10019551788,5000000000,24569925,86,1535714,307531,7267425,12285562]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r21,fg73r352,fg73r354,fg73r355,fg73r431,fg73r745,fg73r502,fg73r357,fg73r495,fg73r752,fg73r746,fg73r747],[1,3844184,305504,8488995,15675775,9999918407,5000000000,4936544,1230228,5098531,7267425,5018137,1535714,1845204,307531]⟩,⟨[fg73r645,fg73r351,fg73r748,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r431,fg73r745,fg73r502,fg73r357,fg73r495,fg73r754,fg73r755],[1,3844184,305504,8488995,15675775,1845204,9999918407,5000000000,4936544,920738,5098531,7267425,5018137,1535714,307531]⟩]
private theorem fg73k21:WidePrice73.allOkay73 14 fg73c21=true:=by decide +kernel
@[reducible] private noncomputable def fg73c22:List FQ.C:=[⟨[fg73r646,fg73r351,fg73r21,fg73r185,fg73r352,fg73r354,fg73r355,fg73r756,fg73r490,fg73r356,fg73r357,fg73r492,fg73r487,fg73r574,fg73r757,fg73r758],[1,594366,5669498,1199,15675775,10002279034,5000000000,54700,2279034,7267118,2739410,-3304559,123911,247615,54700,297267]⟩,⟨[fg73r646,fg73r351,fg73r759,fg73r760,fg73r441,fg73r21,fg73r296,fg73r352,fg73r494,fg73r354,fg73r355,fg73r756,fg73r490,fg73r356,fg73r761,fg73r762],[4,2377464,495644,990460,10955242,22677992,2398,62703100,218800,40009111340,20000000000,201,9113738,40026112,-6043969,1189068]⟩,⟨[fg73r646,fg73r351,fg73r759,fg73r760,fg73r441,fg73r21,fg73r185,fg73r352,fg73r354,fg73r355,fg73r756,fg73r490,fg73r356,fg73r761,fg73r757,fg73r758],[4,2377464,495644,990460,10957640,22677992,4796,62703100,40009116136,20000000000,3786205,9116136,40026112,-6043969,218800,1189068]⟩,⟨[fg73r646,fg73r351,fg73r759,fg73r760,fg73r441,fg73r21,fg73r352,fg73r494,fg73r354,fg73r355,fg73r756,fg73r490,fg73r356,fg73r358,fg73r763,fg73r764],[4,2377464,495644,990460,10955242,22677992,62703100,218800,40009116136,20000000000,2476966,9116136,40023714,2398,6043969,1189068]⟩,⟨[fg73r646,fg73r351,fg73r759,fg73r21,fg73r352,fg73r353,fg73r494,fg73r354,fg73r355,fg73r756,fg73r502,fg73r357,fg73r495,fg73r765,fg73r766,fg73r767],[4,2377464,495644,51746464,52724534,9978566,218800,39990883864,20000000000,2377353,38184608,10090414,19094702,6241593,990460,1189068]⟩,⟨[fg73r646,fg73r351,fg73r759,fg73r760,fg73r21,fg73r352,fg73r353,fg73r354,fg73r355,fg73r756,fg73r502,fg73r357,fg73r495,fg73r765,fg73r757,fg73r758],[4,2377464,495644,990460,51746464,52724534,9978566,39990883864,20000000000,3983829,38184608,10090414,19094702,6241593,218800,1189068]⟩,⟨[fg73r646,fg73r351,fg73r759,fg73r760,fg73r21,fg73r649,fg73r352,fg73r494,fg73r354,fg73r355,fg73r756,fg73r502,fg73r357,fg73r495,fg73r768,fg73r769],[4,2377464,495644,990460,51746464,9978566,62703100,218800,39990883864,20000000000,494078,38184608,30047546,9116136,5052525,1189068]⟩,⟨[fg73r716,fg73r717,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r718,fg73r577,fg73r772,fg73r719,fg73r773],[10,3336430,62430540,72698074,18570708,276814778,49515342,22916150,100047942594,50000000000,35568668,47742060,85385722,5079761,3819330,54139376]⟩,⟨[fg73r716,fg73r717,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r718,fg73r577,fg73r774,fg73r722,fg73r773],[10,3336430,62430540,72698074,18570708,276814778,49515342,22916150,100047942594,50000000000,35568668,47742060,85385722,5079761,3819330,54139376]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r577,fg73r732,fg73r574,fg73r775,fg73r734,fg73r776],[3,14322618,18729162,38051235,88458371,9440665,6874845,29998455515,15000000000,16084538,32948849,-4732162,1000929,13534844,1145799,13534844]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r577,fg73r732,fg73r777,fg73r740,fg73r778,fg73r776],[3,14322618,18729162,38051235,88458371,9440665,6874845,29998455515,15000000000,16084538,32948849,-4732162,13534844,1000929,1145799,13534844]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r577,fg73r732,fg73r779,fg73r740,fg73r780,fg73r776],[3,14322618,18729162,38051235,88458371,9440665,6874845,29998455515,15000000000,16084538,32948849,-4732162,13534844,1000929,1145799,13534844]⟩,⟨[fg73r716,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r732,fg73r781,fg73r782,fg73r783,fg73r776,fg73r784],[3,18729162,38051235,88458371,9440665,6874845,29998455515,15000000000,16084538,14322618,-4732162,1000929,6302199,1145799,13534844,10242317]⟩,⟨[fg73r716,fg73r268,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r447,fg73r732,fg73r785,fg73r782,fg73r783,fg73r786,fg73r787,fg73r482],[3,24218134,88458371,9440665,6874845,5492575,29982370977,15000000000,10981547,-4732162,21577113,6302199,1145799,1000929,2291598,-14322618]⟩,⟨[fg73r716,fg73r21,fg73r296,fg73r352,fg73r487,fg73r520,fg73r354,fg73r355,fg73r728,fg73r783,fg73r786,fg73r787,fg73r788,fg73r484,fg73r24,fg73r576],[1,1063760,156454,32633012,2291615,6243054,9994123659,5000000000,523167,381933,333643,763866,-509331,1591402,28540143,7871164]⟩,⟨[fg73r716,fg73r268,fg73r185,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r732,fg73r783,fg73r786,fg73r787,fg73r788,fg73r484,fg73r513],[1,6243054,12684946,12683745,24974509,7658503,2291615,9994123659,5000000000,7445842,381933,333643,763866,-509331,1591402,13534844]⟩,⟨[fg73r716,fg73r432,fg73r352,fg73r353,fg73r487,fg73r428,fg73r447,fg73r732,fg73r783,fg73r786,fg73r787,fg73r788,fg73r484,fg73r161,fg73r101,fg73r512],[3,2641021,88458371,9440665,6874845,15000000000,8340526,-4732162,1145799,1000929,2291598,-1527993,4774206,43154226,17629023,27069688]⟩,⟨[fg73r716,fg73r268,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r718,fg73r447,fg73r732,fg73r785,fg73r783,fg73r786,fg73r787,fg73r789],[3,24218134,88458371,9440665,6874845,5492575,29982370977,15000000000,8020419,10981547,-4732162,21577113,1145799,1000929,2291598,6302199]⟩,⟨[fg73r716,fg73r351,fg73r185,fg73r432,fg73r353,fg73r487,fg73r354,fg73r355,fg73r577,fg73r447,fg73r790,fg73r461,fg73r791,fg73r725,fg73r574,fg73r722],[2,9548412,171026588,60732928,13920220,4583230,19988247318,10000000000,37218786,13186794,25672902,74225134,-25672902,15860979,667286,763866]⟩,⟨[fg73r716,fg73r351,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r790,fg73r791,fg73r792,fg73r778],[10,47742060,3336430,43859832,72698074,258244070,30944634,22916150,100047942594,50000000000,35568668,37643662,18570708,-54139376,5079761,3819330]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r790,fg73r791,fg73r793,fg73r574,fg73r794],[10,47742060,43859832,72698074,258244070,30944634,22916150,100047942594,50000000000,35568668,37643662,18570708,-54139376,5079761,3336430,3819330]⟩,⟨[fg73r716,fg73r351,fg73r717,fg73r268,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r577,fg73r790,fg73r791,fg73r733,fg73r734,fg73r24,fg73r344],[4,19096824,1334572,6090886,27229616,92769388,9166460,39976494636,20000000000,9508624,18881330,-18881330,1569501,1527732,19776308,4624034]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r352,fg73r487,fg73r771,fg73r795,fg73r791,fg73r434,fg73r729,fg73r796,fg73r574,fg73r722,fg73r24,fg73r459],[3,14322618,9288497,26298553,97899036,6874845,5876341,9440665,22445654,5876341,28319175,-5903373,1000929,1145799,36218175,15000000000]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r352,fg73r487,fg73r428,fg73r355,fg73r791,fg73r729,fg73r796,fg73r574,fg73r722,fg73r24,fg73r797,fg73r798,fg73r799],[2,9548412,14026990,65266024,4583230,9994123659,5876341,9440665,33008348,-3935582,667286,763866,58632361,6807404,2633261,21193347]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r21,fg73r770,fg73r487,fg73r428,fg73r355,fg73r795,fg73r791,fg73r729,fg73r796,fg73r574,fg73r722,fg73r24,fg73r22],[2,9548412,4233551,45774875,5876341,4583230,9994123659,5876341,8252557,18881330,18879450,-3935582,667286,763866,61265622,65266024]⟩,⟨[fg73r716,fg73r351,fg73r21,fg73r352,fg73r487,fg73r428,fg73r447,fg73r791,fg73r729,fg73r796,fg73r574,fg73r722,fg73r161,fg73r800,fg73r101,fg73r618],[1,4774206,21147878,32633012,2291615,5000000000,18514617,9440665,25944839,-1967791,333643,381933,12118194,9440665,5876341,24757671]⟩,⟨[fg73r716,fg73r351,fg73r717,fg73r268,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r795,fg73r791,fg73r434,fg73r443,fg73r729,fg73r801,fg73r722],[4,19096824,1334572,20219784,27229616,130532048,9166460,39976494636,20000000000,4112346,12337038,23825407,320043,37758900,7871164,1527732]⟩,⟨[fg73r716,fg73r351,fg73r717,fg73r268,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r795,fg73r791,fg73r434,fg73r443,fg73r729,fg73r722,fg73r802],[4,19096824,1334572,20219784,27229616,130532048,9166460,39976494636,20000000000,4112346,12337038,23825407,320043,37758900,1527732,7871164]⟩,⟨[fg73r716,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r790,fg73r791,fg73r434,fg73r803,fg73r482,fg73r804],[3,1000929,10110093,20793470,77473221,3187677,6874845,29993047782,15000000000,3558935,8619069,-12178004,5079761,-17488099,-14322618,1145799]⟩,⟨[fg73r716,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r790,fg73r791,fg73r434,fg73r788,fg73r484,fg73r804],[3,1000929,10110093,20793470,77473221,3187677,6874845,29993047782,15000000000,3558935,8619069,-12178004,5079761,-12713893,4774206,1145799]⟩,⟨[fg73r716,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r790,fg73r791,fg73r434,fg73r805,fg73r789,fg73r804],[3,1000929,10110093,20793470,77473221,3187677,6874845,29993047782,15000000000,3558935,8619069,-12178004,5079761,3165481,14322618,1145799]⟩,⟨[fg73r806,fg73r487,fg73r505,fg73r352,fg73r353,fg73r574,fg73r508,fg73r520,fg73r354,fg73r496,fg73r356,fg73r492,fg73r647,fg73r770,fg73r24],[5,6855065,6161598,189694005,4540730,100,31022550,16024288,49870587840,24937954900,36106267,4827837,3726385,380825,100284836]⟩]
private theorem fg73k22:WidePrice73.allOkay73 15 fg73c22=true:=by decide +kernel
@[reducible] private noncomputable def fg73c23:List FQ.C:=[⟨[fg73r806,fg73r487,fg73r21,fg73r352,fg73r574,fg73r494,fg73r565,fg73r357,fg73r647,fg73r770,fg73r161,fg73r551,fg73r101,fg73r587,fg73r331,fg73r288],[1,1371013,23060480,38846947,20,4987590980,6204510,5780003,745277,76165,26572052,6204510,1064392,10426111,25033018,11559606]⟩,⟨[fg73r806,fg73r487,fg73r807,fg73r441,fg73r296,fg73r352,fg73r574,fg73r808,fg73r508,fg73r354,fg73r496,fg73r565,fg73r356,fg73r639,fg73r809,fg73r24],[4,5484052,2981108,27653992,4257568,155387788,80,3632584,21185456,39896470272,19950363920,3632584,69358436,3038063,304660,13811360]⟩,⟨[fg73r806,fg73r487,fg73r807,fg73r21,fg73r352,fg73r574,fg73r494,fg73r565,fg73r639,fg73r809,fg73r161,fg73r551,fg73r101,fg73r587,fg73r331,fg73r288],[4,5484052,2981108,115361932,155387788,80,19950363920,24818040,3038063,304660,152528232,24818040,4257568,41704444,123252084,69358436]⟩,⟨[fg73r806,fg73r487,fg73r807,fg73r21,fg73r352,fg73r353,fg73r574,fg73r508,fg73r354,fg73r496,fg73r502,fg73r357,fg73r495,fg73r644,fg73r810],[2,2742026,1490554,16907146,70720623,6973271,40,12409020,19948235136,9975181960,20852222,13759405,9102055,4636369,152330]⟩,⟨[fg73r638,fg73r351,fg73r352,fg73r494,fg73r428,fg73r355,fg73r811,fg73r502,fg73r356,fg73r492,fg73r487,fg73r574,fg73r712,fg73r55,fg73r24,fg73r812],[2,5174946,65266024,40,9994608137,5391863,1900619,12683145,17949667,-15861637,674856,287492,1900619,14584964,12683143,1900619]⟩,⟨[fg73r736,fg73r717,fg73r268,fg73r185,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r718,fg73r577,fg73r737,fg73r720,fg73r813],[5,1687140,25174770,3176574,43353012,139934584,23230476,100,50033237824,25000000000,20065713,12937365,44875356,718730,10058365,20065713]⟩,⟨[fg73r736,fg73r717,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r718,fg73r577,fg73r644,fg73r737,fg73r813],[20,6748560,100699080,149271972,44893064,551691644,100968596,400,200070692332,100000000000,59509864,51749460,147314656,10058365,2874920,104402928]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r577,fg73r732,fg73r574,fg73r775,fg73r814,fg73r776],[1,2587473,5034954,12683745,29324631,3308381,20,9999323679,5000000000,4715542,11738455,-363747,337428,4350122,143746,4350122]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r577,fg73r732,fg73r777,fg73r740,fg73r734,fg73r776],[1,2587473,5034954,12683745,29324631,3308381,20,9999323679,5000000000,4715542,11738455,-363747,4350122,337428,143746,4350122]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r577,fg73r732,fg73r779,fg73r740,fg73r741,fg73r776,fg73r815,fg73r816],[1,2587473,32909163,30632811,32633012,20,9994608137,5000000000,60870111,2944634,16633036,337428,143746,16633036,27874209,9925143]⟩,⟨[fg73r736,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r718,fg73r732,fg73r781,fg73r782,fg73r817,fg73r776,fg73r784],[1,5034954,12683745,29324631,3308381,20,9999323679,5000000000,4715542,2587473,-363747,337428,1150072,143746,4350122,3293964]⟩,⟨[fg73r736,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r732,fg73r785,fg73r782,fg73r817,fg73r786,fg73r787,fg73r482],[1,3042603,3983501,29324631,3308381,20,1992351,9994608137,5000000000,-363747,6707893,1150072,143746,337428,718730,-2587473]⟩,⟨[fg73r736,fg73r296,fg73r352,fg73r487,fg73r520,fg73r354,fg73r355,fg73r732,fg73r728,fg73r817,fg73r786,fg73r787,fg73r788,fg73r484,fg73r24,fg73r576],[3,3703988,97899036,60,15104862,29983824411,15000000000,934119,2633261,431238,1012284,2156190,-862743,2587473,81365389,21875646]⟩,⟨[fg73r736,fg73r268,fg73r185,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r732,fg73r817,fg73r786,fg73r787,fg73r788,fg73r484,fg73r513],[1,5034954,12684946,12683745,24974509,7658503,20,9994608137,5000000000,8336497,143746,337428,718730,-287581,862491,13050366]⟩,⟨[fg73r736,fg73r432,fg73r352,fg73r353,fg73r487,fg73r428,fg73r447,fg73r732,fg73r817,fg73r786,fg73r787,fg73r788,fg73r484,fg73r161,fg73r101,fg73r512],[1,318211,29324631,3308381,20,5000000000,3665290,-363747,143746,337428,718730,-287581,862491,13415786,5391863,8700244]⟩,⟨[fg73r736,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r718,fg73r732,fg73r785,fg73r817,fg73r786,fg73r787,fg73r789],[1,3042603,3983501,29324631,3308381,20,1992351,9994608137,5000000000,1437401,-363747,6707893,143746,337428,718730,1150072]⟩,⟨[fg73r736,fg73r351,fg73r185,fg73r432,fg73r353,fg73r487,fg73r354,fg73r355,fg73r577,fg73r447,fg73r790,fg73r461,fg73r791,fg73r725,fg73r574,fg73r778],[12,31049676,1037787000,355714104,87397144,240,119935297644,60000000000,236254604,91680052,152099500,447288716,-152099500,98806795,4049136,1724952]⟩,⟨[fg73r736,fg73r351,fg73r717,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r771,fg73r577,fg73r447,fg73r790,fg73r791,fg73r792,fg73r818],[20,51749460,6748560,149002456,450723048,400,199958541268,100000000000,56075532,3434332,95565196,269516,100968596,-104402928,15581753,2874920]⟩,⟨[fg73r736,fg73r351,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r771,fg73r577,fg73r447,fg73r790,fg73r791,fg73r793,fg73r574,fg73r734],[20,51749460,149002456,450723048,400,199958541268,100000000000,56075532,3434332,95565196,269516,100968596,-104402928,15581753,6748560,2874920]⟩,⟨[fg73r736,fg73r351,fg73r717,fg73r268,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r577,fg73r790,fg73r791,fg73r733,fg73r744,fg73r24,fg73r344],[2,5174946,674856,144765,14583764,45415738,40,19989216274,10000000000,8526220,9925143,-9925143,1472317,287492,6981286,858583]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r352,fg73r487,fg73r771,fg73r795,fg73r791,fg73r434,fg73r729,fg73r796,fg73r574,fg73r819,fg73r24,fg73r459],[12,31049676,20718876,109070036,391596144,240,21567452,39700572,97534264,21567452,104210636,-20941527,4049136,1724952,150686436,60000000000]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r352,fg73r487,fg73r428,fg73r355,fg73r791,fg73r729,fg73r796,fg73r574,fg73r819,fg73r24,fg73r797,fg73r798,fg73r799],[4,10349892,24190536,130532048,80,19989216274,10783726,19850286,62348704,-6980509,1349712,574984,117264722,14583764,5266522,41417738]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r21,fg73r770,fg73r487,fg73r428,fg73r355,fg73r795,fg73r791,fg73r729,fg73r796,fg73r574,fg73r819,fg73r24,fg73r22],[12,31049676,9935150,271742382,32351178,240,59967648822,32351178,50484298,119101716,104210636,-20941527,4049136,1724952,367593732,391596144]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r352,fg73r487,fg73r428,fg73r791,fg73r434,fg73r729,fg73r796,fg73r574,fg73r819,fg73r161,fg73r800,fg73r101],[12,31049676,60419448,69369464,391596144,240,60000000000,18133120,100968596,104210636,-20941527,4049136,1724952,-105650116,18133120,64702356]⟩,⟨[fg73r736,fg73r351,fg73r717,fg73r268,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r795,fg73r791,fg73r434,fg73r443,fg73r729,fg73r801,fg73r820],[12,31049676,4049136,42286328,87502584,391596144,240,119935297644,60000000000,7492258,22476774,70022787,5320431,104210636,20941527,1724952]⟩,⟨[fg73r736,fg73r351,fg73r717,fg73r268,fg73r432,fg73r352,fg73r487,fg73r354,fg73r355,fg73r795,fg73r791,fg73r434,fg73r443,fg73r729,fg73r739,fg73r802],[12,31049676,4049136,42286328,87502584,391596144,240,119935297644,60000000000,7492258,22476774,70022787,5320431,104210636,1724952,20941527]⟩,⟨[fg73r736,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r795,fg73r790,fg73r791,fg73r434,fg73r803,fg73r482,fg73r722],[42,14171976,71556746,295618182,1088045988,10640862,840,419773541754,210000000000,3961495,135949827,-124065342,101149281,-134845144,-108673866,6037332]⟩,⟨[fg73r736,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r795,fg73r790,fg73r791,fg73r434,fg73r788,fg73r484,fg73r722],[42,14171976,71556746,295618182,1088045988,10640862,840,419773541754,210000000000,3961495,135949827,-124065342,101149281,-98620522,36224622,6037332]⟩,⟨[fg73r736,fg73r717,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r795,fg73r790,fg73r791,fg73r434,fg73r805,fg73r789,fg73r722],[42,14171976,71556746,295618182,1088045988,10640862,840,419773541754,210000000000,3961495,135949827,-124065342,101149281,26171278,108673866,6037332]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r649,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r756,fg73r757,fg73r822,fg73r720],[1,3844184,305504,5098481,3390464,3893268,14551056,1124719,1845204,10015052912,5000000000,20071049,4300097,6450787,307531,6142856]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r756,fg73r757,fg73r721,fg73r764,fg73r720],[1,3844184,305504,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,6895609,9046299,324439,307531,7440612]⟩,⟨[fg73r821,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r823,fg73r756,fg73r447,fg73r723,fg73r824,fg73r825,fg73r574,fg73r764],[1,11182466,13253300,2422475,1845204,10009510498,5000000000,14528635,3844184,409379,351390,1990741,5449871,-324439,305504,307531]⟩]
private theorem fg73k23:WidePrice73.allOkay73 15 fg73c23=true:=by decide +kernel
@[reducible] private noncomputable def fg73c24:List FQ.C:=[⟨[fg73r821,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r823,fg73r756,fg73r723,fg73r824,fg73r726,fg73r826,fg73r764],[2,611008,4142170,31352052,31351550,3690408,20039103576,10000000000,49139850,7688368,3279103,3981482,6054792,14534850,3071353,615062]⟩,⟨[fg73r821,fg73r351,fg73r21,fg73r296,fg73r505,fg73r352,fg73r487,fg73r354,fg73r355,fg73r426,fg73r756,fg73r732,fg73r827,fg73r828,fg73r829,fg73r24],[2,7688368,6620240,2261787,2422475,31351550,3690408,20000160688,10000000000,10196962,112,-2595512,11669850,611008,615062,49139850]⟩,⟨[fg73r821,fg73r351,fg73r21,fg73r352,fg73r353,fg73r487,fg73r428,fg73r756,fg73r447,fg73r732,fg73r827,fg73r828,fg73r829,fg73r161,fg73r101,fg73r512],[1,3844184,13173207,13253300,2422475,1845204,5000000000,56,2342131,-1297756,5834925,305504,307531,12537894,5018137,7440612]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r756,fg73r434,fg73r443,fg73r827,fg73r830,fg73r764],[6,23065104,1833024,26092310,50451606,94054650,11071224,59987878288,30000000000,17987110,7587571,32358110,2249288,44006702,9214059,1845186]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r756,fg73r434,fg73r443,fg73r827,fg73r764,fg73r831],[6,23065104,1833024,26092310,50451606,94054650,11071224,59987878288,30000000000,17987110,16801630,32358110,2249288,44006702,1845186,9214059]⟩]
private theorem fg73k24:WidePrice73.allOkay73 15 fg73c24=true:=by decide +kernel
@[reducible] private noncomputable def fg73c25:List FQ.C:=[⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r21,fg73r649,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r836,fg73r447,fg73r837,fg73r720],[1,594366,123911,247615,6769502,1686055,12902284,2773491,54700,10007817889,5000000000,10096923,4680266,7083009,3379038,297267,5052525]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r836,fg73r447,fg73r838,fg73r839,fg73r720],[12,7132392,1486932,2971380,81234024,148083188,40026112,656400,120066837788,60000000000,94186196,67770483,98484548,40548456,1881149,3567204,67374520]⟩,⟨[fg73r832,fg73r351,fg73r834,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r836,fg73r447,fg73r840,fg73r574,fg73r839,fg73r720],[12,7132392,2971380,81234024,148083188,40026112,656400,120066837788,60000000000,94186196,67376266,98484548,40548456,1881149,1486932,3567204,67374520]⟩,⟨[fg73r832,fg73r833,fg73r834,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r841,fg73r835,fg73r447,fg73r842,fg73r723,fg73r726,fg73r843,fg73r839],[4,495644,990460,75031128,62108536,218800,40072674592,20000000000,81790728,2377464,5251625,14110716,594564,9710700,37647856,5746687,1189068]⟩,⟨[fg73r832,fg73r351,fg73r441,fg73r21,fg73r296,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r835,fg73r728,fg73r785,fg73r844,fg73r845,fg73r846,fg73r847],[6,3566196,20274228,52148895,3597,75922743,18131907,328200,59986325796,30000000000,300,1881149,33683663,18132246,743466,1485690,1783602]⟩,⟨[fg73r832,fg73r351,fg73r834,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r447,fg73r434,fg73r443,fg73r844,fg73r848,fg73r574,fg73r849],[12,7132392,2971380,139492408,188109300,656400,120024818676,60000000000,52167084,4764238,71458432,42803396,15454988,98084444,-18131907,1486932,3567204]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r21,fg73r432,fg73r352,fg73r487,fg73r431,fg73r835,fg73r447,fg73r434,fg73r443,fg73r844,fg73r850,fg73r839,fg73r459],[12,7132392,1486932,2971380,164311084,24818676,188109300,656400,27348408,5989,71458432,42803396,15454988,98084444,18131907,3567204,60000000000]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r447,fg73r434,fg73r443,fg73r844,fg73r839,fg73r851],[12,7132392,1486932,2971380,139492408,188109300,656400,120024818676,60000000000,52167084,18137896,71458432,42803396,15454988,98084444,3567204,18131907]⟩,⟨[fg73r832,fg73r833,fg73r834,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r447,fg73r434,fg73r443,fg73r852,fg73r482,fg73r853,fg73r854],[12,1486932,2971380,139492408,188109300,656400,120024818676,60000000000,52167084,2982773,71458432,42803396,15454988,90952052,-7132392,3567204,18131907]⟩,⟨[fg73r832,fg73r833,fg73r834,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r841,fg73r835,fg73r447,fg73r434,fg73r443,fg73r855,fg73r853,fg73r856],[12,1486932,2971380,139492408,188109300,656400,120024818676,60000000000,52167084,7132392,13689771,71458432,42803396,15454988,90952052,3567204,18131907]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r732,fg73r574,fg73r857,fg73r734,fg73r858],[5,23871030,31215270,36349037,9285354,138407389,24757671,11458075,50023971297,25000000000,17784334,18821831,10159522,1668215,6767422,1909665,6767422]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r732,fg73r859,fg73r740,fg73r778,fg73r858],[5,23871030,31215270,36349037,9285354,138407389,24757671,11458075,50023971297,25000000000,17784334,18821831,10159522,6767422,1668215,1909665,6767422]⟩,⟨[fg73r716,fg73r351,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r732,fg73r860,fg73r740,fg73r780,fg73r858],[5,23871030,31215270,36349037,9285354,138407389,24757671,11458075,50023971297,25000000000,17784334,18821831,10159522,6767422,1668215,1909665,6767422]⟩,⟨[fg73r716,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r771,fg73r718,fg73r732,fg73r785,fg73r861,fg73r782,fg73r862,fg73r858],[3,15431605,19761619,84068335,13830701,6874845,3297557,30021881301,15000000000,13170108,14322618,4047910,1821951,1000929,19472307,1145799,3292527]⟩,⟨[fg73r716,fg73r351,fg73r352,fg73r487,fg73r428,fg73r355,fg73r863,fg73r577,fg73r795,fg73r791,fg73r796,fg73r574,fg73r722,fg73r24,fg73r864,fg73r865,fg73r866],[12,57290472,391596144,27499380,59964741954,35258046,3066244,29071500,10533044,-35850716,29767083,4003716,4583196,367593732,64383604,3066244,213522300]⟩,⟨[fg73r867,fg73r868,fg73r268,fg73r432,fg73r352,fg73r353,fg73r647,fg73r508,fg73r354,fg73r496,fg73r431,fg73r595,fg73r593,fg73r644,fg73r869,fg73r870],[12,8943324,125112732,23670456,396804928,69358436,240,74454120,119845891312,59851091760,156480496,16452156,117522472,7285429,913980,82131140]⟩,⟨[fg73r867,fg73r868,fg73r268,fg73r21,fg73r185,fg73r351,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r595,fg73r593,fg73r644,fg73r869,fg73r871],[4,2981108,41704244,38317724,1560184,21389836,116865684,38522104,80,39896470272,19950363920,24818040,5484052,76835816,10129789,304660,46207876]⟩,⟨[fg73r867,fg73r868,fg73r268,fg73r21,fg73r352,fg73r647,fg73r508,fg73r354,fg73r496,fg73r431,fg73r595,fg73r593,fg73r842,fg73r726,fg73r872,fg73r870],[2,1490554,15072119,7614130,71913891,40,12409020,20001379240,9975181960,53144104,2742026,8027606,5780003,11559206,152330,7908787]⟩,⟨[fg73r867,fg73r868,fg73r268,fg73r21,fg73r352,fg73r647,fg73r354,fg73r496,fg73r431,fg73r565,fg73r595,fg73r593,fg73r842,fg73r724,fg73r726,fg73r872,fg73r871],[2,1490554,7163332,40340957,71913891,40,20001379240,9975181960,53144104,12409020,2742026,17028072,5780003,7908787,23968226,152330,12409020]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r352,fg73r353,fg73r647,fg73r808,fg73r508,fg73r354,fg73r496,fg73r565,fg73r732,fg73r599,fg73r873,fg73r874,fg73r24,fg73r875],[2,2742026,20852122,59289893,18404001,40,3945076,8463944,19948235136,9975181960,3945076,25247996,10531994,1490554,152330,2648112,20532785]⟩,⟨[fg73r867,fg73r487,fg73r21,fg73r296,fg73r352,fg73r647,fg73r508,fg73r520,fg73r354,fg73r496,fg73r732,fg73r599,fg73r876,fg73r877,fg73r24,fg73r288],[1,1371013,16431463,7977940,38846947,20,6204510,10426061,9974117568,4987590980,-5780003,5265997,745277,76165,38132058,17339609]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r185,fg73r352,fg73r353,fg73r647,fg73r520,fg73r354,fg73r496,fg73r732,fg73r599,fg73r876,fg73r877,fg73r498,fg73r514],[2,2742026,16907046,39097816,48853411,28840483,40,3945076,19948235136,9975181960,46120960,10531994,1490554,152330,51842231,12409020]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r352,fg73r353,fg73r647,fg73r808,fg73r508,fg73r354,fg73r496,fg73r565,fg73r732,fg73r599,fg73r876,fg73r877,fg73r24,fg73r515],[6,8226078,62556366,198402464,34679218,120,11835228,45924617,59844705408,29925545880,11835228,34678418,31595982,4471662,456990,90075476,20532785]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r494,fg73r565,fg73r732,fg73r599,fg73r876,fg73r877,fg73r161,fg73r551,fg73r101,fg73r331],[3,4113039,31278183,51842231,99201232,17339609,60,14962772940,18613530,17339209,15797991,2235831,228495,45037738,18613530,3193176,57759845]⟩,⟨[fg73r867,fg73r487,fg73r185,fg73r432,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r593,fg73r447,fg73r532,fg73r461,fg73r533,fg73r725,fg73r770,fg73r878],[12,16452156,1035437556,232417596,146872652,240,119689410816,59851091760,74454120,405006988,34532624,159645356,477379240,-234099476,135918995,8943324,913980]⟩,⟨[fg73r867,fg73r487,fg73r868,fg73r268,fg73r21,fg73r185,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r593,fg73r532,fg73r533,fg73r792,fg73r879],[4,5484052,2981108,20314408,38317724,1560184,95475848,17132268,80,39896470272,19950363920,24818040,71351764,21389836,-46207876,13481049,304660]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r185,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r593,fg73r532,fg73r533,fg73r793,fg73r770,fg73r880],[4,5484052,20314408,38317724,1560184,95475848,17132268,80,39896470272,19950363920,24818040,71351764,21389836,-46207876,13481049,2981108,304660]⟩,⟨[fg73r867,fg73r487,fg73r868,fg73r268,fg73r21,fg73r185,fg73r351,fg73r352,fg73r647,fg73r354,fg73r496,fg73r593,fg73r532,fg73r533,fg73r733,fg73r881,fg73r594],[4,5484052,2981108,3182140,38317724,1560184,7685772,78343580,80,39896470272,19950363920,71351764,38522104,-46207876,13481049,304660,24818040]⟩,⟨[fg73r867,fg73r487,fg73r868,fg73r268,fg73r21,fg73r185,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r593,fg73r533,fg73r733,fg73r881,fg73r549],[4,5484052,2981108,41704244,38317724,1560184,116865684,38522104,80,39896470272,19950363920,46207876,71351764,-46207876,13481049,304660,21389836]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r351,fg73r352,fg73r647,fg73r538,fg73r565,fg73r531,fg73r533,fg73r599,fg73r796,fg73r770,fg73r882,fg73r24,fg73r493],[12,16452156,28807472,57170016,2128784,466163364,240,4257568,74454120,96305260,208075308,94121540,-17340009,8943324,913980,453327128,59851091760]⟩,⟨[fg73r867,fg73r487,fg73r352,fg73r647,fg73r494,fg73r496,fg73r565,fg73r533,fg73r599,fg73r796,fg73r770,fg73r882,fg73r24,fg73r564,fg73r548,fg73r883,fg73r799],[4,5484052,155387788,80,19948235136,2128784,24818040,106520614,234105216,-47905211,2981108,304660,94847266,73657688,57680966,168500832,135596222]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r351,fg73r352,fg73r647,fg73r494,fg73r496,fg73r565,fg73r593,fg73r533,fg73r796,fg73r770,fg73r882,fg73r24,fg73r605],[1,1371013,10426061,28840483,532196,38846947,20,4987058784,532196,6204510,8207415,-6736706,4574078,745277,76165,38132058,24076315]⟩]
private theorem fg73k25:WidePrice73.allOkay73 16 fg73c25=true:=by decide +kernel
@[reducible] private noncomputable def fg73c26:List FQ.C:=[⟨[fg73r867,fg73r487,fg73r268,fg73r432,fg73r352,fg73r647,fg73r494,fg73r496,fg73r531,fg73r533,fg73r599,fg73r796,fg73r770,fg73r882,fg73r24,fg73r514,fg73r884],[4,5484052,620216,7890152,155387788,80,19948235136,2128784,41084028,123252084,103232044,-5780003,2981108,304660,144638080,24818040,53893648]⟩,⟨[fg73r867,fg73r487,fg73r352,fg73r647,fg73r494,fg73r496,fg73r565,fg73r533,fg73r534,fg73r599,fg73r796,fg73r770,fg73r882,fg73r24,fg73r449,fg73r604,fg73r344],[20,27420260,776938940,400,99741175680,10643920,124090200,-124090200,94176476,233845444,-28900015,14905540,1523300,709677520,52963640,138722652,254186968]⟩,⟨[fg73r867,fg73r487,fg73r441,fg73r21,fg73r352,fg73r647,fg73r494,fg73r496,fg73r565,fg73r533,fg73r534,fg73r599,fg73r796,fg73r770,fg73r882,fg73r24,fg73r619],[20,27420260,95296048,105927280,776938940,400,99741175680,10643920,124090200,-124090200,94176476,233845444,-28900015,14905540,1523300,762641160,115464316]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r352,fg73r647,fg73r494,fg73r565,fg73r533,fg73r434,fg73r599,fg73r796,fg73r770,fg73r882,fg73r161,fg73r551,fg73r101],[12,16452156,125112732,153475276,466163364,240,59851091760,74454120,15464788,192610520,94121540,-17340009,8943324,913980,-312857384,89918908,12772704]⟩,⟨[fg73r867,fg73r487,fg73r868,fg73r268,fg73r21,fg73r352,fg73r647,fg73r354,fg73r496,fg73r431,fg73r565,fg73r533,fg73r434,fg73r534,fg73r599,fg73r801,fg73r885],[12,16452156,8943324,35193824,63556368,466163364,240,119916066880,59851091760,226656064,74454120,-74454120,57732158,44959454,94121540,17340009,913980]⟩,⟨[fg73r867,fg73r487,fg73r868,fg73r268,fg73r21,fg73r352,fg73r647,fg73r354,fg73r496,fg73r431,fg73r565,fg73r533,fg73r434,fg73r534,fg73r599,fg73r872,fg73r802],[12,16452156,8943324,35193824,63556368,466163364,240,119916066880,59851091760,226656064,74454120,-74454120,57732158,44959454,94121540,913980,17340009]⟩,⟨[fg73r867,fg73r868,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r431,fg73r565,fg73r533,fg73r434,fg73r534,fg73r600,fg73r537,fg73r886],[2,1490554,13572308,16372731,71913891,5780003,40,19955184464,9975181960,6949328,12409020,-12409020,11548694,3639907,-2468444,-2742026,152330]⟩,⟨[fg73r867,fg73r868,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r431,fg73r565,fg73r533,fg73r434,fg73r534,fg73r606,fg73r540,fg73r886],[6,4471662,40716924,49118193,215741673,17340009,120,59865553392,29925545880,20847984,37227060,-37227060,34646082,10919721,-4663306,2742026,456990]⟩,⟨[fg73r867,fg73r868,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r431,fg73r565,fg73r595,fg73r533,fg73r434,fg73r534,fg73r607,fg73r886],[2,1490554,13572308,16372731,71913891,5780003,40,19955184464,9975181960,6949328,12409020,273582,-12409020,11548694,3639907,2468444,152330]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r732,fg73r574,fg73r857,fg73r814,fg73r858],[5,12937365,25174770,37317993,11223266,137922911,25242149,100,50017673083,25000000000,14877466,23891299,15581753,1687140,6525183,718730,6525183]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r732,fg73r859,fg73r740,fg73r734,fg73r858],[5,12937365,25174770,37317993,11223266,137922911,25242149,100,50017673083,25000000000,14877466,23891299,15581753,6525183,1687140,718730,6525183]⟩,⟨[fg73r736,fg73r351,fg73r268,fg73r432,fg73r770,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r771,fg73r577,fg73r732,fg73r860,fg73r740,fg73r741,fg73r858],[5,12937365,25174770,37317993,11223266,137922911,25242149,100,50017673083,25000000000,14877466,23891299,15581753,6525183,1687140,718730,6525183]⟩,⟨[fg73r736,fg73r268,fg73r432,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r771,fg73r718,fg73r732,fg73r785,fg73r861,fg73r782,fg73r887,fg73r858],[3,11240125,20399767,83749261,14149775,60,3864737,30021846099,15000000000,12673896,7762419,7358023,1112835,1012284,16124112,431238,3168474]⟩,⟨[fg73r736,fg73r351,fg73r352,fg73r487,fg73r428,fg73r355,fg73r863,fg73r577,fg73r795,fg73r791,fg73r796,fg73r574,fg73r819,fg73r24,fg73r864,fg73r865,fg73r866],[12,31049676,391596144,240,59967648822,32351178,7407976,25578276,10533044,-25695248,27729315,4049136,1724952,367593732,49886404,7407976,194683368]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r888,fg73r756,fg73r757,fg73r772,fg73r822,fg73r889],[5,19220920,1527520,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,4715597,15469047,2098111,1537655,22321836]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r888,fg73r756,fg73r757,fg73r890,fg73r764,fg73r889],[5,19220920,1527520,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,2617486,15469047,2098111,1537655,22321836]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r756,fg73r757,fg73r732,fg73r574,fg73r891,fg73r767,fg73r892],[1,3844184,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,4710931,9046299,-1297756,305504,3720306,307531,3720306]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r756,fg73r757,fg73r732,fg73r893,fg73r894,fg73r758,fg73r892],[1,3844184,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,2216695,9046299,-1297756,3720306,305504,307531,3720306]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r756,fg73r757,fg73r732,fg73r895,fg73r896,fg73r897,fg73r892],[1,3844184,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,649106,9046299,-1297756,305504,3414802,307531,3720306]⟩,⟨[fg73r821,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r823,fg73r756,fg73r732,fg73r895,fg73r898,fg73r899,fg73r892,fg73r900],[1,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,3844184,802974,-1297756,305504,1691523,307531,3720306,2799740]⟩,⟨[fg73r821,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r756,fg73r732,fg73r785,fg73r898,fg73r899,fg73r786,fg73r901,fg73r482],[2,10195763,21662152,26506600,4844950,3690408,1199,19989963726,10000000000,4305844,-2595512,14880025,3383046,615062,611008,1230124,-7688368]⟩,⟨[fg73r821,fg73r21,fg73r505,fg73r352,fg73r487,fg73r354,fg73r355,fg73r426,fg73r823,fg73r756,fg73r732,fg73r899,fg73r892,fg73r786,fg73r901,fg73r902,fg73r24],[4,8716906,4844950,62703100,7380816,40000321376,20000000000,20393924,15376736,1044,-5191024,1230124,2261787,1222016,198461,-6766092,98279700]⟩,⟨[fg73r821,fg73r21,fg73r352,fg73r353,fg73r487,fg73r428,fg73r823,fg73r756,fg73r447,fg73r732,fg73r899,fg73r786,fg73r901,fg73r902,fg73r161,fg73r101,fg73r512],[1,13173207,13253300,2422475,1845204,5000000000,3844184,261,2342131,-1297756,307531,305504,615062,-1691523,12537894,5018137,7440612]⟩,⟨[fg73r821,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r520,fg73r354,fg73r355,fg73r823,fg73r756,fg73r732,fg73r785,fg73r899,fg73r786,fg73r901,fg73r903],[2,10195763,21662152,26506600,4844950,3690408,1199,19989963726,10000000000,4305322,6766614,-2595512,14880025,615062,611008,1230124,3383046]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r185,fg73r353,fg73r487,fg73r354,fg73r355,fg73r756,fg73r757,fg73r447,fg73r904,fg73r461,fg73r905,fg73r825,fg73r574,fg73r764],[3,11532552,240279,37262625,5639501,5535612,29984945589,15000000000,1228137,23883049,5638748,20693912,36504052,-20693912,8559677,916512,922593]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r888,fg73r756,fg73r757,fg73r904,fg73r905,fg73r906,fg73r758],[5,19220920,1527520,5939418,39274156,39272901,9226020,50025084690,25000000000,41868828,2768849,7647194,15469047,19552987,-22321836,2098111,1537655]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r771,fg73r835,fg73r836,fg73r790,fg73r791,fg73r907,fg73r574,fg73r846],[5,19220920,5939418,39274156,39272901,9226020,50025084690,25000000000,41868828,2768849,11689568,15469047,19552987,-22321836,2098111,1527520,1537655]⟩,⟨[fg73r821,fg73r351,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r888,fg73r756,fg73r757,fg73r904,fg73r905,fg73r908,fg73r767],[5,19220920,1527520,5939418,39274156,39272901,9226020,50025084690,25000000000,41868828,2768849,375662,15469047,19552987,-22321836,2098111,1537655]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r487,fg73r431,fg73r771,fg73r835,fg73r795,fg73r791,fg73r434,fg73r844,fg73r848,fg73r574,fg73r909,fg73r459],[6,23065104,25779854,50139150,94054650,11071224,29171454,312456,206536,4811032,14120640,29483910,44006702,-9214059,1833024,1845186,30000000000]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r487,fg73r428,fg73r756,fg73r905,fg73r434,fg73r827,fg73r910,fg73r574,fg73r764,fg73r161,fg73r911,fg73r101],[6,23065104,30590886,54950182,94054650,11071224,30000000000,206536,4498576,39105974,44006702,-9214059,1833024,1845186,-9004346,4498576,30108822]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r770,fg73r352,fg73r487,fg73r428,fg73r355,fg73r835,fg73r795,fg73r791,fg73r844,fg73r848,fg73r574,fg73r909,fg73r24],[6,23065104,11037899,35397195,15054411,94054650,11071224,29984945589,15054411,206536,19552987,43604550,44006702,-9214059,1833024,1845186,147419550]⟩,⟨[fg73r821,fg73r351,fg73r21,fg73r352,fg73r487,fg73r428,fg73r355,fg73r756,fg73r447,fg73r912,fg73r905,fg73r827,fg73r910,fg73r574,fg73r764,fg73r913,fg73r449],[6,23065104,52682850,94054650,11071224,29984945589,15054411,206536,119095996,34607398,73713372,44006702,-9214059,1833024,1845186,30108822,28323554]⟩]
private theorem fg73k26:WidePrice73.allOkay73 16 fg73c26=true:=by decide +kernel
@[reducible] private noncomputable def fg73c27:List FQ.C:=[⟨[fg73r821,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r888,fg73r756,fg73r904,fg73r905,fg73r434,fg73r914,fg73r482,fg73r915],[3,916512,6081384,24403738,28599207,5535612,30006658370,15000000000,19246586,822065,23593166,9214059,-10036124,4196222,-14100025,-11532552,922593]⟩,⟨[fg73r821,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r888,fg73r823,fg73r756,fg73r904,fg73r905,fg73r434,fg73r902,fg73r915],[3,916512,6081384,24403738,28599207,5535612,30006658370,15000000000,19246586,822065,11532552,26160639,9214059,-10036124,4196222,-14100025,922593]⟩,⟨[fg73r821,fg73r766,fg73r268,fg73r21,fg73r352,fg73r487,fg73r354,fg73r355,fg73r431,fg73r888,fg73r756,fg73r904,fg73r905,fg73r434,fg73r916,fg73r903,fg73r915],[3,916512,6081384,24403738,28599207,5535612,30006658370,15000000000,19246586,822065,51793216,9214059,-10036124,4196222,2567473,11532552,922593]⟩]
private theorem fg73k27:WidePrice73.allOkay73 16 fg73c27=true:=by decide +kernel
@[reducible] private noncomputable def fg73c28:List FQ.C:=[⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r835,fg73r836,fg73r447,fg73r772,fg73r837,fg73r918],[4,2377464,495644,990460,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,5250672,14861644,13470108,1683799,1189068,13474904]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r835,fg73r836,fg73r447,fg73r838,fg73r839,fg73r918],[4,2377464,495644,990460,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,2377805,14861644,13470108,2872867,1189068,13474904]⟩,⟨[fg73r832,fg73r351,fg73r834,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r835,fg73r836,fg73r447,fg73r919,fg73r840,fg73r574,fg73r839,fg73r918],[2,1188732,495230,20357033,22446225,8905325,109400,20015550689,10000000000,6702919,291,7361756,6815631,57555,1430678,247822,594534,6702919]⟩,⟨[fg73r832,fg73r351,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r836,fg73r447,fg73r732,fg73r574,fg73r920,fg73r921,fg73r922,fg73r923],[3,1783098,20308506,37020797,10006528,164100,30016709447,15000000000,23546549,11889273,24621137,10137114,1881149,371733,742845,7678970,891801,8421815]⟩,⟨[fg73r832,fg73r351,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r836,fg73r447,fg73r732,fg73r924,fg73r925,fg73r647,fg73r926,fg73r923],[3,1783098,20308506,37020797,10006528,164100,30016709447,15000000000,23546549,9412774,24621137,10137114,1881149,8421815,371733,742845,891801,8421815]⟩,⟨[fg73r832,fg73r351,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r835,fg73r836,fg73r447,fg73r732,fg73r927,fg73r920,fg73r928,fg73r847,fg73r923],[3,1783098,20308506,37020797,10006528,164100,30016709447,15000000000,23546549,6192809,24621137,10137114,1881149,371733,742845,7307237,891801,8421815]⟩,⟨[fg73r832,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r841,fg73r835,fg73r447,fg73r732,fg73r785,fg73r927,fg73r920,fg73r929,fg73r930,fg73r923],[3,31355776,37020797,10006528,164100,29994614907,15000000000,1452009,1783098,3195267,10137114,1881149,11047270,371733,742845,4309695,891801,2898180]⟩,⟨[fg73r832,fg73r351,fg73r834,fg73r185,fg73r53,fg73r353,fg73r487,fg73r354,fg73r355,fg73r835,fg73r836,fg73r447,fg73r931,fg73r461,fg73r932,fg73r840,fg73r574,fg73r839],[12,7132392,2971380,384538662,33949938,55787474,656400,119972651592,60000000000,1746,130007272,123684338,83135882,213555850,-83135882,51329771,1486932,3567204]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r835,fg73r836,fg73r447,fg73r932,fg73r933,fg73r934],[4,2377464,495644,990460,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,199275,14861644,13470108,-13474904,2872867,1189068]⟩,⟨[fg73r832,fg73r351,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r888,fg73r935,fg73r936,fg73r447,fg73r905,fg73r937,fg73r574,fg73r938,fg73r939],[4,2377464,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,1580,14861644,13470108,-13474904,2872867,495644,990460,1189068]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r835,fg73r836,fg73r447,fg73r932,fg73r940,fg73r647,fg73r849],[4,2377464,495644,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,1665,14861644,13470108,-13474904,2872867,990460,1189068]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r487,fg73r428,fg73r355,fg73r835,fg73r932,fg73r434,fg73r844,fg73r850,fg73r839,fg73r941,fg73r24],[12,7132392,1486932,2971380,9638480,129853928,188109300,656400,59986325796,13674204,5989,30909976,58258384,98084444,18131907,3567204,30909976,61805564]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r21,fg73r352,fg73r487,fg73r428,fg73r835,fg73r447,fg73r932,fg73r434,fg73r844,fg73r850,fg73r839,fg73r161,fg73r942,fg73r101],[12,7132392,1486932,2971380,139492408,188109300,656400,60000000000,5989,40548456,30909976,89168360,98084444,18131907,3567204,-102382796,30909976,27348408]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r21,fg73r943,fg73r352,fg73r487,fg73r428,fg73r355,fg73r835,fg73r944,fg73r932,fg73r844,fg73r850,fg73r839,fg73r445,fg73r24],[36,21397176,4460796,8914140,333344588,41022612,564327900,1969200,179958977388,41022612,17967,133752540,360235008,294253332,54395721,10701612,85132636,969649936]⟩,⟨[fg73r832,fg73r351,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r487,fg73r428,fg73r355,fg73r835,fg73r944,fg73r932,fg73r844,fg73r850,fg73r839,fg73r945,fg73r24],[12,7132392,1486932,2971380,126155248,13337160,188109300,656400,59986325796,13674204,5989,58258384,147426744,98084444,18131907,3567204,27348408,294839100]⟩,⟨[fg73r832,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r835,fg73r447,fg73r932,fg73r852,fg73r482,fg73r853,fg73r946],[4,495644,990460,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,3767713,13470108,-13474904,-17239108,-2377464,1189068,2872867]⟩,⟨[fg73r832,fg73r834,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r835,fg73r447,fg73r932,fg73r852,fg73r482,fg73r853,fg73r947,fg73r574],[4,990460,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,1390490,13470108,-13474904,-17239108,-2377464,1189068,2872867,495644]⟩,⟨[fg73r832,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r841,fg73r835,fg73r447,fg73r932,fg73r855,fg73r853,fg73r948],[4,495644,990460,46044,40506868,44869428,17833672,218800,40031308576,20000000000,13474904,2377464,1392155,13470108,-13474904,-17239108,1189068,2872867]⟩,⟨[fg73r832,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r888,fg73r949,fg73r935,fg73r447,fg73r905,fg73r434,fg73r950,fg73r939,fg73r574,fg73r938],[6,11560534,52141701,75922743,18131907,328200,60012488460,30000000000,8720888,3566196,8088,8713694,-8720888,14364335,-2875726,1783602,743466,1485690]⟩,⟨[fg73r832,fg73r833,fg73r834,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r917,fg73r841,fg73r835,fg73r447,fg73r932,fg73r434,fg73r951,fg73r853],[6,743466,1485690,11560534,52141701,75922743,18131907,328200,60012488460,30000000000,8720888,690470,3530384,8713694,-8720888,14364335,2875726,1783602]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r185,fg73r351,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r593,fg73r728,fg73r770,fg73r952,fg73r953,fg73r954],[4,5484052,41704244,11355626,1560184,21389836,143827782,11560006,80,39896470272,19950363920,24818040,71351764,26962098,2981108,11551969,304660,11551969]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r432,fg73r352,fg73r353,fg73r647,fg73r508,fg73r354,fg73r496,fg73r431,fg73r593,fg73r732,fg73r770,fg73r952,fg73r953,fg73r955],[6,8226078,62556366,11835228,198402464,34679218,120,37227060,59922945656,29925545880,78240248,50535158,34678418,4471662,20532785,456990,20532785]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r185,fg73r351,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r593,fg73r728,fg73r956,fg73r873,fg73r880,fg73r954],[4,5484052,41704244,11355626,1560184,21389836,143827782,11560006,80,39896470272,19950363920,24818040,71351764,26962098,11551969,2981108,304660,11551969]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r432,fg73r352,fg73r353,fg73r647,fg73r508,fg73r354,fg73r496,fg73r431,fg73r593,fg73r732,fg73r956,fg73r873,fg73r880,fg73r955],[6,8226078,62556366,11835228,198402464,34679218,120,37227060,59922945656,29925545880,78240248,50535158,34678418,20532785,4471662,456990,20532785]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r21,fg73r185,fg73r351,fg73r352,fg73r353,fg73r647,fg73r354,fg73r496,fg73r565,fg73r593,fg73r728,fg73r957,fg73r873,fg73r874,fg73r954],[4,5484052,41704244,11355626,1560184,21389836,143827782,11560006,80,39896470272,19950363920,24818040,71351764,26962098,11551969,2981108,304660,11551969]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r352,fg73r647,fg73r508,fg73r354,fg73r496,fg73r593,fg73r732,fg73r957,fg73r873,fg73r874,fg73r955,fg73r24,fg73r816,fg73r221],[2,2742026,20852122,77693894,40,12409020,19948235136,9975181960,55193858,-7614930,16431463,1490554,152330,16431463,76264116,3945076,30734142]⟩,⟨[fg73r867,fg73r487,fg73r268,fg73r432,fg73r352,fg73r353,fg73r647,fg73r494,fg73r565,fg73r593,fg73r732,fg73r957,fg73r873,fg73r874,fg73r955,fg73r161,fg73r551,fg73r101],[6,8226078,62556366,11835228,198402464,34679218,120,29925545880,37227060,199443398,34678418,57759845,4471662,456990,57759845,78240248,37227060,6386352]⟩,⟨[fg73r867,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r508,fg73r520,fg73r354,fg73r496,fg73r565,fg73r595,fg73r728,fg73r785,fg73r958,fg73r740,fg73r959,fg73r954],[2,13167362,12972527,71913891,5780003,40,3400204,7684760,19948235136,9975181960,9008816,2742026,8782675,9006702,1490554,10227664,152330,2252204]⟩,⟨[fg73r867,fg73r268,fg73r432,fg73r352,fg73r353,fg73r647,fg73r508,fg73r354,fg73r496,fg73r431,fg73r595,fg73r732,fg73r958,fg73r740,fg73r959,fg73r955,fg73r960],[6,62556366,11835228,198402464,34679218,120,37227060,59922945656,29925545880,78240248,8226078,34678418,4471662,3656544,456990,20532785,13776173]⟩,⟨[fg73r867,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r508,fg73r354,fg73r496,fg73r431,fg73r728,fg73r785,fg73r740,fg73r959,fg73r961,fg73r962,fg73r537],[6,62556366,11891133,215741673,17340009,120,37227060,59852649744,29925545880,7944336,17339209,41065570,3656544,456990,4471662,2284950,-8226078]⟩,⟨[fg73r867,fg73r21,fg73r296,fg73r352,fg73r647,fg73r508,fg73r520,fg73r354,fg73r496,fg73r732,fg73r959,fg73r961,fg73r962,fg73r606,fg73r540,fg73r24,fg73r288],[3,49294389,23933820,116540841,60,18613530,31278183,29922352704,14962772940,-17340009,228495,2235831,1142475,-457259,1371013,114396174,52018827]⟩,⟨[fg73r867,fg73r268,fg73r185,fg73r352,fg73r353,fg73r647,fg73r520,fg73r354,fg73r496,fg73r732,fg73r959,fg73r961,fg73r962,fg73r606,fg73r540,fg73r498,fg73r514],[6,50721138,117293448,146560233,86521449,120,11835228,59844705408,29925545880,138362880,456990,4471662,2284950,-914518,2742026,155526693,37227060]⟩]
private theorem fg73k28:WidePrice73.allOkay73 17 fg73c28=true:=by decide +kernel
@[reducible] private noncomputable def fg73c29:List FQ.C:=[⟨[fg73r867,fg73r268,fg73r352,fg73r353,fg73r647,fg73r808,fg73r508,fg73r354,fg73r496,fg73r565,fg73r732,fg73r959,fg73r961,fg73r962,fg73r606,fg73r540,fg73r24,fg73r515],[6,62556366,198402464,34679218,120,11835228,45924617,59844705408,29925545880,11835228,34678418,456990,4471662,2284950,-914518,2742026,90075476,20532785]⟩,⟨[fg73r867,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r494,fg73r565,fg73r732,fg73r959,fg73r961,fg73r962,fg73r606,fg73r540,fg73r161,fg73r551,fg73r101,fg73r331],[3,31278183,51842231,99201232,17339609,60,14962772940,18613530,17339209,228495,2235831,1142475,-457259,1371013,45037738,18613530,3193176,57759845]⟩,⟨[fg73r867,fg73r268,fg73r21,fg73r352,fg73r353,fg73r647,fg73r508,fg73r354,fg73r496,fg73r431,fg73r595,fg73r732,fg73r785,fg73r959,fg73r961,fg73r962,fg73r607],[3,31278183,14615171,99201232,17339609,60,18613530,29926324872,14962772940,3972168,2284767,17339209,20532785,228495,2235831,1142475,1828272]⟩,⟨[fg73r867,fg73r487,fg73r21,fg73r352,fg73r647,fg73r494,fg73r496,fg73r531,fg73r533,fg73r599,fg73r796,fg73r770,fg73r882,fg73r24,fg73r963,fg73r514,fg73r964,fg73r965],[340,466144420,597151864,13207961980,6800,1695599986560,180946640,2968711300,6759691220,3434976220,-635337615,253394180,25896100,12964899720,14403736,2109533400,14403736,2218461360]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r771,fg73r835,fg73r836,fg73r732,fg73r574,fg73r921,fg73r834,fg73r966],[5,19220920,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,6813278,15469047,8392444,1527520,5580459,1537655,5580459]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r771,fg73r835,fg73r836,fg73r732,fg73r924,fg73r925,fg73r967,fg73r966],[5,19220920,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,7363169,15469047,8392444,5580459,1527520,1537655,5580459]⟩,⟨[fg73r821,fg73r351,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r771,fg73r835,fg73r836,fg73r728,fg73r927,fg73r928,fg73r968,fg73r966],[5,19220920,25492405,35077934,63022110,15356765,9226020,50064190664,25000000000,22315841,22321836,12546295,15469047,4196222,1527520,4052939,1537655,5580459]⟩,⟨[fg73r821,fg73r268,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r431,fg73r771,fg73r841,fg73r835,fg73r728,fg73r785,fg73r927,fg73r929,fg73r969,fg73r966],[3,15295443,23393070,37813266,9214059,5535612,30029129160,15000000000,11043195,11046792,11532552,16103286,1735630,3910516,916512,16121361,922593,2761698]⟩,⟨[fg73r821,fg73r351,fg73r21,fg73r352,fg73r487,fg73r428,fg73r355,fg73r970,fg73r863,fg73r935,fg73r795,fg73r791,fg73r971,fg73r972,fg73r574,fg73r973,fg73r798,fg73r24],[18,69195312,95153686,282163950,33213672,89954836767,45163233,56201132,56201132,619608,47621062,108737852,132020106,-27642177,5499072,5535558,22075798,420182852]⟩]
private theorem fg73k29:WidePrice73.allOkay73 17 fg73c29=true:=by decide +kernel
@[reducible] private noncomputable def fg73c30:List FQ.C:=[⟨[fg73r832,fg73r351,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r888,fg73r935,fg73r936,fg73r447,fg73r728,fg73r574,fg73r938,fg73r974,fg73r975,fg73r976],[2,1188732,23022,17380567,25307581,6043969,109400,20015654288,10000000000,6737452,2873093,7430822,6735054,2872867,247822,495230,1684363,594534,1684363]⟩,⟨[fg73r832,fg73r351,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r888,fg73r935,fg73r936,fg73r447,fg73r728,fg73r977,fg73r978,fg73r979,fg73r980,fg73r976],[2,1188732,23022,17380567,25307581,6043969,109400,20015654288,10000000000,6737452,5152274,7430822,6735054,2872867,495230,1189133,247822,594534,1684363]⟩,⟨[fg73r832,fg73r351,fg73r441,fg73r21,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r888,fg73r935,fg73r936,fg73r447,fg73r728,fg73r981,fg73r977,fg73r982,fg73r983,fg73r976],[2,1188732,23022,17380567,25307581,6043969,109400,20015654288,10000000000,6737452,6935811,7430822,6735054,2872867,247822,495230,941311,594534,1684363]⟩,⟨[fg73r832,fg73r21,fg73r984,fg73r352,fg73r353,fg73r487,fg73r354,fg73r355,fg73r888,fg73r949,fg73r935,fg73r447,fg73r728,fg73r938,fg73r981,fg73r977,fg73r985,fg73r986,fg73r976],[2,17403589,23022,25307581,6043969,109400,20015585222,10000000000,6714430,1188732,13870783,6758076,2872867,247757,247822,247473,8619554,594534,1684363]⟩]
private theorem fg73k30:WidePrice73.allOkay73 18 fg73c30=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperP1280x66 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31351801,15676026,-24569925,6043969,6241593,-9546152,-3962559,0,594366,12925190,0,5000000000,-3022041,54700,123911,247615,297267⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k19 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin hg ie her z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 3 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k30 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 3 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k30 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 4 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k30 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie hs lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 5 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k30 3 ζ h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hmin ie hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 6 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie hk rv lmu xmu g0x0 y d0x0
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
   ·exact False.elim (WidePrice73.f9 fg73k8 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 7 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 5 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 1 ie high.w2 d0x1 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 1 ie high.w2 d0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 16 ζ h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 8 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 17 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 18 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x0 y d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 9 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 19 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchP128Cert0x66

section UnitStationaryE32Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE32spreadx65:EvenRules53 32 ⟨500000450,116756135,-187178156,56383545,48054641,-104437587,-59505004,11884430,13734331,53410724,0,5000000000,558776,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 21 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 22 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 23 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay erz d0x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 25 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so re un ut yn hg hw d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d1x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f4 fg73k3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg d0x0 d1x0 d1x5 d4x0
    ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 10 ζ h.q.hc h.q.he.2 h.b0 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 1 h.q.hv.2 hw d2x0 d3x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 14 ζ h.q.hc h.q.he.2 h.b0 h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d5x0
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
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact False.elim (WidePrice73.f9 fg73k8 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 19 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg la high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 21 ζ h.q.hc h.q.hi h.bi un ut ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 22 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 r (64) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 23 ζ h.q.hv.1 h.bi h.pay.pole.1 av yn ie lm la high.w2 d2x0 d2x1 d3x0 d4x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 24 ζ h.q.he.2 h.q.hi h.bi h.so av ay lm high.eq d0x0 d2x0 d2x1 d3x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 25 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn la high.eq d0x0 d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 26 ζ h.q.he.2 h.q.hi h.bi un ut yn high.eq d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 27 ζ h.q.he.1 h.q.hi h.bi h.so h.pay.pole.1 ut ay high.eq d0x0 d2x0 d2x1 d4x1 d4x2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 ay d4x1 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 28 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut lm high.eq d0x0 d2x0 d2x1 d4x1 d5x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 29 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 30 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k13 31 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 0 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f7 fg73k6 1 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 1 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k14 2 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE32Fit65

section UnitStationaryE128Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE128Fit65

section UnitStationaryE256Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE256Fit65

section UnitStationaryA64Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capA64rangex65:Rules53 .a 64 ⟨35266273,2633261,-30632811,7871164,7445842,-6243104,-1569501,0,4774206,50,0,5000000000,-7063509,2291615,333643,0,381933⟩:=by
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 4 ζ h.q.hc h.q.he.1 h.q.hv.2 h.q.hr h.bi h.so h.cz un ezr z0x0 z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 5 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 6 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 re ut erz z0x1 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 27 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 28 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 28 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 28 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 28 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 28 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 7 ζ h.q.hc h.q.he.1 h.q.hv.2 h.q.hr h.bi h.so un ezr z0x0 z0x1 z0x3 z0x4 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 8 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 un ezr z0x0 z0x1 z0x3 z0x4 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 9 ζ h.q.hc h.q.hi h.q.hr h.bi h.pay.pole.1 re ut erz z0x1 z0x3 z0x4 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 z0x0 z0x1 z0x3 z0x4 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 30 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 30 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 30 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 30 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 30 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pole.1 un ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 7 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.so h.cz uk z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 31 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 31 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 31 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 31 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k20 31 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 16 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (8) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut z0x0 z0x2 d0x0 d1x0 d1x1 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (WidePrice73.f5 fg73k4 5 z0x0 d1x1 d2x0 d3x0 ve)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv z0x0 z0x2 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 19 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so un ut ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k15 20 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 7 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 1 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 8 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 2 ζ h.q.hv.2 h.bi h.so h.cz un ut uv cm ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 3 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.hv.1 h.q.hs re ie hk d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 4 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut hs g0x0 wax0 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut av cm hk rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 13 ζ h.q.he.2 h.bi h.so h.cz re un ut ie hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (1) with d4x0|d4x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.hv.1 h.q.hs re ie hk d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 14 ζ h.q.hi h.q.hr h.bi h.cz re un ut hs y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 15 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 16 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 17 ζ h.q.he.2 h.bi h.so h.cz re un ut cm ie hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 18 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 20 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (44) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut hg la high.eq wax0 wax2 d1x0 d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 9 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 7 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 10 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f5 fg73k4 6 h.q.ha hg high.eq d1x1 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 23 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·exact False.elim (WidePrice73.f4 fg73k3 1 h.q.he.2 h.bi d0x0 d1x1 d2x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 14 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya hg lm high.eq wax0 wax1 wax2 d0x0 d1x1 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 14 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya hg lm high.eq wax0 wax1 wax2 d0x0 d1x1 d2x0 d3x0
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x4 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f7 fg73k6 5 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 25 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 11 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2)
     ·exact False.elim (WidePrice73.f6 fg73k5 12 ie high.w2 d0x0 d0x1 d1x1)
     ·exact False.elim (WidePrice73.f6 fg73k5 12 ie high.w2 d0x0 d0x1 d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 28 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 29 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 30 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryA64Fit65

section UnitStationaryE64Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capE64spreadx65:EvenRules53 64 ⟨500000450,425886913,-499999900,209661696,157816877,-115074121,-210776955,7301185,54075937,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k11 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so un ut yn erz kz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 9 ζ h.q.hc h.q.hv.1 h.q.hr h.b0 h.so re un ut yn hg d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 10 ζ h.q.hc h.q.he.2 h.b0 h.so re un ut yn hg hw d1x0 d3x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg hw d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut yn hg hw d1x0 d3x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn hg d1x0 d1x2 d2x0
    ·exact False.elim (WidePrice73.f5 fg73k4 7 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn hg ie d1x0 d2x0 d3x0 d3x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d2x0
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
   ·rcases step53 w (77) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k8 9 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d1x0 d3x0 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f9 fg73k8 10 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d3x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 19 ζ h.q.he.2 h.q.ha h.bi un ut yn cm hg high.eq d0x0 d2x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 20 ζ h.q.he.1 h.q.hi h.b0 h.so un ut yn cm hg d0x0 d2x0 d3x0
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 21 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so un ay cm hg high.eq d1x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact False.elim (WidePrice73.f8 fg73k7 13 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d1x0 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 22 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn la high.eq d1x0 d4x0 d4x1
      ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d4x0)
      ·exact False.elim (WidePrice73.f8 fg73k7 12 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d4x0)
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k8 11 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d1x0 d3x1 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 23 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay cm hg high.eq d1x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 24 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay cm hg high.eq d1x0 d3x2
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·rcases step53 r (42) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 7 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d3x1 d7x0)
         ·exact False.elim (WidePrice73.f5 fg73k4 8 high.eq d1x0 d2x0 d5x0 d6x0 d7x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 26 ζ h.q.hc h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 27 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn hg lm high.eq d0x0 d3x2 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 28 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 1 d3x0 d4x0)
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 14 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0)
       ·rcases step53 r (43) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d5x0 d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 8 h.q.he.2 h.q.hi high.eq d0x0 d2x0 d3x2 d4x0 d6x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases step53 a (2) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 ay d4x1 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f6 fg73k5 13 h.q.he.2 hg lm d0x0 d3x1 d4x1 d8x0)
          ·exact False.elim (WidePrice73.f4 fg73k3 2 h.q.hi d0x0 d3x1 d5x0 d8x0)
        ·exact False.elim (WidePrice73.f6 fg73k5 14 h.q.he.2 hg lm d0x0 d3x1 d5x0 d6x0)
       ·rcases step53 p (154) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f10 fg73k9 17 h.q.he.2 ay high.eq d0x0 d1x0 d2x0 d3x1 d4x3 d5x0 d6x0 d7x0)
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 9 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d8x0)
          ·rcases step53 r (45) with d9x0|d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 12 h.q.he.2 high.eq d0x0 d2x0 d3x1 d4x3 d5x0 d6x0 d8x0 d10x0)
            ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.he.2 hg high.eq high.w5 d0x0 d3x1 d9x0 d10x0)
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f2 fg73k1 4 h.q.he.2 d9x0 d10x0)
            ·rcases step53 a (7) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k16 31 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d12x0|d12x0
              ·exact False.elim (WidePrice73.f2 fg73k1 5 ay d11x0 d12x0)
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (WidePrice73.f3 fg73k2 0 h.q.hi d0x0 d3x1 d13x0)
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 0 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d12x0 d13x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f3 fg73k2 0 h.q.hi d0x0 d3x1 d8x0)
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f7 fg73k6 9 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d9x0)
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 p (156) with d11x0|d11x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·exact False.elim (WidePrice73.f9 fg73k8 13 h.q.he.2 high.eq d0x0 d2x0 d3x1 d4x3 d5x0 d9x0 d11x0 d12x0)
              ·exact False.elim (WidePrice73.f7 fg73k6 10 h.q.he.2 hg high.eq high.w5 d0x0 d3x1 d10x0 d12x0)
             ·rcases step53 w (87) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d5x0 d7x0 d9x0 d12x0
              ·exact False.elim (WidePrice73.f6 fg73k5 15 h.q.he.2 high.w5 d0x0 d2x0 d3x1 d10x0 d12x0)
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exact False.elim (WidePrice73.f2 fg73k1 4 h.q.he.2 d10x0 d11x0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d8x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 4 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d9x0 d12x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 11 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (WidePrice73.f6 fg73k5 16 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·exact False.elim (WidePrice73.f10 fg73k9 18 h.q.he.1 h.q.hv.1 ay ie high.eq high.w5 d2x0 d3x3 d4x0 d5x0 d6x0)
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 11 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (WidePrice73.f6 fg73k5 16 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 6 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d4x0 d6x0 d7x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 12 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
        ·rcases step53 k (52) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 13 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d7x0)
         ·rcases step53 w (88) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 7 ζ h.q.hc h.bi h.pay.pole.1 un hg d0x0 d1x0 d3x2 d4x0 d5x0 d6x0 d8x0
          ·exact False.elim (WidePrice73.f6 fg73k5 17 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d2x0 d5x0 d8x0)
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0)
        ·rcases step53 w (88) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d2x0 d5x0 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f8 fg73k7 16 h.q.hv.1 ay ie high.eq high.w5 d2x0 d5x0 d7x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 9 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d2x0 d3x2 d6x0 d8x0 d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 11 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d10x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 11 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (WidePrice73.f6 fg73k5 16 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·exact False.elim (WidePrice73.f10 fg73k9 18 h.q.he.1 h.q.hv.1 ay ie high.eq high.w5 d2x0 d3x3 d4x0 d5x0 d6x0)
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 11 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (WidePrice73.f6 fg73k5 16 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 6 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d4x0 d6x0 d7x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 12 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
        ·rcases step53 k (52) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f7 fg73k6 13 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d7x0)
         ·rcases step53 w (88) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 7 ζ h.q.hc h.bi h.pay.pole.1 un hg d0x0 d1x0 d3x2 d4x0 d5x0 d6x0 d8x0
          ·exact False.elim (WidePrice73.f6 fg73k5 17 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d2x0 d5x0 d8x0)
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0)
        ·rcases step53 w (88) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d2x0 d5x0 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f8 fg73k7 16 h.q.hv.1 ay ie high.eq high.w5 d2x0 d5x0 d7x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 9 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d2x0 d3x2 d6x0 d8x0 d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 11 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d10x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 12 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 w (256) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 13 ζ h.q.hi h.b0 h.so un ut yn lm la high.eq d0x0 d2x0 d2x1 d3x0
     ·rcases step53 k (128) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 14 ζ h.q.he.2 h.b0 h.so un ut ay lm high.eq d0x0 d2x0 d2x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 15 ζ h.q.he.2 h.q.hi h.bi un ut ay lm high.eq high.w5 d0x0 d2x0 d2x1 d4x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 16 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 17 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn cm hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 19 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 20 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k17 21 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn cm high.eq high.w2 d0x0 d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE64Fit65
end
section
section UnitBranchE32Cert3x66
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE32Cert3x66

section UnitBranchF64Cert0x66
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planF64gapx66:Rules53 .f 64 ⟨67687430,28840483,-38132058,5780003,25033018,-10426111,-11559606,-6204510,1371013,50,0,5000000000,-5265997,20,745277,0,76165⟩:=by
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
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k22 31 ζ h.q.hc h.q.hs h.bi h.so h.cz h.oddLimit re un ut erz t0 l0 y0 d0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ya kz l0 y0 d0x0 d0x1 d0x5 ve vr vw
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.oddLimit un ut ya erz t0 y0 d0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya t0 y0 d0x0 d0x1 d0x5 ve vr vw
  ·have tf:4*(k-r+w)≤ -64:=by omega
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut ez kz kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 15 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 16 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 17 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv cm hg ef hw z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 18 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya cm hg ef her hw z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 20 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 21 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 23 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hg hs wax0 wax1 wax3 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (9) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 21 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hk wax0 d0x0 d2x0)
      ·rcases step53 w (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 25 ζ h.q.hc h.q.he.2 h.bi h.cz h.oddLimit un ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 19 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.limit h.oddLimit un ut ya hk g0x0 wax1 wax3 d1x0 d3x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 26 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ya hg hk wax0 wax1 wax3 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 20 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut hk g0x0 wax0 wax2 d0x0 d1x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut hk g0x0 wax0 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 22 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.limit h.oddLimit un ut ya hk g0x0 wax0 wax2 d0x0 d2x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya hk g0x0 wax0 wax2 d0x0 d0x1 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 27 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit re un ut ya cm hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 28 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 29 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv hs rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 30 ζ h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut hk y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k28 31 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut hk y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 0 ζ h.q.he.2 h.bi h.so h.cz h.limit h.oddLimit un ut ya hk y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 1 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x1 d3x5 vr
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 2 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 24 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz av ya lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f7 fg73k6 7 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 30 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x0 d2x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 22 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 15 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d4x0)
        ·rcases step53 a (2) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f5 fg73k4 12 h.q.he.1 high.eq g0x0 d1x1 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x3 d2x0 d3x0 d5x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 16 h.q.he.1 h.q.hv.1 hg ie lm d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
       ·rcases step53 r (44) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 12 h.q.hv.1 h.q.hv.2 ya hg ie lm d2x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 1 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 15 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d4x0)
        ·rcases step53 a (2) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f5 fg73k4 12 h.q.he.1 high.eq g0x0 d1x1 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x3 d2x0 d3x0 d5x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 16 h.q.he.1 h.q.hv.1 hg ie lm d1x1 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
       ·rcases step53 r (44) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k6 12 h.q.hv.1 h.q.hv.2 ya hg ie lm d2x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 1 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 6 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya cm high.eq high.w2 high.w5 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchF64Cert0x66

section UnitStationaryF64Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryF64Fit65

section UnitStationaryA128Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capA128highx65 {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨31351801,15676026,-24569925,6142706,6142856,-5098531,-1124719,0,3844184,50,0,5000000000,-5834925,1845204,305504,0,307531⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k18 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut ezr kz z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so un ut hmin ezr kz z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exact False.elim (WidePrice73.f5 fg73k4 13 h.q.hv.1 ez kwz d1x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut hmin z0x0 z0x2 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 22 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin z0x0 z0x2 d0x0 d2x0 d2x3 d2x5 ve
   ·rcases splitMultiple53 hwke (by decide) (0) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut hmin z0x0 z0x2 d0x0 d0x1 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact False.elim (WidePrice73.f4 fg73k3 3 d0x1 d1x0 d2x0 ve)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv hmin z0x0 z0x2 d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 25 ζ h.q.hc h.q.hL h.q.hi h.bi un ut uv hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k21 26 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k23 31 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k24 0 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k24 1 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hmin hk g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k24 2 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 hmin ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 19 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hmin hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f2 fg73k1 6 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 20 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut hmin hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 21 ζ h.q.hi h.q.hs h.bi h.cz un ut ue cm hmin hk y d0x0 d1x0 d1x1 d2x0 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 2 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 22 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 cm hmin ie hk y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 23 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut cm hmin hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f9 fg73k8 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz uv av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d1x0
     ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 31 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 31 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k24 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k24 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 0 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 1 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av cm hmin la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 2 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryA128Fit65
end
