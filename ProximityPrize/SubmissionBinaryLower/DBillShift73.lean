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
private noncomputable def fg73r0:FQ.R:=.le (.v 0) (.k 128)
private noncomputable def fg73r1:FQ.R:=.le (.mul (4) (.v 1)) (.v 0)
private noncomputable def fg73r2:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def fg73r3:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r4:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r5:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r6:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r7:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fg73r8:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r9:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r11:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 2)) (.k 0)
private noncomputable def fg73r12:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r13:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r15:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r17:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-3) (.k 128))
private noncomputable def fg73r20:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r22:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r23:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r25:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (0) (.k 128))
private noncomputable def fg73r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (1) (.k 128))
private noncomputable def fg73r27:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r28:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (4) (.k 128))
private noncomputable def fg73r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (5) (.k 128))
private noncomputable def fg73r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.k 128))
private noncomputable def fg73r31:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r32:FQ.R:=.le (.mul (4) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r33:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r34:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r35:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r36:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r37:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r38:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r39:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r40:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r41:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.mul (4) (.v 0)))
private noncomputable def fg73r42:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 2)) (.v 1)) (.k 1)) (.v 4)) (.v 5)) (.k 0)
private noncomputable def fg73r43:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r44:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r45:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r46:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 2)
private noncomputable def fg73r47:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r48:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.k 0)
private noncomputable def fg73r49:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 0)))
private noncomputable def fg73r50:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 3)
private noncomputable def fg73r51:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r52:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r53:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 0)
private noncomputable def fg73r54:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r55:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r56:FQ.R:=.le (.v 5) (.k 83)
private noncomputable def fg73r57:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 6))) (.mul (5) (.k 128))
private noncomputable def fg73r59:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r60:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r61:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r62:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r63:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r64:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r65:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r67:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 128)
private noncomputable def fg73r69:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r70:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def fg73r71:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r72:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r73:FQ.R:=.le (.v 2) (.k 140)
private noncomputable def fg73r74:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r75:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r76:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r77:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r78:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r79:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r81:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r82:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r83:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r84:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r85:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r86:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r87:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r88:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r89:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r90:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r92:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 6))
private noncomputable def fg73r93:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.k 0)
private noncomputable def fg73r94:FQ.R:=.le (.sub (.v 3) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r95:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 7)))
private noncomputable def fg73r96:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 6)
private noncomputable def fg73r97:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fg73r98:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 1))
private noncomputable def fg73r99:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 7))) (.v 3))
private noncomputable def fg73r100:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 3)
private noncomputable def fg73r101:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 0))
private noncomputable def fg73r102:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fg73r103:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 6)
private noncomputable def fg73r104:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 8)) (.v 3)) (.v 1))
private noncomputable def fg73r105:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fg73r106:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r107:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 1) (.v 6))
private noncomputable def fg73r108:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fg73r109:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r110:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r111:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 2))
private noncomputable def fg73r112:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r113:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 2)
private noncomputable def fg73r114:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 8)) (.v 4)) (.sub (.add (.mul (3) (.v 8)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r115:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r116:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r117:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29184) (.sub (.v 0) (.v 1))) (.mul (29184) (.v 1))) (.mul (-78720) (.v 2))) (.mul (18816) (.v 3))) (.mul (20544) (.sub (.v 4) (.v 5)))) (.mul (-39360) (.v 6))) (.mul (-10368) (.sub (.v 7) (.v 5)))) (.mul (856) (.v 8))) (.mul (80609280) (.v 9))) (.mul (1185) (.v 10))) (.mul (384) (.v 11))) (.mul (661) (.v 12))) (.k 0)
private noncomputable def fg73r118:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r119:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r120:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r121:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r122:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r123:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r124:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r125:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r126:FQ.R:=.le (.mul (0) (.k 128)) (.v 12)
private noncomputable def fg73r127:FQ.R:=.le (.neg (.k 128)) (.v 10)
private noncomputable def fg73r128:FQ.R:=.le (.mul (-4) (.k 128)) (.v 11)
private noncomputable def fg73r129:FQ.R:=.le (.mul (-3) (.k 128)) (.v 12)
private noncomputable def fg73r130:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r131:FQ.R:=.le (.mul (-8) (.k 128)) (.v 11)
private noncomputable def fg73r132:FQ.R:=.le (.mul (-6) (.k 128)) (.v 12)
private noncomputable def fg73r133:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r134:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r135:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r136:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r137:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r138:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r139:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r140:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r141:FQ.R:=.le (.mul (-12) (.k 128)) (.v 11)
private noncomputable def fg73r142:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r143:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r144:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r145:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r146:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def fg73r147:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def fg73r148:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r149:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r150:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r151:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-3) (.k 128))
private noncomputable def fg73r152:FQ.R:=.le (.mul (-4) (.k 128)) (.v 12)
private noncomputable def fg73r153:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r154:FQ.R:=.le (.v 13) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r155:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul (2) (.v 7)))
private noncomputable def fg73r156:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r157:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29184) (.sub (.v 0) (.v 1))) (.mul (29184) (.v 1))) (.mul (-78720) (.v 2))) (.mul (18816) (.v 3))) (.mul (20544) (.sub (.v 4) (.v 5)))) (.mul (-39360) (.v 6))) (.mul (-10368) (.sub (.v 7) (.v 5)))) (.mul (856) (.v 8))) (.mul (78720) (.v 6))) (.mul (80609280) (.v 9))) (.mul (-12162) (.v 10))) (.mul (1185) (.v 11))) (.mul (384) (.v 12))) (.mul (661) (.v 13))) (.k 0)
private noncomputable def fg73r158:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r159:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r160:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r161:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r162:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fg73r163:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r164:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r165:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def fg73r166:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r167:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def fg73r168:FQ.R:=.le (.mul (-12) (.k 128)) (.v 12)
private noncomputable def fg73r169:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 8)
private noncomputable def fg73r170:FQ.R:=.le (.mul (2) (.add (.k 70) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r171:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def fg73r172:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r173:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r174:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 12)
private noncomputable def fg73r175:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r176:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r177:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r178:FQ.R:=.eq (.v 10) (.mul (2) (.k 128))
private noncomputable def fg73r179:FQ.R:=.eq (.v 10) (.mul (3) (.k 128))
private noncomputable def fg73r180:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r181:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r182:FQ.R:=.le (.mul (4) (.k 128)) (.v 10)
private noncomputable def fg73r183:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r184:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r185:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r186:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r187:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r188:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r189:FQ.R:=.le (.mul (6) (.k 128)) (.v 13)
private noncomputable def fg73r190:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r191:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r192:FQ.R:=.le (.mul (9) (.k 128)) (.v 12)
private noncomputable def fg73r193:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r194:FQ.R:=.le (.mul (0) (.k 128)) (.v 13)
private noncomputable def fg73r195:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r196:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r197:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r198:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fg73r199:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r200:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r201:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 4)
private noncomputable def fg73r202:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 70))
private noncomputable def fg73r203:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r204:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r205:FQ.R:=.le (.v 14) (.k 128)
private noncomputable def fg73r206:FQ.R:=.le (.mul (-5) (.k 128)) (.v 12)
private noncomputable def fg73r207:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fg73r208:FQ.R:=.le (.sub (.v 14) (.k 128)) (.v 11)
private noncomputable def fg73r209:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r210:FQ.R:=.le (.mul (4) (.v 10)) (.v 11)
private noncomputable def fg73r211:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r212:FQ.R:=.le (.v 14) (.mul (2) (.k 128))
private noncomputable def fg73r213:FQ.R:=.le (.v 14) (.mul (3) (.k 128))
private noncomputable def fg73r214:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r215:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def fg73r216:FQ.R:=.le (.mul (-9) (.k 128)) (.v 12)
private noncomputable def fg73r217:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fg73r218:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r219:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def fg73r220:FQ.R:=.le (.mul (-3) (.k 128)) (.v 13)
private noncomputable def fg73r221:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r222:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r223:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fg73r224:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fg73r225:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fg73r226:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r228:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r229:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fg73r230:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r231:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r232:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fg73r233:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r234:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fg73r236:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r237:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r238:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r239:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fg73r240:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r241:FQ.R:=.le (.mul (-8) (.k 128)) (.v 12)
private noncomputable def fg73r242:FQ.R:=.le (.add (.k 138) (.k 1)) (.v 3)
private noncomputable def fg73r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 128))
private noncomputable def fg73r244:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r245:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r246:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r247:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r248:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r249:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r250:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r251:FQ.R:=.le (.v 15) (.k 128)
private noncomputable def fg73r252:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r253:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fg73r254:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r255:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fg73r256:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r257:FQ.R:=.le (.v 15) (.mul (2) (.k 128))
private noncomputable def fg73r258:FQ.R:=.le (.v 15) (.mul (3) (.k 128))
private noncomputable def fg73r259:FQ.R:=.le (.v 14) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def fg73r260:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def fg73r261:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 11)
private noncomputable def fg73r262:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 14))) (.v 13)
private noncomputable def fg73r263:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 15))) (.v 12)
private noncomputable def fg73r264:FQ.R:=.le (.mul (2) (.k 128)) (.v 10)
private noncomputable def fg73r265:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fg73r266:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r267:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fg73r268:FQ.R:=.le (.v 3) (.k 138)
private noncomputable def fg73r269:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fg73r270:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r271:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r272:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 11)
private noncomputable def fg73r273:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r274:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 16))) (.v 12)
private noncomputable def fg73r275:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r276:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 14))) (.v 12)
private noncomputable def fg73r277:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 16))) (.v 13)
private noncomputable def fg73r278:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 12)
private noncomputable def fg73r279:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r280:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 13)
private noncomputable def fg73r281:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r282:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1,fg73r2],[1,1,4]⟩,⟨[fg73r3,fg73r4,fg73r5],[1,4,1]⟩,⟨[fg73r3,fg73r6,fg73r4],[1,1,4]⟩,⟨[fg73r3,fg73r4,fg73r6],[1,4,1]⟩,⟨[fg73r3,fg73r4,fg73r7],[1,4,1]⟩,⟨[fg73r3,fg73r5,fg73r4],[1,1,4]⟩,⟨[fg73r8,fg73r9,fg73r10],[1,1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 2 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r11,fg73r12],[4,-1]⟩,⟨[fg73r11,fg73r13],[4,1]⟩,⟨[fg73r11,fg73r14],[-4,1]⟩,⟨[fg73r11,fg73r15],[-4,1]⟩,⟨[fg73r12,fg73r13],[1,1]⟩,⟨[fg73r14,fg73r12],[1,-1]⟩,⟨[fg73r12,fg73r15],[-1,1]⟩,⟨[fg73r11,fg73r16],[4,-1]⟩,⟨[fg73r12,fg73r16],[1,-1]⟩,⟨[fg73r14,fg73r16],[1,-1]⟩,⟨[fg73r15,fg73r16],[1,-1]⟩,⟨[fg73r11,fg73r17],[4,1]⟩,⟨[fg73r12,fg73r17],[1,1]⟩,⟨[fg73r14,fg73r17],[1,1]⟩,⟨[fg73r15,fg73r17],[1,1]⟩,⟨[fg73r11,fg73r18],[-4,1]⟩,⟨[fg73r12,fg73r18],[-1,1]⟩,⟨[fg73r18,fg73r13],[1,1]⟩,⟨[fg73r11,fg73r19],[-4,1]⟩,⟨[fg73r12,fg73r19],[-1,1]⟩,⟨[fg73r13,fg73r19],[1,1]⟩,⟨[fg73r14,fg73r19],[-1,1]⟩,⟨[fg73r14,fg73r15],[-1,1]⟩,⟨[fg73r20,fg73r18],[1,1]⟩,⟨[fg73r21,fg73r16],[1,-1]⟩,⟨[fg73r21,fg73r17],[1,1]⟩,⟨[fg73r12,fg73r21],[-1,1]⟩,⟨[fg73r22,fg73r13],[1,1]⟩,⟨[fg73r21,fg73r13],[1,1]⟩,⟨[fg73r16,fg73r17],[1,1]⟩,⟨[fg73r22,fg73r17],[1,1]⟩,⟨[fg73r17,fg73r16],[1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 3 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r17,fg73r21],[1,1]⟩,⟨[fg73r17,fg73r22],[1,1]⟩,⟨[fg73r21,fg73r23],[1,1]⟩,⟨[fg73r22,fg73r23],[1,1]⟩,⟨[fg73r16,fg73r23],[1,1]⟩,⟨[fg73r21,fg73r24],[1,1]⟩,⟨[fg73r22,fg73r24],[1,1]⟩,⟨[fg73r16,fg73r24],[1,1]⟩,⟨[fg73r25,fg73r16],[1,-1]⟩,⟨[fg73r26,fg73r16],[1,-1]⟩,⟨[fg73r16,fg73r27],[1,-1]⟩,⟨[fg73r16,fg73r28],[1,-1]⟩,⟨[fg73r16,fg73r29],[1,-1]⟩,⟨[fg73r16,fg73r30],[1,-1]⟩,⟨[fg73r31,fg73r27],[1,-1]⟩,⟨[fg73r25,fg73r27],[1,-1]⟩,⟨[fg73r26,fg73r27],[1,-1]⟩,⟨[fg73r27,fg73r28],[1,-1]⟩,⟨[fg73r27,fg73r29],[1,-1]⟩,⟨[fg73r27,fg73r30],[1,-1]⟩,⟨[fg73r27,fg73r24],[1,1]⟩,⟨[fg73r27,fg73r32],[1,1]⟩,⟨[fg73r25,fg73r28],[1,-1]⟩,⟨[fg73r26,fg73r28],[1,-1]⟩,⟨[fg73r28,fg73r29],[1,-1]⟩,⟨[fg73r28,fg73r30],[1,-1]⟩,⟨[fg73r28,fg73r24],[1,1]⟩,⟨[fg73r25,fg73r29],[1,-1]⟩,⟨[fg73r26,fg73r29],[1,-1]⟩,⟨[fg73r29,fg73r30],[1,-1]⟩,⟨[fg73r29,fg73r24],[1,1]⟩,⟨[fg73r25,fg73r30],[1,-1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r26,fg73r30],[1,-1]⟩,⟨[fg73r30,fg73r24],[1,1]⟩,⟨[fg73r25,fg73r24],[1,1]⟩,⟨[fg73r26,fg73r24],[1,1]⟩,⟨[fg73r25,fg73r33],[1,1]⟩,⟨[fg73r26,fg73r33],[1,1]⟩,⟨[fg73r16,fg73r33],[1,1]⟩,⟨[fg73r27,fg73r33],[1,1]⟩,⟨[fg73r28,fg73r33],[1,1]⟩,⟨[fg73r29,fg73r33],[1,1]⟩,⟨[fg73r30,fg73r33],[1,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 3 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r34,fg73r35,fg73r36,fg73r37,fg73r38,fg73r39],[1,1,1,2,-3,1]⟩,⟨[fg73r40,fg73r41,fg73r42,fg73r43,fg73r38],[-5,1,1,1,1]⟩,⟨[fg73r44,fg73r39,fg73r45,fg73r46,fg73r47],[1,-5,1,1,1]⟩,⟨[fg73r40,fg73r48,fg73r49,fg73r50,fg73r39],[-5,1,1,1,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r51,fg73r52,fg73r53,fg73r54,fg73r55,fg73r56,fg73r57,fg73r58],[12,4,12,4,28,12,4,-1]⟩]
private theorem fg73k5:WidePrice73.allOkay73 7 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r59,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r34,fg73r65,fg73r66],[2,4,1,1,1,2,51,43,-1]⟩,⟨[fg73r59,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r34,fg73r65,fg73r67],[2,4,1,1,1,2,51,43,1]⟩,⟨[fg73r34,fg73r68,fg73r69,fg73r61,fg73r70,fg73r71,fg73r72,fg73r73,fg73r74],[14,1,2,6,6,2,6,10,12]⟩,⟨[fg73r75,fg73r76,fg73r77,fg73r78,fg73r61,fg73r79,fg73r55,fg73r80,fg73r81],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r34,fg73r52,fg73r82,fg73r83,fg73r61,fg73r84,fg73r85,fg73r86,fg73r74],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r87,fg73r88,fg73r78,fg73r61,fg73r55,fg73r89,fg73r90,fg73r81,fg73r91],[20,-4,24,56,4,8,8,8,-1]⟩,⟨[fg73r34,fg73r88,fg73r92,fg73r93,fg73r94,fg73r95,fg73r96],[3,2,1,2,1,1,3]⟩,⟨[fg73r34,fg73r48,fg73r97,fg73r98,fg73r99,fg73r100,fg73r101],[3,2,1,2,1,3,1]⟩,⟨[fg73r34,fg73r88,fg73r92,fg73r96,fg73r93,fg73r95,fg73r94],[3,2,1,3,2,1,1]⟩]
private theorem fg73k6:WidePrice73.allOkay73 8 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r27,fg73r102,fg73r77,fg73r103,fg73r90,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108],[1,6,14,6,2,-6,12,2,6,16]⟩,⟨[fg73r109,fg73r110,fg73r111,fg73r112,fg73r113,fg73r61,fg73r114,fg73r115,fg73r52,fg73r116],[2,-2,2,4,2,2,2,4,8,1]⟩]
private theorem fg73k7:WidePrice73.allOkay73 9 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r117,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r71,fg73r123,fg73r124,fg73r125],[1,-18816,29184,10176,856,80609280,10176,1185,384,661]⟩,⟨[fg73r117,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r71,fg73r123,fg73r124,fg73r126],[1,-18816,29184,10176,856,80609280,10176,1185,384,661]⟩,⟨[fg73r117,fg73r120,fg73r121,fg73r119,fg73r122,fg73r71,fg73r127,fg73r128,fg73r129,fg73r130],[1,10176,856,29184,80609280,10176,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r120,fg73r121,fg73r119,fg73r122,fg73r71,fg73r127,fg73r128,fg73r126,fg73r130],[1,10176,856,29184,80609280,10176,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r71,fg73r121,fg73r119,fg73r120,fg73r127,fg73r131,fg73r132,fg73r133,fg73r134],[1,10176,856,29184,10176,1185,384,661,80609280,-4704]⟩,⟨[fg73r117,fg73r119,fg73r135,fg73r121,fg73r136,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r134],[1,29184,10176,856,20352,80604192,5088,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r138,fg73r139,fg73r140,fg73r34,fg73r121,fg73r119,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r134],[1,10176,10176,10176,20352,856,29184,80604192,5088,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r135,fg73r119,fg73r121,fg73r136,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r134],[1,10176,29184,856,20352,80604192,5088,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r140,fg73r138,fg73r119,fg73r121,fg73r34,fg73r139,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r134],[1,10176,10176,29184,856,20352,10176,80604192,5088,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r120,fg73r119,fg73r121,fg73r122,fg73r71,fg73r127,fg73r131,fg73r132,fg73r134],[1,10176,29184,856,80609280,10176,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r119,fg73r136,fg73r121,fg73r135,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r134],[1,29184,20352,856,10176,80604192,5088,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r119,fg73r138,fg73r34,fg73r121,fg73r140,fg73r139,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r134],[1,29184,10176,20352,856,10176,10176,80604192,5088,1185,384,661,-4704]⟩,⟨[fg73r117,fg73r71,fg73r121,fg73r119,fg73r120,fg73r127,fg73r141,fg73r132,fg73r133,fg73r142],[1,10176,856,29184,10176,1185,384,661,80609280,4704]⟩,⟨[fg73r117,fg73r119,fg73r135,fg73r121,fg73r136,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r142],[1,29184,10176,856,20352,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r117,fg73r138,fg73r139,fg73r140,fg73r34,fg73r121,fg73r119,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r142],[1,10176,10176,10176,20352,856,29184,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r117,fg73r135,fg73r119,fg73r121,fg73r136,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r142],[1,10176,29184,856,20352,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r117,fg73r140,fg73r138,fg73r119,fg73r121,fg73r34,fg73r139,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r142],[1,10176,10176,29184,856,20352,10176,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r117,fg73r120,fg73r119,fg73r121,fg73r122,fg73r71,fg73r127,fg73r141,fg73r132,fg73r142],[1,10176,29184,856,80609280,10176,1185,384,661,4704]⟩,⟨[fg73r117,fg73r119,fg73r136,fg73r121,fg73r135,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r142],[1,29184,20352,856,10176,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r117,fg73r119,fg73r138,fg73r34,fg73r121,fg73r140,fg73r139,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r142],[1,29184,10176,20352,856,10176,10176,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r117,fg73r138,fg73r143,fg73r144,fg73r121,fg73r34,fg73r145,fg73r122,fg73r137,fg73r127,fg73r146,fg73r147,fg73r148],[1,20352,10176,19008,856,10176,29184,80604192,5088,1185,384,661,3984]⟩,⟨[fg73r117,fg73r138,fg73r143,fg73r144,fg73r121,fg73r34,fg73r145,fg73r122,fg73r137,fg73r127,fg73r146,fg73r126,fg73r148],[1,20352,10176,19008,856,10176,29184,80604192,5088,1185,384,661,3984]⟩,⟨[fg73r117,fg73r138,fg73r144,fg73r121,fg73r34,fg73r145,fg73r122,fg73r137,fg73r143,fg73r127,fg73r146,fg73r149,fg73r150],[1,20352,19008,856,10176,29184,80604192,5088,10176,1185,384,661,3323]⟩,⟨[fg73r117,fg73r138,fg73r143,fg73r144,fg73r121,fg73r34,fg73r145,fg73r122,fg73r137,fg73r127,fg73r146,fg73r149,fg73r151],[1,20352,10176,19008,856,10176,29184,80604192,5088,1185,384,661,3323]⟩,⟨[fg73r117,fg73r138,fg73r143,fg73r144,fg73r121,fg73r34,fg73r145,fg73r122,fg73r137,fg73r127,fg73r146,fg73r152,fg73r153],[1,20352,10176,19008,856,10176,29184,80604192,5088,1185,384,661,3984]⟩]
private theorem fg73k8:WidePrice73.allOkay73 13 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r117,fg73r154,fg73r135,fg73r144,fg73r121,fg73r155,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r136,fg73r134],[1,29184,10176,29184,856,29184,80604192,5088,1185,384,661,78720,-12000]⟩,⟨[fg73r117,fg73r34,fg73r138,fg73r140,fg73r139,fg73r121,fg73r155,fg73r122,fg73r137,fg73r127,fg73r131,fg73r132,fg73r156,fg73r134],[1,107904,39360,68544,39360,856,29184,80604192,5088,1185,384,661,29184,-12000]⟩,⟨[fg73r117,fg73r154,fg73r135,fg73r144,fg73r121,fg73r155,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r136,fg73r142],[1,29184,10176,29184,856,29184,80604192,5088,1185,384,661,78720,12000]⟩,⟨[fg73r117,fg73r34,fg73r138,fg73r140,fg73r139,fg73r121,fg73r155,fg73r122,fg73r137,fg73r127,fg73r141,fg73r132,fg73r156,fg73r142],[1,107904,39360,68544,39360,856,29184,80604192,5088,1185,384,661,29184,12000]⟩,⟨[fg73r157,fg73r34,fg73r158,fg73r159,fg73r160,fg73r161,fg73r121,fg73r52,fg73r144,fg73r122,fg73r137,fg73r162,fg73r163,fg73r164,fg73r165],[1,52964,13292,66256,19836,3116,856,3116,26896,80604192,5088,1185,384,661,14422]⟩,⟨[fg73r157,fg73r161,fg73r166,fg73r159,fg73r34,fg73r139,fg73r121,fg73r52,fg73r158,fg73r122,fg73r137,fg73r162,fg73r163,fg73r167,fg73r165],[1,9728,992,39360,19904,448,856,9728,19904,80604192,5088,1185,384,661,27646]⟩,⟨[fg73r157,fg73r161,fg73r130,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r158,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r165],[1,9728,160,448,19904,856,9728,39360,19904,80604192,5088,1185,384,661,27646]⟩,⟨[fg73r157,fg73r169,fg73r130,fg73r159,fg73r170,fg73r171,fg73r52,fg73r34,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r161,fg73r61],[1,856,160,39808,19904,11306,9728,39808,80604192,5088,1185,384,661,9728,19456]⟩,⟨[fg73r157,fg73r161,fg73r159,fg73r121,fg73r172,fg73r173,fg73r52,fg73r61,fg73r34,fg73r122,fg73r137,fg73r124,fg73r174,fg73r167,fg73r175],[1,9728,39808,856,7742,12162,9728,7294,39808,80604192,5088,1185,384,661,992]⟩,⟨[fg73r157,fg73r176,fg73r159,fg73r171,fg73r172,fg73r144,fg73r169,fg73r34,fg73r122,fg73r137,fg73r162,fg73r174,fg73r167,fg73r142],[1,29184,78720,11306,10176,29184,856,107904,80604192,5088,1185,384,661,5856]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r177,fg73r34,fg73r158,fg73r159,fg73r52,fg73r137,fg73r178,fg73r122,fg73r162,fg73r174,fg73r167,fg73r142],[1,9728,448,-856,19904,19904,39360,9728,5088,-28502,80604192,1185,384,661,992]⟩,⟨[fg73r157,fg73r179,fg73r161,fg73r139,fg73r159,fg73r34,fg73r158,fg73r52,fg73r137,fg73r180,fg73r122,fg73r162,fg73r174,fg73r167,fg73r142],[3,-84650,29184,1344,118080,59712,59712,29184,15264,856,241812576,3555,1152,1983,2976]⟩,⟨[fg73r157,fg73r158,fg73r139,fg73r159,fg73r34,fg73r181,fg73r142,fg73r52,fg73r137,fg73r161,fg73r122,fg73r162,fg73r174,fg73r167,fg73r182],[1,19904,448,39360,19904,856,992,9728,5088,9728,80604192,1185,384,661,27646]⟩,⟨[fg73r157,fg73r176,fg73r159,fg73r171,fg73r172,fg73r144,fg73r137,fg73r169,fg73r122,fg73r34,fg73r162,fg73r152,fg73r167,fg73r183],[1,29184,78720,11306,10176,29184,5088,856,80604192,107904,1185,384,661,4704]⟩,⟨[fg73r157,fg73r176,fg73r177,fg73r159,fg73r144,fg73r173,fg73r178,fg73r34,fg73r122,fg73r137,fg73r162,fg73r152,fg73r167,fg73r183],[1,29184,-856,78720,39360,10176,1130,107904,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r159,fg73r34,fg73r180,fg73r158,fg73r52,fg73r137,fg73r179,fg73r122,fg73r162,fg73r152,fg73r167,fg73r184],[3,29184,1344,118080,59712,856,59712,29184,15264,-84650,241812576,3555,1152,1983,480]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r159,fg73r34,fg73r181,fg73r158,fg73r52,fg73r137,fg73r182,fg73r122,fg73r162,fg73r152,fg73r167,fg73r184],[1,9728,448,39360,19904,856,19904,9728,5088,27646,80604192,1185,384,661,160]⟩,⟨[fg73r157,fg73r176,fg73r159,fg73r171,fg73r172,fg73r144,fg73r122,fg73r169,fg73r34,fg73r137,fg73r162,fg73r168,fg73r167,fg73r185],[1,29184,78720,11306,10176,29184,80604192,856,107904,5088,1185,384,661,4704]⟩,⟨[fg73r157,fg73r176,fg73r177,fg73r159,fg73r144,fg73r173,fg73r178,fg73r34,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r185],[1,29184,-856,78720,39360,10176,1130,107904,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r157,fg73r176,fg73r159,fg73r144,fg73r179,fg73r173,fg73r169,fg73r34,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r185],[1,29184,78720,39360,1130,10176,856,107904,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r159,fg73r34,fg73r181,fg73r158,fg73r52,fg73r137,fg73r182,fg73r122,fg73r162,fg73r168,fg73r167,fg73r186],[1,8448,768,40320,21504,856,19584,9408,5088,27006,80604192,1185,384,661,960]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r188,fg73r34,fg73r171,fg73r52,fg73r159,fg73r122,fg73r137,fg73r169,fg73r189,fg73r190,fg73r191,fg73r192],[1,1856,640,3936,39360,11306,1856,39360,80604192,5088,856,661,1185,15968,384]⟩,⟨[fg73r157,fg73r193,fg73r136,fg73r171,fg73r52,fg73r169,fg73r54,fg73r161,fg73r122,fg73r137,fg73r162,fg73r126,fg73r194,fg73r195],[1,39360,39808,11306,9728,856,19904,9728,80604192,5088,1185,384,661,160]⟩,⟨[fg73r157,fg73r61,fg73r34,fg73r54,fg73r196,fg73r171,fg73r136,fg73r169,fg73r122,fg73r137,fg73r162,fg73r126,fg73r194,fg73r195],[1,39360,29184,10176,29184,11306,78720,856,80604192,5088,1185,384,661,2592]⟩]
private theorem fg73k9:WidePrice73.allOkay73 14 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r157,fg73r197,fg73r198,fg73r159,fg73r161,fg73r199,fg73r121,fg73r52,fg73r61,fg73r34,fg73r122,fg73r137,fg73r162,fg73r163,fg73r164,fg73r165],[5,1687,59712,119424,68544,59712,4280,68544,77376,59712,403020960,25440,5925,1920,3305,58614]⟩,⟨[fg73r157,fg73r161,fg73r197,fg73r159,fg73r61,fg73r121,fg73r52,fg73r200,fg73r198,fg73r122,fg73r71,fg73r162,fg73r163,fg73r167,fg73r165],[5,68544,4992,59712,137088,4280,68544,59712,59712,403046400,128256,5925,1920,3305,58614]⟩,⟨[fg73r157,fg73r165,fg73r130,fg73r201,fg73r139,fg73r161,fg73r121,fg73r52,fg73r200,fg73r198,fg73r122,fg73r71,fg73r162,fg73r168,fg73r167,fg73r202],[5,58614,10752,196800,59712,68544,4280,68544,59712,59712,403046400,128256,5925,1920,3305,196800]⟩,⟨[fg73r157,fg73r34,fg73r130,fg73r177,fg73r199,fg73r198,fg73r159,fg73r52,fg73r161,fg73r61,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r178],[5,59712,10752,-4280,59712,59712,119424,68544,68544,77376,403020960,25440,5925,1920,3305,-62894]⟩,⟨[fg73r157,fg73r180,fg73r61,fg73r161,fg73r199,fg73r198,fg73r130,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r179],[15,4280,232128,205632,179136,179136,32256,205632,358272,179136,1209062880,76320,17775,5760,9915,-184402]⟩,⟨[fg73r157,fg73r130,fg73r61,fg73r161,fg73r199,fg73r181,fg73r198,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r182],[5,10752,77376,68544,59712,4280,59712,68544,119424,59712,403020960,25440,5925,1920,3305,58614]⟩,⟨[fg73r157,fg73r161,fg73r200,fg73r177,fg73r198,fg73r159,fg73r52,fg73r203,fg73r178,fg73r122,fg73r71,fg73r162,fg73r174,fg73r167,fg73r61],[5,68544,59712,-4280,59712,59712,68544,4992,-62894,403046400,128256,5925,1920,3305,137088]⟩,⟨[fg73r157,fg73r179,fg73r161,fg73r200,fg73r61,fg73r198,fg73r52,fg73r159,fg73r180,fg73r122,fg73r71,fg73r162,fg73r174,fg73r167,fg73r203],[15,-184402,205632,179136,411264,179136,205632,179136,4280,1209139200,384768,17775,5760,9915,14976]⟩,⟨[fg73r157,fg73r198,fg73r159,fg73r200,fg73r61,fg73r181,fg73r203,fg73r52,fg73r161,fg73r122,fg73r71,fg73r162,fg73r174,fg73r167,fg73r182],[5,59712,59712,59712,137088,4280,4992,68544,68544,403046400,128256,5925,1920,3305,58614]⟩,⟨[fg73r157,fg73r161,fg73r159,fg73r61,fg73r180,fg73r198,fg73r52,fg73r200,fg73r179,fg73r122,fg73r71,fg73r162,fg73r152,fg73r167,fg73r184],[15,205632,179136,411264,4280,179136,205632,179136,-184402,1209139200,384768,17775,5760,9915,32256]⟩,⟨[fg73r157,fg73r161,fg73r200,fg73r61,fg73r181,fg73r198,fg73r52,fg73r159,fg73r182,fg73r122,fg73r71,fg73r162,fg73r152,fg73r167,fg73r184],[5,68544,59712,137088,4280,59712,68544,59712,58614,403046400,128256,5925,1920,3305,10752]⟩,⟨[fg73r157,fg73r186,fg73r159,fg73r176,fg73r181,fg73r198,fg73r52,fg73r61,fg73r182,fg73r34,fg73r122,fg73r71,fg73r162,fg73r168,fg73r167,fg73r200],[1,9408,31296,1344,856,9792,9408,17472,7422,22848,80609280,19200,1185,384,661,9792]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r205,fg73r206,fg73r207,fg73r208,fg73r161,fg73r165],[1,640,448,9952,856,9728,19904,39360,80604192,5088,8767,384,661,1185,9728,27646]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r194,fg73r205,fg73r161,fg73r209],[1,640,448,9952,856,9728,19904,39360,80604192,5088,27646,384,661,9952,9728,1185]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r205,fg73r161,fg73r189],[1,640,448,9952,856,9728,19904,39360,80604192,5088,27646,384,1185,9952,9728,661]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r194,fg73r205,fg73r204,fg73r161,fg73r209],[1,640,448,856,9728,19904,39360,80604192,5088,27646,384,661,9952,9952,9728,1185]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r205,fg73r204,fg73r161,fg73r189],[1,640,448,856,9728,19904,39360,80604192,5088,27646,384,1185,9952,9952,9728,661]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r194,fg73r205,fg73r161,fg73r204,fg73r209],[1,640,448,856,9728,19904,39360,80604192,5088,27646,384,661,9952,9728,9952,1185]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r205,fg73r161,fg73r204,fg73r189],[1,640,448,856,9728,19904,39360,80604192,5088,27646,384,1185,9952,9728,9952,661]⟩,⟨[fg73r157,fg73r139,fg73r187,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r205,fg73r161,fg73r204,fg73r189],[1,448,640,856,9728,19904,39360,80604192,5088,27646,384,1185,9952,9728,9952,661]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r194,fg73r205,fg73r204,fg73r209],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,384,661,9952,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r205,fg73r204,fg73r189],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,384,1185,9952,9952,661]⟩,⟨[fg73r157,fg73r210,fg73r139,fg73r204,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r34,fg73r206,fg73r207,fg73r205,fg73r161,fg73r187,fg73r165],[1,1185,448,9952,856,9728,39360,80604192,5088,19904,384,661,9952,9728,640,32386]⟩,⟨[fg73r157,fg73r139,fg73r204,fg73r121,fg73r52,fg73r210,fg73r122,fg73r137,fg73r165,fg73r34,fg73r206,fg73r194,fg73r205,fg73r161,fg73r187,fg73r159],[1,448,9952,856,9728,1185,80604192,5088,32386,19904,384,661,9952,9728,640,39360]⟩,⟨[fg73r157,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r137,fg73r165,fg73r206,fg73r194,fg73r205,fg73r161,fg73r187,fg73r159],[1,448,9952,856,9728,19904,1185,80604192,5088,32386,384,661,9952,9728,640,39360]⟩,⟨[fg73r157,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r205,fg73r161,fg73r187,fg73r189],[1,448,9952,856,9728,19904,39360,80604192,5088,27646,384,1185,9952,9728,640,661]⟩,⟨[fg73r157,fg73r161,fg73r210,fg73r139,fg73r34,fg73r187,fg73r121,fg73r52,fg73r122,fg73r137,fg73r159,fg73r206,fg73r207,fg73r205,fg73r204,fg73r165],[1,9728,1185,448,19904,640,856,9728,80604192,5088,39360,384,661,9952,9952,32386]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r210,fg73r121,fg73r52,fg73r122,fg73r137,fg73r165,fg73r159,fg73r206,fg73r194,fg73r205,fg73r204,fg73r187],[1,9728,448,19904,1185,856,9728,80604192,5088,32386,39360,384,661,9952,9952,640]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r159,fg73r121,fg73r52,fg73r122,fg73r137,fg73r165,fg73r210,fg73r206,fg73r194,fg73r205,fg73r204,fg73r187],[1,9728,448,19904,39360,856,9728,80604192,5088,32386,1185,384,661,9952,9952,640]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r187,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r205,fg73r204,fg73r189],[1,9728,448,19904,640,856,9728,39360,80604192,5088,27646,384,1185,9952,9952,661]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r212,fg73r165,fg73r194,fg73r209],[1,9728,640,9952,448,856,9728,19904,39808,80604192,5088,384,9952,27646,661,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r194,fg73r212,fg73r209],[1,9728,640,9952,448,856,9728,19904,39808,80604192,5088,384,27646,661,9952,1185]⟩]
private theorem fg73k10:WidePrice73.allOkay73 15 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r157,fg73r161,fg73r187,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r212,fg73r189],[1,9728,640,9952,448,856,9728,19904,39808,80604192,5088,384,27646,1185,9952,661]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r207,fg73r205,fg73r161,fg73r209],[1,640,448,9952,856,9728,19904,39360,80604192,5088,384,27646,661,9952,9728,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r212,fg73r165,fg73r194,fg73r204,fg73r209],[1,9728,640,448,856,9728,19904,39808,80604192,5088,384,9952,27646,661,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r194,fg73r204,fg73r212,fg73r209],[1,9728,640,448,856,9728,19904,39808,80604192,5088,384,27646,661,9952,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r204,fg73r212,fg73r189],[1,9728,640,448,856,9728,19904,39808,80604192,5088,384,27646,1185,9952,9952,661]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r194,fg73r212,fg73r204,fg73r209],[1,9728,640,448,856,9728,19904,39808,80604192,5088,384,27646,661,9952,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r212,fg73r204,fg73r189],[1,9728,640,448,856,9728,19904,39808,80604192,5088,384,27646,1185,9952,9952,661]⟩,⟨[fg73r157,fg73r139,fg73r187,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r212,fg73r161,fg73r204,fg73r189],[1,448,640,856,9728,19904,39360,80604192,5088,384,27646,1185,9952,9728,9952,661]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r207,fg73r205,fg73r161,fg73r204,fg73r209],[1,640,448,856,9728,19904,39360,80604192,5088,384,27646,661,9952,9728,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r207,fg73r205,fg73r204,fg73r209],[1,9728,640,448,19904,856,9728,39360,80604192,5088,384,27646,661,9952,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r211,fg73r212,fg73r165,fg73r194,fg73r204,fg73r209],[1,9728,640,448,19904,856,9728,39360,80604192,5088,384,9952,27646,661,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r194,fg73r212,fg73r204,fg73r209],[1,9728,640,448,19904,856,9728,39360,80604192,5088,384,27646,661,9952,9952,1185]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r212,fg73r204,fg73r189],[1,9728,640,448,19904,856,9728,39360,80604192,5088,384,27646,1185,9952,9952,661]⟩,⟨[fg73r157,fg73r161,fg73r204,fg73r144,fg73r121,fg73r52,fg73r210,fg73r122,fg73r137,fg73r211,fg73r34,fg73r165,fg73r194,fg73r212,fg73r187,fg73r159],[1,9728,9952,448,856,9728,1185,80604192,5088,384,19904,32386,661,9952,640,39808]⟩,⟨[fg73r157,fg73r204,fg73r144,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r137,fg73r211,fg73r165,fg73r194,fg73r212,fg73r187,fg73r159],[1,9952,448,9728,856,9728,19904,1185,80604192,5088,384,32386,661,9952,640,39808]⟩,⟨[fg73r157,fg73r161,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r212,fg73r187,fg73r189],[1,9728,9952,448,856,9728,19904,39808,80604192,5088,384,27646,1185,9952,640,661]⟩,⟨[fg73r157,fg73r139,fg73r204,fg73r121,fg73r52,fg73r210,fg73r122,fg73r137,fg73r211,fg73r34,fg73r165,fg73r207,fg73r205,fg73r161,fg73r187,fg73r159],[1,448,9952,856,9728,1185,80604192,5088,384,19904,32386,661,9952,9728,640,39360]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r187,fg73r121,fg73r52,fg73r122,fg73r137,fg73r211,fg73r159,fg73r165,fg73r207,fg73r210,fg73r204,fg73r205],[1,9728,448,19904,640,856,9728,80604192,5088,384,39360,32386,661,1185,9952,9952]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r187,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r211,fg73r212,fg73r165,fg73r194,fg73r210,fg73r204],[1,9728,448,19904,640,856,9728,39360,80604192,5088,384,9952,32386,661,1185,9952]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r159,fg73r121,fg73r52,fg73r122,fg73r137,fg73r211,fg73r187,fg73r165,fg73r194,fg73r210,fg73r204,fg73r212],[1,9728,448,19904,39360,856,9728,80604192,5088,384,640,32386,661,1185,9952,9952]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r187,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r212,fg73r204,fg73r189],[1,9728,448,19904,640,856,9728,39360,80604192,5088,384,27646,1185,9952,9952,661]⟩,⟨[fg73r157,fg73r161,fg73r213,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r189,fg73r190,fg73r204,fg73r192],[1,9728,9952,640,448,856,9728,19904,39808,80604192,5088,27646,661,1185,9952,384]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r209,fg73r207,fg73r205,fg73r161,fg73r192],[1,640,448,9952,856,9728,19904,39360,80604192,5088,27646,1185,661,9952,9728,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r209,fg73r194,fg73r212,fg73r192],[1,9728,640,9952,448,856,9728,19904,39808,80604192,5088,27646,1185,661,9952,384]⟩,⟨[fg73r157,fg73r139,fg73r187,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r137,fg73r165,fg73r159,fg73r207,fg73r205,fg73r161,fg73r204,fg73r192],[1,448,640,856,9728,19904,1185,80604192,5088,32386,39360,661,9952,9728,9952,384]⟩,⟨[fg73r157,fg73r139,fg73r187,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r137,fg73r165,fg73r159,fg73r194,fg73r212,fg73r161,fg73r204,fg73r192],[1,448,640,856,9728,19904,1185,80604192,5088,32386,39360,661,9952,9728,9952,384]⟩,⟨[fg73r157,fg73r213,fg73r187,fg73r144,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r137,fg73r165,fg73r159,fg73r194,fg73r204,fg73r192],[1,9952,640,448,9728,856,9728,19904,1185,80604192,5088,32386,39808,661,9952,384]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r209,fg73r207,fg73r205,fg73r161,fg73r204,fg73r192],[1,640,448,856,9728,19904,39360,80604192,5088,27646,1185,661,9952,9728,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r209,fg73r194,fg73r212,fg73r204,fg73r192],[1,9728,640,448,856,9728,19904,39808,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r209,fg73r207,fg73r205,fg73r204,fg73r192],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r209,fg73r194,fg73r212,fg73r204,fg73r192],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r189,fg73r190,fg73r213,fg73r204,fg73r192],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,661,1185,9952,9952,384]⟩]
private theorem fg73k11:WidePrice73.allOkay73 15 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r157,fg73r161,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r189,fg73r190,fg73r213,fg73r187,fg73r192],[1,9728,9952,448,856,9728,19904,39808,80604192,5088,27646,661,1185,9952,640,384]⟩,⟨[fg73r157,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r137,fg73r165,fg73r159,fg73r207,fg73r205,fg73r161,fg73r187,fg73r192],[1,448,9952,856,9728,19904,1185,80604192,5088,32386,39360,661,9952,9728,640,384]⟩,⟨[fg73r157,fg73r204,fg73r144,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r137,fg73r165,fg73r159,fg73r194,fg73r212,fg73r187,fg73r192],[1,9952,448,9728,856,9728,19904,1185,80604192,5088,32386,39808,661,9952,640,384]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r159,fg73r121,fg73r52,fg73r122,fg73r137,fg73r165,fg73r187,fg73r205,fg73r207,fg73r210,fg73r204,fg73r192],[1,9728,448,19904,39360,856,9728,80604192,5088,32386,640,9952,661,1185,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r159,fg73r121,fg73r52,fg73r122,fg73r137,fg73r165,fg73r187,fg73r212,fg73r194,fg73r210,fg73r204,fg73r192],[1,9728,448,19904,39360,856,9728,80604192,5088,32386,640,9952,661,1185,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r213,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r187,fg73r194,fg73r210,fg73r204,fg73r192],[1,9728,448,19904,9952,856,9728,39360,80604192,5088,32386,640,661,1185,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r139,fg73r34,fg73r187,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r189,fg73r190,fg73r213,fg73r204,fg73r192],[1,9728,448,19904,640,856,9728,39360,80604192,5088,27646,661,1185,9952,9952,384]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r207,fg73r205,fg73r161,fg73r192],[1,640,448,9952,856,9728,19904,39360,80604192,5088,27646,1185,661,9952,9728,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r212,fg73r192],[1,9728,640,9952,448,856,9728,19904,39808,80604192,5088,27646,1185,661,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r204,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r213,fg73r192],[1,9728,640,9952,448,856,9728,19904,39808,80604192,5088,27646,1185,661,9952,384]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r207,fg73r205,fg73r161,fg73r204,fg73r192],[1,640,448,856,9728,19904,39360,80604192,5088,27646,1185,661,9952,9728,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r212,fg73r204,fg73r192],[1,9728,640,448,856,9728,19904,39808,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r144,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r213,fg73r204,fg73r192],[1,9728,640,448,856,9728,19904,39808,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r207,fg73r205,fg73r204,fg73r192],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r212,fg73r204,fg73r192],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r213,fg73r204,fg73r192],[1,9728,640,448,19904,856,9728,39360,80604192,5088,27646,1185,661,9952,9952,384]⟩,⟨[fg73r157,fg73r214,fg73r200,fg73r71,fg73r122,fg73r159,fg73r161,fg73r121,fg73r52,fg73r64,fg73r165,fg73r215,fg73r124,fg73r216,fg73r167,fg73r134],[1,22848,16512,39360,80609280,39360,22848,856,22848,68544,20862,-16512,1185,384,661,6720]⟩,⟨[fg73r157,fg73r215,fg73r217,fg73r200,fg73r144,fg73r121,fg73r52,fg73r218,fg73r165,fg73r219,fg73r122,fg73r71,fg73r162,fg73r132,fg73r220,fg73r221],[1,-56832,7296,49536,49536,856,14592,64128,101502,96192,80609280,138432,1185,384,661,14976]⟩,⟨[fg73r157,fg73r61,fg73r222,fg73r215,fg73r52,fg73r200,fg73r133,fg73r171,fg73r34,fg73r169,fg73r162,fg73r132,fg73r220,fg73r159,fg73r221,fg73r161],[3,65152,42752,-10176,32576,10176,241827840,13566,85504,2568,3555,1152,1983,95680,2176,32576]⟩,⟨[fg73r157,fg73r222,fg73r215,fg73r34,fg73r61,fg73r171,fg73r221,fg73r159,fg73r122,fg73r137,fg73r162,fg73r132,fg73r220,fg73r223,fg73r169],[1,68544,29184,107904,29184,69674,-4704,78720,80604192,5088,1185,384,661,29184,856]⟩,⟨[fg73r157,fg73r122,fg73r159,fg73r224,fg73r161,fg73r221,fg73r171,fg73r52,fg73r215,fg73r169,fg73r137,fg73r162,fg73r132,fg73r220,fg73r34,fg73r225],[1,80604192,39360,19344,9840,216,10634,9840,-336,856,5088,1185,384,661,39024,336]⟩,⟨[fg73r157,fg73r52,fg73r215,fg73r161,fg73r61,fg73r121,fg73r159,fg73r200,fg73r122,fg73r71,fg73r124,fg73r129,fg73r226,fg73r165,fg73r227],[5,68544,-59712,68544,137088,4280,59712,59712,403046400,128256,5925,1920,3305,58614,10752]⟩,⟨[fg73r157,fg73r64,fg73r161,fg73r228,fg73r199,fg73r215,fg73r121,fg73r52,fg73r165,fg73r159,fg73r122,fg73r137,fg73r162,fg73r126,fg73r194,fg73r195],[1,52032,22848,45696,39360,-39360,856,22848,66558,39360,80604192,5088,1185,384,661,6720]⟩,⟨[fg73r157,fg73r159,fg73r215,fg73r34,fg73r161,fg73r229,fg73r121,fg73r230,fg73r52,fg73r165,fg73r122,fg73r137,fg73r162,fg73r126,fg73r194,fg73r195],[5,196800,-59712,137088,68544,-59712,4280,-77376,68544,58614,403020960,25440,5925,1920,3305,10752]⟩,⟨[fg73r157,fg73r34,fg73r231,fg73r232,fg73r171,fg73r159,fg73r169,fg73r215,fg73r233,fg73r124,fg73r152,fg73r220,fg73r200,fg73r133,fg73r234],[1,45696,6208,8320,23978,47680,856,22976,4224,1185,384,661,1984,80609280,-4704]⟩,⟨[fg73r157,fg73r200,fg73r139,fg73r235,fg73r232,fg73r121,fg73r165,fg73r144,fg73r122,fg73r71,fg73r124,fg73r152,fg73r220,fg73r236,fg73r234],[1,68544,10176,29184,13120,856,40318,74432,80609280,195456,1185,384,661,97728,-4704]⟩,⟨[fg73r157,fg73r215,fg73r136,fg73r61,fg73r34,fg73r171,fg73r235,fg73r169,fg73r122,fg73r137,fg73r124,fg73r152,fg73r220,fg73r237,fg73r234],[1,14592,78720,49536,29184,40490,14592,856,80604192,5088,1185,384,661,24768,-4704]⟩,⟨[fg73r157,fg73r215,fg73r231,fg73r230,fg73r34,fg73r171,fg73r159,fg73r169,fg73r122,fg73r137,fg73r124,fg73r152,fg73r220,fg73r229,fg73r234],[1,6336,22848,-52032,45696,23978,39360,856,80604192,5088,1185,384,661,6336,-4704]⟩,⟨[fg73r157,fg73r169,fg73r199,fg73r232,fg73r171,fg73r34,fg73r238,fg73r136,fg73r122,fg73r137,fg73r124,fg73r152,fg73r220,fg73r215,fg73r234],[1,856,5088,11424,23978,28768,16928,95648,80604192,5088,1185,384,661,29184,-4704]⟩,⟨[fg73r157,fg73r61,fg73r165,fg73r239,fg73r136,fg73r34,fg73r121,fg73r215,fg73r240,fg73r122,fg73r137,fg73r124,fg73r152,fg73r220,fg73r234],[1,49536,8190,10176,78720,29184,856,-10176,49536,80604192,5088,1185,384,661,7680]⟩,⟨[fg73r157,fg73r240,fg73r215,fg73r159,fg73r239,fg73r234,fg73r121,fg73r136,fg73r122,fg73r137,fg73r124,fg73r152,fg73r220,fg73r34,fg73r165],[1,49536,-10176,49536,10176,7680,856,29184,80604192,5088,1185,384,661,78720,8190]⟩,⟨[fg73r157,fg73r34,fg73r231,fg73r159,fg73r171,fg73r232,fg73r169,fg73r215,fg73r233,fg73r162,fg73r241,fg73r167,fg73r200,fg73r133,fg73r185],[1,45696,6208,47680,23978,8320,856,22976,4224,1185,384,661,1984,80609280,4704]⟩]
private theorem fg73k12:WidePrice73.allOkay73 15 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r157,fg73r232,fg73r139,fg73r235,fg73r200,fg73r121,fg73r165,fg73r144,fg73r122,fg73r71,fg73r162,fg73r241,fg73r167,fg73r236,fg73r185],[1,13120,10176,29184,68544,856,40318,74432,80609280,195456,1185,384,661,97728,4704]⟩,⟨[fg73r157,fg73r235,fg73r136,fg73r169,fg73r61,fg73r171,fg73r34,fg73r215,fg73r122,fg73r137,fg73r162,fg73r241,fg73r167,fg73r237,fg73r185],[1,14592,78720,856,49536,40490,29184,14592,80604192,5088,1185,384,661,24768,4704]⟩,⟨[fg73r157,fg73r159,fg73r231,fg73r169,fg73r230,fg73r171,fg73r34,fg73r215,fg73r122,fg73r137,fg73r162,fg73r241,fg73r167,fg73r229,fg73r185],[1,39360,22848,856,-52032,23978,45696,6336,80604192,5088,1185,384,661,6336,4704]⟩,⟨[fg73r157,fg73r169,fg73r199,fg73r232,fg73r171,fg73r34,fg73r238,fg73r136,fg73r122,fg73r137,fg73r162,fg73r241,fg73r167,fg73r215,fg73r185],[1,856,5088,11424,23978,28768,16928,95648,80604192,5088,1185,384,661,29184,4704]⟩,⟨[fg73r157,fg73r61,fg73r165,fg73r239,fg73r34,fg73r121,fg73r215,fg73r242,fg73r122,fg73r137,fg73r162,fg73r241,fg73r167,fg73r136,fg73r243],[1,49536,8190,10176,29184,856,-10176,49536,80604192,5088,1185,384,661,78720,7680]⟩,⟨[fg73r157,fg73r215,fg73r159,fg73r239,fg73r242,fg73r121,fg73r243,fg73r136,fg73r122,fg73r137,fg73r162,fg73r241,fg73r167,fg73r34,fg73r165],[1,-10176,49536,10176,49536,856,7680,29184,80604192,5088,1185,384,661,78720,8190]⟩,⟨[fg73r157,fg73r34,fg73r231,fg73r159,fg73r171,fg73r169,fg73r215,fg73r232,fg73r233,fg73r162,fg73r168,fg73r167,fg73r200,fg73r133,fg73r244],[1,45696,6208,47680,23978,856,22976,8320,4224,1185,384,661,1984,80609280,4704]⟩,⟨[fg73r157,fg73r215,fg73r159,fg73r235,fg73r61,fg73r171,fg73r169,fg73r34,fg73r231,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r244],[1,6336,12672,6336,20352,23978,856,25344,16512,80604192,5088,1185,384,661,4704]⟩,⟨[fg73r157,fg73r159,fg73r169,fg73r238,fg73r34,fg73r171,fg73r231,fg73r232,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r215,fg73r244],[1,39936,856,1920,43776,23978,10176,6336,80604192,5088,1185,384,661,19008,4704]⟩,⟨[fg73r157,fg73r232,fg73r245,fg73r215,fg73r239,fg73r171,fg73r34,fg73r169,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r159,fg73r244],[1,16512,3168,39360,10176,23978,48864,856,80604192,5088,1185,384,661,75552,4704]⟩,⟨[fg73r157,fg73r34,fg73r169,fg73r239,fg73r245,fg73r171,fg73r215,fg73r232,fg73r122,fg73r137,fg73r162,fg73r168,fg73r167,fg73r159,fg73r244],[1,48864,856,10176,3168,23978,39360,16512,80604192,5088,1185,384,661,75552,4704]⟩,⟨[fg73r157,fg73r34,fg73r215,fg73r61,fg73r177,fg73r199,fg73r246,fg73r52,fg73r159,fg73r161,fg73r122,fg73r137,fg73r162,fg73r129,fg73r226,fg73r178],[5,59712,-59712,77376,-4280,59712,10752,68544,119424,68544,403020960,25440,5925,1920,3305,-62894]⟩,⟨[fg73r157,fg73r161,fg73r200,fg73r177,fg73r215,fg73r61,fg73r52,fg73r178,fg73r159,fg73r122,fg73r71,fg73r124,fg73r129,fg73r226,fg73r247],[5,68544,59712,-4280,-59712,137088,68544,-62894,59712,403046400,128256,5925,1920,3305,10752]⟩,⟨[fg73r157,fg73r248,fg73r34,fg73r232,fg73r177,fg73r159,fg73r215,fg73r61,fg73r178,fg73r231,fg73r122,fg73r137,fg73r162,fg73r129,fg73r226],[1,4704,38016,6336,-856,38016,19008,7680,23978,10176,80604192,5088,1185,384,661]⟩,⟨[fg73r157,fg73r34,fg73r180,fg73r61,fg73r249,fg73r199,fg73r215,fg73r52,fg73r159,fg73r161,fg73r122,fg73r137,fg73r162,fg73r129,fg73r226,fg73r179],[15,179136,4280,232128,32256,179136,-179136,205632,358272,205632,1209062880,76320,17775,5760,9915,-184402]⟩,⟨[fg73r157,fg73r180,fg73r34,fg73r200,fg73r61,fg73r215,fg73r231,fg73r52,fg73r159,fg73r199,fg73r122,fg73r161,fg73r124,fg73r129,fg73r226,fg73r179],[3,856,8448,10176,91008,-18624,21504,28224,27072,8448,241827840,28224,3555,1152,1983,-2474]⟩,⟨[fg73r157,fg73r250,fg73r179,fg73r34,fg73r232,fg73r215,fg73r159,fg73r61,fg73r169,fg73r231,fg73r122,fg73r137,fg73r162,fg73r129,fg73r226],[1,4704,23978,38016,6336,19008,38016,7680,856,10176,80604192,5088,1185,384,661]⟩,⟨[fg73r157,fg73r34,fg73r215,fg73r61,fg73r199,fg73r181,fg73r232,fg73r52,fg73r159,fg73r161,fg73r122,fg73r137,fg73r162,fg73r129,fg73r226,fg73r182],[1,31296,960,1856,9792,856,3584,9408,41088,9408,80604192,5088,1185,384,661,254]⟩]
private theorem fg73k13:WidePrice73.allOkay73 15 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r206,fg73r194,fg73r251,fg73r252,fg73r209],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,1920,3305,14928,14928,5925]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r251,fg73r252,fg73r189],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,1920,5925,14928,14928,3305]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r206,fg73r194,fg73r251,fg73r200,fg73r252,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,1920,3305,14928,16960,14928,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r206,fg73r190,fg73r251,fg73r200,fg73r252,fg73r189],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,1920,5925,14928,16960,14928,3305]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r251,fg73r206,fg73r207,fg73r208,fg73r253,fg73r161,fg73r165],[1,640,448,1185,856,9728,19904,39360,80604192,5088,8767,384,661,1185,8767,9728,27646]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r206,fg73r194,fg73r251,fg73r252,fg73r200,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,1920,3305,14928,14928,16960,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r206,fg73r190,fg73r251,fg73r252,fg73r200,fg73r189],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,1920,5925,14928,14928,16960,3305]⟩,⟨[fg73r157,fg73r187,fg73r139,fg73r204,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r137,fg73r251,fg73r206,fg73r207,fg73r208,fg73r161,fg73r253,fg73r165],[1,640,448,1185,856,9728,19904,39360,80604192,5088,8767,384,661,1185,9728,8767,27646]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r159,fg73r121,fg73r52,fg73r34,fg73r205,fg73r122,fg73r254,fg73r165,fg73r206,fg73r190,fg73r255,fg73r256,fg73r189],[5,68544,43008,94336,102464,4280,68544,42752,14928,403046400,42752,58614,1920,5925,14928,16960,3305]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r206,fg73r194,fg73r251,fg73r200,fg73r209],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,58614,1920,3305,14928,16960,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r252,fg73r206,fg73r194,fg73r251,fg73r200,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,14928,1920,3305,14928,16960,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r206,fg73r190,fg73r251,fg73r200,fg73r189],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,58614,1920,5925,14928,16960,3305]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r204,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r251,fg73r206,fg73r207,fg73r208,fg73r253,fg73r165],[1,9728,640,448,19904,1185,856,9728,39360,80604192,5088,8767,384,661,1185,8767,27646]⟩,⟨[fg73r157,fg73r210,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r34,fg73r122,fg73r137,fg73r159,fg73r206,fg73r207,fg73r251,fg73r252,fg73r187,fg73r165],[5,5925,77376,68544,59712,4280,68544,59712,403020960,25440,119424,1920,3305,14928,14928,43008,82314]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r121,fg73r52,fg73r34,fg73r122,fg73r137,fg73r165,fg73r159,fg73r206,fg73r194,fg73r251,fg73r252,fg73r187,fg73r161],[5,77376,5925,59712,4280,68544,59712,403020960,25440,82314,119424,1920,3305,14928,14928,43008,68544]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r206,fg73r194,fg73r251,fg73r252,fg73r187,fg73r161],[5,77376,5925,59712,59712,4280,68544,119424,403020960,25440,82314,1920,3305,14928,14928,43008,68544]⟩,⟨[fg73r157,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r206,fg73r190,fg73r251,fg73r252,fg73r187,fg73r189],[5,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,1920,5925,14928,14928,43008,3305]⟩,⟨[fg73r157,fg73r161,fg73r61,fg73r252,fg73r121,fg73r52,fg73r210,fg73r122,fg73r199,fg73r165,fg73r34,fg73r206,fg73r194,fg73r251,fg73r200,fg73r187,fg73r159],[5,68544,94336,14928,4280,68544,5925,403046400,42752,82314,42752,1920,3305,14928,16960,43008,102464]⟩,⟨[fg73r157,fg73r61,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r199,fg73r165,fg73r252,fg73r206,fg73r194,fg73r251,fg73r200,fg73r187,fg73r159],[5,94336,68544,4280,68544,42752,5925,403046400,42752,82314,14928,1920,3305,14928,16960,43008,102464]⟩,⟨[fg73r157,fg73r161,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r206,fg73r190,fg73r251,fg73r200,fg73r187,fg73r189],[5,68544,94336,14928,4280,68544,42752,102464,403046400,42752,58614,1920,5925,14928,16960,43008,3305]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r211,fg73r165,fg73r207,fg73r251,fg73r252,fg73r209],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,1920,58614,3305,14928,14928,5925]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r211,fg73r257,fg73r165,fg73r194,fg73r252,fg73r209],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,1920,14928,58614,3305,14928,5925]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r211,fg73r165,fg73r194,fg73r257,fg73r252,fg73r209],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,1920,58614,3305,14928,14928,5925]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r257,fg73r252,fg73r189],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,1920,58614,5925,14928,14928,3305]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r207,fg73r251,fg73r200,fg73r252,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,1920,58614,3305,14928,16960,14928,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r194,fg73r257,fg73r200,fg73r252,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,1920,58614,3305,14928,16960,14928,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r190,fg73r257,fg73r200,fg73r252,fg73r189],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,1920,58614,5925,14928,16960,14928,3305]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r207,fg73r251,fg73r200,fg73r209],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,1920,58614,3305,14928,16960,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r257,fg73r165,fg73r194,fg73r252,fg73r200,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,1920,14928,58614,3305,14928,16960,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r194,fg73r257,fg73r252,fg73r200,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,1920,58614,3305,14928,14928,16960,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r190,fg73r257,fg73r252,fg73r200,fg73r189],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,1920,58614,5925,14928,14928,16960,3305]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r34,fg73r121,fg73r52,fg73r212,fg73r159,fg73r122,fg73r254,fg73r211,fg73r165,fg73r190,fg73r255,fg73r256,fg73r189],[5,68544,43008,94336,42752,4280,68544,14928,102464,403046400,42752,1920,58614,5925,14928,16960,3305]⟩]
private theorem fg73k14:WidePrice73.allOkay73 16 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r252,fg73r165,fg73r194,fg73r257,fg73r200,fg73r209],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,1920,14928,58614,3305,14928,16960,5925]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r190,fg73r257,fg73r200,fg73r189],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,1920,58614,5925,14928,16960,3305]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r252,fg73r121,fg73r52,fg73r34,fg73r122,fg73r137,fg73r211,fg73r159,fg73r165,fg73r207,fg73r251,fg73r187,fg73r161],[5,77376,5925,59712,14928,4280,68544,59712,403020960,25440,1920,119424,82314,3305,14928,43008,68544]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r121,fg73r52,fg73r34,fg73r122,fg73r137,fg73r211,fg73r159,fg73r165,fg73r194,fg73r257,fg73r252,fg73r187,fg73r161],[5,77376,5925,59712,4280,68544,59712,403020960,25440,1920,119424,82314,3305,14928,14928,43008,68544]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r211,fg73r165,fg73r194,fg73r257,fg73r252,fg73r187,fg73r161],[5,77376,5925,59712,59712,4280,68544,119424,403020960,25440,1920,82314,3305,14928,14928,43008,68544]⟩,⟨[fg73r157,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r211,fg73r165,fg73r190,fg73r257,fg73r252,fg73r187,fg73r189],[5,77376,68544,59712,4280,68544,119424,59712,403020960,25440,1920,58614,5925,14928,14928,43008,3305]⟩,⟨[fg73r157,fg73r161,fg73r61,fg73r252,fg73r121,fg73r52,fg73r210,fg73r122,fg73r199,fg73r211,fg73r34,fg73r165,fg73r207,fg73r251,fg73r200,fg73r187,fg73r159],[5,68544,94336,14928,4280,68544,5925,403046400,42752,1920,42752,82314,3305,14928,16960,43008,102464]⟩,⟨[fg73r157,fg73r61,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r199,fg73r211,fg73r252,fg73r165,fg73r194,fg73r257,fg73r200,fg73r187,fg73r159],[5,94336,68544,4280,68544,42752,5925,403046400,42752,1920,14928,82314,3305,14928,16960,43008,102464]⟩,⟨[fg73r157,fg73r161,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r211,fg73r165,fg73r190,fg73r257,fg73r200,fg73r187,fg73r189],[5,68544,94336,14928,4280,68544,42752,102464,403046400,42752,1920,58614,5925,14928,16960,43008,3305]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r209,fg73r207,fg73r251,fg73r252,fg73r192],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,5925,3305,14928,14928,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r209,fg73r194,fg73r257,fg73r252,fg73r192],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,5925,3305,14928,14928,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r189,fg73r190,fg73r258,fg73r252,fg73r192],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,3305,5925,14928,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r209,fg73r207,fg73r251,fg73r200,fg73r252,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r209,fg73r194,fg73r257,fg73r200,fg73r252,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r259,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r165,fg73r255,fg73r194,fg73r208,fg73r256,fg73r192],[5,68544,43008,94336,9003,4280,68544,42752,102464,403046400,42752,22602,14928,3305,5925,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r169,fg73r189,fg73r190,fg73r260,fg73r200,fg73r192],[5,68544,43008,94336,14928,3182,68544,42752,102464,403046400,42752,1098,3305,5925,14928,16960,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r199,fg73r165,fg73r159,fg73r251,fg73r207,fg73r200,fg73r252,fg73r192],[5,43008,94336,68544,4280,68544,42752,5925,403046400,42752,82314,102464,14928,3305,16960,14928,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r121,fg73r52,fg73r212,fg73r210,fg73r122,fg73r254,fg73r165,fg73r34,fg73r159,fg73r194,fg73r256,fg73r255,fg73r192],[5,43008,94336,68544,4280,68544,14928,5925,403046400,42752,82314,42752,102464,3305,16960,14928,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r199,fg73r165,fg73r200,fg73r159,fg73r194,fg73r258,fg73r252,fg73r192],[5,43008,94336,68544,4280,68544,42752,5925,403046400,42752,82314,16960,102464,3305,14928,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r189,fg73r190,fg73r258,fg73r200,fg73r252,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,3305,5925,14928,16960,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r259,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r165,fg73r255,fg73r194,fg73r256,fg73r208,fg73r192],[5,68544,43008,94336,9003,4280,68544,42752,102464,403046400,42752,22602,14928,3305,16960,5925,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r169,fg73r189,fg73r190,fg73r200,fg73r260,fg73r192],[5,68544,43008,94336,14928,3182,68544,42752,102464,403046400,42752,1098,3305,5925,16960,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r252,fg73r209,fg73r207,fg73r251,fg73r200,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,14928,5925,3305,14928,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r252,fg73r209,fg73r194,fg73r257,fg73r200,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,14928,5925,3305,14928,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r189,fg73r190,fg73r258,fg73r252,fg73r200,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,3305,5925,14928,14928,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r200,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r189,fg73r190,fg73r252,fg73r258,fg73r192],[5,68544,43008,94336,16960,4280,68544,42752,102464,403046400,42752,58614,3305,5925,14928,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r213,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r165,fg73r255,fg73r194,fg73r208,fg73r256,fg73r192],[5,68544,43008,94336,9003,4280,68544,42752,102464,403046400,42752,58614,14928,3305,5925,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r189,fg73r190,fg73r258,fg73r200,fg73r192],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,58614,3305,5925,14928,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r213,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r253,fg73r194,fg73r261,fg73r204,fg73r192],[1,9728,640,448,19904,8767,856,9728,39360,80604192,5088,27646,1185,661,1185,8767,384]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r252,fg73r161,fg73r207,fg73r251,fg73r187,fg73r192],[5,77376,5925,59712,59712,4280,68544,119424,403020960,25440,82314,14928,68544,3305,14928,43008,1920]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r252,fg73r161,fg73r194,fg73r257,fg73r187,fg73r192],[5,77376,5925,59712,59712,4280,68544,119424,403020960,25440,82314,14928,68544,3305,14928,43008,1920]⟩,⟨[fg73r157,fg73r61,fg73r210,fg73r199,fg73r34,fg73r121,fg73r52,fg73r159,fg73r122,fg73r137,fg73r165,fg73r161,fg73r194,fg73r258,fg73r252,fg73r187,fg73r192],[5,77376,5925,59712,59712,4280,68544,119424,403020960,25440,82314,68544,3305,14928,14928,43008,1920]⟩]
private theorem fg73k15:WidePrice73.allOkay73 16 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r157,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r189,fg73r190,fg73r258,fg73r252,fg73r187,fg73r192],[5,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,3305,5925,14928,14928,43008,1920]⟩,⟨[fg73r157,fg73r61,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r199,fg73r165,fg73r252,fg73r159,fg73r207,fg73r251,fg73r200,fg73r187,fg73r192],[5,94336,68544,4280,68544,42752,5925,403046400,42752,82314,14928,102464,3305,14928,16960,43008,1920]⟩,⟨[fg73r157,fg73r61,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r199,fg73r165,fg73r252,fg73r159,fg73r194,fg73r257,fg73r200,fg73r187,fg73r192],[5,94336,68544,4280,68544,42752,5925,403046400,42752,82314,14928,102464,3305,14928,16960,43008,1920]⟩,⟨[fg73r157,fg73r61,fg73r161,fg73r121,fg73r52,fg73r34,fg73r210,fg73r122,fg73r199,fg73r165,fg73r252,fg73r159,fg73r194,fg73r258,fg73r200,fg73r187,fg73r192],[5,94336,68544,4280,68544,42752,5925,403046400,42752,82314,14928,102464,3305,14928,16960,43008,1920]⟩,⟨[fg73r157,fg73r161,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r189,fg73r190,fg73r258,fg73r200,fg73r187,fg73r192],[5,68544,94336,14928,4280,68544,42752,102464,403046400,42752,58614,3305,5925,14928,16960,43008,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r190,fg73r207,fg73r251,fg73r252,fg73r192],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,5925,3305,14928,14928,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r257,fg73r252,fg73r192],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,5925,3305,14928,14928,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r190,fg73r194,fg73r258,fg73r252,fg73r192],[5,43008,77376,68544,59712,4280,68544,119424,59712,403020960,25440,58614,5925,3305,14928,14928,1920]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r252,fg73r171,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r77,fg73r169,fg73r189,fg73r261,fg73r192],[1,3800,5872,11308,4740,1185,1826,11308,33488,28748,80604192,5088,12004,856,661,1185,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r190,fg73r207,fg73r251,fg73r200,fg73r252,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r190,fg73r194,fg73r257,fg73r200,fg73r252,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r190,fg73r194,fg73r258,fg73r200,fg73r252,fg73r192],[5,68544,43008,94336,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,14928,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r171,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r77,fg73r169,fg73r189,fg73r261,fg73r200,fg73r192],[1,11308,3800,9264,1185,1826,11308,25356,30096,80609280,1348,12004,856,661,1185,3392,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r171,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r77,fg73r169,fg73r189,fg73r200,fg73r261,fg73r192],[1,11308,3800,9264,1185,1826,11308,25356,30096,80609280,1348,12004,856,661,3392,1185,384]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r190,fg73r207,fg73r251,fg73r200,fg73r192],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r190,fg73r194,fg73r257,fg73r200,fg73r192],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r252,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r199,fg73r165,fg73r190,fg73r194,fg73r258,fg73r200,fg73r192],[5,68544,43008,94336,14928,4280,68544,42752,102464,403046400,42752,58614,5925,3305,14928,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r210,fg73r188,fg73r34,fg73r159,fg73r52,fg73r169,fg73r122,fg73r137,fg73r187,fg73r262,fg73r191,fg73r263,fg73r253,fg73r204,fg73r264],[5,19176,5925,14732,172060,196800,19176,4280,403020960,25440,3200,3305,60048,1920,5760,6610,16650]⟩,⟨[fg73r157,fg73r144,fg73r169,fg73r265,fg73r232,fg73r266,fg73r171,fg73r267,fg73r215,fg73r122,fg73r137,fg73r124,fg73r152,fg73r220,fg73r159,fg73r234],[1,3392,856,5088,35968,73632,73066,5088,102816,80604192,5088,1185,384,661,78720,-23112]⟩,⟨[fg73r157,fg73r144,fg73r266,fg73r232,fg73r215,fg73r171,fg73r169,fg73r265,fg73r267,fg73r122,fg73r137,fg73r124,fg73r152,fg73r220,fg73r159,fg73r234],[1,3392,73632,35968,102816,73066,856,5088,5088,80604192,5088,1185,384,661,78720,-23112]⟩,⟨[fg73r157,fg73r144,fg73r265,fg73r215,fg73r232,fg73r171,fg73r268,fg73r169,fg73r267,fg73r122,fg73r137,fg73r162,fg73r241,fg73r167,fg73r159,fg73r185],[1,3392,5088,102816,35968,73066,73632,856,5088,80604192,5088,1185,384,661,78720,23112]⟩,⟨[fg73r157,fg73r144,fg73r169,fg73r268,fg73r232,fg73r171,fg73r215,fg73r265,fg73r267,fg73r122,fg73r137,fg73r162,fg73r241,fg73r167,fg73r159,fg73r185],[1,3392,856,73632,35968,73066,102816,5088,5088,80604192,5088,1185,384,661,78720,23112]⟩]
private theorem fg73k16:WidePrice73.allOkay73 16 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r252,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r269,fg73r206,fg73r207,fg73r261,fg73r270,fg73r165],[5,43008,77376,68544,59712,5925,4280,68544,119424,59712,403020960,25440,9003,1920,3305,5925,9003,58614]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r204,fg73r61,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r206,fg73r207,fg73r269,fg73r271,fg73r256,fg73r208,fg73r165],[10,132348,76536,11850,169712,8560,132348,94984,223888,806092800,71284,3840,6610,26301,26301,33920,11850,136188]⟩,⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r258,fg73r121,fg73r52,fg73r159,fg73r34,fg73r122,fg73r137,fg73r165,fg73r270,fg73r194,fg73r272,fg73r252,fg73r192],[5,43008,77376,68544,59712,9003,4280,68544,119424,59712,403020960,25440,58614,5925,3305,5925,9003,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r213,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r165,fg73r271,fg73r194,fg73r272,fg73r256,fg73r255,fg73r192],[5,68544,43008,94336,9003,4280,68544,42752,102464,403046400,42752,58614,5925,3305,5925,16960,9003,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r61,fg73r213,fg73r121,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r165,fg73r271,fg73r194,fg73r272,fg73r255,fg73r256,fg73r192],[5,68544,43008,94336,9003,4280,68544,42752,102464,403046400,42752,58614,5925,3305,5925,9003,16960,1920]⟩,⟨[fg73r157,fg73r161,fg73r187,fg73r139,fg73r34,fg73r204,fg73r159,fg73r52,fg73r169,fg73r122,fg73r137,fg73r273,fg73r259,fg73r274,fg73r208,fg73r275,fg73r253,fg73r264],[1,9728,640,448,19904,7478,39360,9728,856,80604192,5088,661,6293,384,1185,1152,1322,3330]⟩,⟨[fg73r157,fg73r210,fg73r61,fg73r208,fg73r254,fg73r255,fg73r34,fg73r52,fg73r159,fg73r169,fg73r122,fg73r137,fg73r161,fg73r274,fg73r262,fg73r271,fg73r187,fg73r264],[5,3367,77376,2558,59712,9168,59712,68544,119424,4280,403020960,25440,68544,1920,3305,5760,43008,76362]⟩,⟨[fg73r157,fg73r169,fg73r77,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r272,fg73r122,fg73r254,fg73r159,fg73r276,fg73r277,fg73r256,fg73r187,fg73r264],[3,2568,2660,3456,48944,7521,39212,39212,32140,3555,241827840,19908,69136,1152,1983,10176,21976,40074]⟩,⟨[fg73r157,fg73r169,fg73r77,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r272,fg73r122,fg73r254,fg73r159,fg73r274,fg73r262,fg73r256,fg73r187,fg73r264],[1,856,1680,1322,15408,2337,12844,12844,11960,1185,80609280,5956,23952,384,661,3392,6872,12678]⟩]
private theorem fg73k17:WidePrice73.allOkay73 17 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r157,fg73r187,fg73r61,fg73r161,fg73r199,fg73r252,fg73r34,fg73r52,fg73r159,fg73r169,fg73r122,fg73r137,fg73r277,fg73r278,fg73r124,fg73r261,fg73r279,fg73r270,fg73r264],[5,43008,77376,68544,59712,2558,59712,68544,119424,4280,403020960,25440,3305,1920,3367,2558,5760,6610,62894]⟩,⟨[fg73r157,fg73r169,fg73r187,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r276,fg73r77,fg73r272,fg73r280,fg73r256,fg73r281,fg73r264],[3,2568,21976,3456,48944,3555,39212,39212,32140,69136,241827840,19908,1152,2660,3555,1983,10176,3966,40074]⟩,⟨[fg73r157,fg73r169,fg73r187,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r262,fg73r272,fg73r77,fg73r278,fg73r256,fg73r281,fg73r264],[1,856,6872,1322,15408,1185,12844,12844,11960,23952,80609280,5956,661,1185,1680,384,3392,1152,12678]⟩,⟨[fg73r157,fg73r169,fg73r187,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r262,fg73r77,fg73r278,fg73r282,fg73r256,fg73r272,fg73r264],[1,856,3800,1322,9264,1185,11308,11308,20408,30096,80609280,1348,661,7056,384,1152,3392,1185,8070]⟩,⟨[fg73r157,fg73r169,fg73r187,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r272,fg73r278,fg73r277,fg73r281,fg73r256,fg73r208,fg73r264],[1,856,7832,962,17328,1545,13324,13324,9320,22032,80609280,7396,223,384,661,1152,3392,962,14118]⟩,⟨[fg73r157,fg73r169,fg73r187,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r278,fg73r259,fg73r272,fg73r277,fg73r256,fg73r282,fg73r264],[3,2568,21976,1330,48944,7521,39212,39212,29480,69136,241827840,19908,1152,1330,3555,1983,10176,3456,40074]⟩,⟨[fg73r157,fg73r169,fg73r187,fg73r204,fg73r61,fg73r271,fg73r161,fg73r52,fg73r34,fg73r159,fg73r122,fg73r254,fg73r280,fg73r272,fg73r259,fg73r274,fg73r256,fg73r282,fg73r264],[1,856,6872,840,15408,2337,12844,12844,10280,23952,80609280,5956,661,1185,840,384,3392,1322,12678]⟩]
private theorem fg73k18:WidePrice73.allOkay73 18 fg73c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x425bpsidnewD3:JRulesB72 .d .psi 128 ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ ∧ -4*128≤yW) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 0 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 1 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x4
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 2 ζ ezr h.q.hc erz h.pay.pole.1 un h.q.hL z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 3 ζ ezr h.q.hc erz h.pay.pole.1 un h.q.hL z0x1 d0x2 z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k6 0 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 4 ζ un h.q.hc erz ezr h.q.hL z0x1 d1x1 d0x0 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 4 ζ un h.q.hc erz ezr h.q.hL z0x1 d2x1 d1x0 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 0 ζ h.limit re h.q.he.2 h.q.hc d1x1 h.pay.pole.1 ut h.q.hL z0x1 d3x1 d2x0 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 1 ζ h.q.hi ez vr h.q.hv.2 h.q.hc d1x1 h.pay.pole.1 ut h.q.hL z0x1 d3x1 d2x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 10 d3x0 z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 5 ζ erz re h.q.hc d2x0 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 6 ζ ez h.q.hv.2 vr h.q.hi h.q.hc erz h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 10 d3x0 z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 7 ζ re erz h.q.hc d2x0 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 8 ζ vr ez erz h.q.hc h.q.hi h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 10 d3x0 z0x0)
    ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 9 ζ ezr erz h.q.hc h.pay.pole.1 un h.q.hL z0x1 d2x1 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 10 ζ erz d2x0 h.q.hc re h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 11 ζ erz ez h.q.hi h.q.hc vr h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 10 d3x0 z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 10 ζ erz d2x0 h.q.hc re h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 7 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 8 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 11 ζ erz ez h.q.hi h.q.hc vr h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 9 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 10 d3x0 z0x0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k6 1 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 12 ζ un h.q.hc erz ezr h.q.hL z0x1 d1x1 d0x0 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 12 ζ un h.q.hc erz ezr h.q.hL z0x1 d2x1 d1x0 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 2 ζ h.limit re h.q.he.2 h.q.hc d1x1 h.pay.pole.1 ut h.q.hL z0x1 d3x1 d2x0 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 3 ζ h.q.hi ez vr h.q.hv.2 h.q.hc d1x1 h.pay.pole.1 ut h.q.hL z0x1 d3x1 d2x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 14 d3x0 z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 13 ζ erz re h.q.hc d2x0 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 14 ζ ez h.q.hv.2 vr h.q.hi h.q.hc erz h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 14 d3x0 z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 15 ζ re erz h.q.hc d2x0 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 16 ζ vr ez erz h.q.hc h.q.hi h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 14 d3x0 z0x0)
    ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 17 ζ ezr erz h.q.hc h.pay.pole.1 un h.q.hL z0x1 d2x1 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 18 ζ erz d2x0 h.q.hc re h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 19 ζ erz ez h.q.hi h.q.hc vr h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 14 d3x0 z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 18 ζ erz d2x0 h.q.hc re h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 11 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 12 d3x0 z0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 19 ζ erz ez h.q.hi h.q.hc vr h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d3x1 z0x0
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 13 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 14 d3x0 z0x0)
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|d0x0
   ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 20 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 21 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 22 ζ ez h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut kwz h.q.hL z0x1 d1x1 d1x0
   ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 21 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 21 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 23 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d1x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 24 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d0x2 d0x0
   ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 20 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 21 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d1x2 z0x0
    ·exact False.elim (WidePrice73.f3 fg73k1 22 d0x0 d1x0)
   ·exact False.elim (WidePrice73.f3 fg73k1 23 d0x0 z0x0)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 4 ζ h.q.hi d0x0 ie h.q.hK h.so h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut h.q.hL z0x1 d1x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 5 ζ h.so d1x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d0x0 h.pay.pole.1 ut h.q.hL z0x1 d1x2 hg
    ·exact False.elim (WidePrice73.f3 fg73k1 24 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 25 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 0 ζ z0x0 d0x0 ie h.so h.q.ha h.q.hc h.b0 h.q.he.1 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d1x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 1 ζ h.so z0x0 ie h.q.he.1 h.q.hc h.b0 av d0x0 h.pay.pole.1 un h.q.hL z0x1 d1x2 hg
    ·exact False.elim (WidePrice73.f3 fg73k1 24 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 25 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 26 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 6 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pole.1 ut h.q.hL z0x1 d1x2 hg
    ·exact False.elim (WidePrice73.f3 fg73k1 8 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 12 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 26 z0x0 d1x0)
    ·rcases splitGap53 h.q.hp (by decide) (70) with d2x0|d2x0
     ·rcases step53 r (140) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k6 2 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d3x0 hg)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 2 ζ hg z0x0 d3x0 h.q.hv.2 h.so h.q.hc h.b0 av d0x0 h.pay.pole.1 un h.q.hL z0x1 d1x2 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 7 ζ cm z0x0 ie d2x0 d3x0 h.b0 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d1x2 h.so h.q.he.1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 3 ζ h.q.hi z0x0 d3x1 h.q.ha d0x0 ie h.b0 h.so h.q.he.1 h.pay.pole.1 ut h.q.hL z0x1 d1x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 4 ζ d3x1 h.q.he.1 h.so h.q.ha d0x0 z0x0 h.b0 ie h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d1x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 5 ζ z0x0 h.q.he.1 h.so h.q.ha d3x1 d0x0 h.b0 ie h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d1x2 d3x0
    ·exact False.elim (WidePrice73.f3 fg73k1 8 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 12 z0x0 d1x0)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k1 27 d0x0 z0x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 28 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 27 d1x1 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 8 ζ h.so ie h.q.hc her gr h.b0 h.q.he.1 h.q.hi h.pay.pole.1 ut d0x1 z0x2 d1x2 z0x0
    ·exact False.elim (WidePrice73.f3 fg73k1 29 d0x0 d1x0)
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k1 25 d2x0 d0x0)
     ·exact False.elim (WidePrice73.f3 fg73k1 30 d2x1 d0x0)
     ·exact False.elim (WidePrice73.f3 fg73k1 29 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 9 ζ hw ie d1x0 her h.q.he.2 cm h.q.hi h.pay.pole.1 ut h.q.hL z0x2 d2x1 d0x0
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 25 d3x0 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 30 d3x1 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 29 d3x0 d0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 10 ζ h.so h.q.hv.2 d1x1 h.q.hi d2x0 ie h.b0 ut d1x0 h.pay.pole.1 h.q.hL z0x2 d3x1 d0x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 25 d3x0 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 30 d3x1 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 29 d3x0 d0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 6 ζ h.so av d1x1 d2x0 ie h.b0 z0x1 d1x0 h.pay.pole.1 un h.q.hL z0x2 d3x1 h.q.he.1
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 25 d3x0 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 30 d3x1 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 29 d3x0 d0x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 11 ζ d1x0 h.so h.q.hv.2 ie h.q.hi d2x0 h.b0 ut d1x1 h.pay.pole.1 h.q.hL z0x2 d3x1 d0x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k1 25 d3x0 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 30 d3x1 d0x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 31 d0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 7 ζ d1x0 h.so av h.q.he.1 d2x0 h.b0 ie d1x1 h.pay.pole.1 un h.q.hL z0x2 d3x1 z0x1
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d0x0 d3x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 1 d0x0 d3x1)
      ·exact False.elim (WidePrice73.f3 fg73k1 31 d0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 12 ζ d2x0 h.q.hv.2 ie h.q.hi d1x1 d0x0 h.b0 ut h.so h.pay.pole.1 h.q.hL z0x2 d3x1 d1x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d0x0 d3x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 1 d0x0 d3x1)
      ·exact False.elim (WidePrice73.f3 fg73k1 31 d0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 8 ζ d2x0 ie av h.q.he.1 d1x1 z0x1 h.b0 h.so h.pay.pole.1 un h.q.hL z0x2 d3x1 d1x0
  ·rcases h.bucket hg with d0x0|⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 3 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 4 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 13 ζ hw ie d0x0 her h.q.he.2 ut cm h.pay.pole.1 h.q.hi h.q.hL z0x2 d1x1 z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 3 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 4 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 14 ζ hw d0x1 ie h.q.he.2 gr d0x0 h.q.hi h.pay.pole.1 ut h.q.hL z0x2 d1x1 z0x0
   ·rcases hf with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 3 d2x1 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 4 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 15 ζ h.so h.q.hv.2 ie h.q.hi d0x1 d1x0 h.b0 ut d0x0 h.pay.pole.1 h.q.hL z0x2 d2x1 z0x1
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 3 d2x1 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 4 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 9 ζ h.so ie h.q.he.1 d0x1 d1x0 h.b0 av d0x0 h.pay.pole.1 un h.q.hL z0x2 d2x1 z0x1
   ·rcases hf with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 3 d2x1 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 4 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 16 ζ h.so h.q.hv.2 ie h.q.hi d0x1 d1x0 h.b0 ut d0x0 h.pay.pole.1 h.q.hL z0x2 d2x1 z0x1
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 3 d2x1 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 4 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 10 ζ h.so av h.q.he.1 d0x1 d1x0 h.b0 ie d0x0 h.pay.pole.1 un h.q.hL z0x2 d2x1 z0x1
  ·rcases h.bucket hg with d0x0|⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 5 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 6 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 17 ζ hw ie d0x0 her h.q.he.2 h.pay.pole.1 cm h.q.hi ut h.q.hL z0x1 d1x1 z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 5 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 6 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 18 ζ hw d0x1 ie h.q.he.2 gr d0x0 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d1x1 z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 5 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 6 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 19 ζ hw ie h.q.he.2 d0x0 gr cm h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d1x1 z0x0
   ·rcases hf with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 d2x1 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 20 ζ h.so h.q.hv.2 ie h.q.hi d0x1 d1x0 h.b0 ut d0x0 h.pay.pole.1 h.q.hL z0x1 d2x1 ef
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 d2x1 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 11 ζ ef ie hw d0x1 d1x0 h.b0 h.q.he.1 d0x0 h.q.hi h.pay.pole.1 un h.q.hL z0x1 d2x1 av
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax0 wax1 d3x1 lmu3 d2x0 hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 0 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 d3x3 wax0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 0 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 d3x3 wax0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 1 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 d3x0 wax0 d2x0 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 12 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax0 wax1 d3x1 lmu h.so hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 13 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x3 wax0 h.so d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 13 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x3 wax0 h.so d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 14 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x0 wax0 h.so d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 12 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d3x0 wax1 d3x1 lmu2 h.so hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 2 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d3x3 wax0 av d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 2 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d3x3 wax0 av d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 3 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d3x0 wax0 av d2x0 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 4 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax0 wax1 d3x1 lmu2 d2x0 h.so hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 15 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x3 wax0 d2x0 h.so d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 15 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x3 wax0 d2x0 h.so d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 16 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x0 wax0 d2x0 h.so d3x2
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 1 ζ h.so hk d0x0 h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax1 d5x1 wax0 d4x0 av lmu3 hg
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 5 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d5x3 wax0 d4x0 av d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 5 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d5x3 wax0 d4x0 av d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 6 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d5x0 wax0 d4x0 av d5x2
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 7 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax0 wax1 d5x1 lmu3 h.so d4x0 hg
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 17 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x3 wax0 h.so d4x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 17 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x3 wax0 h.so d4x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 18 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 wax0 h.so d4x0 d5x2
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k0 0 d5x0 d3x1 hg)
         ·exact False.elim (WidePrice73.f2 fg73k0 1 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k0 2 d3x1 d5x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 8 ζ h.so hk h.q.he.1 ie h.q.hc h.b0 h.q.hi wax0 h.pay.pole.1 h.q.ha hg wax1 d5x0 d4x0 av d5x2
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k0 0 d5x0 d3x1 hg)
         ·exact False.elim (WidePrice73.f2 fg73k0 1 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k0 3 d3x1 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 19 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 wax0 h.so d4x0 d5x2
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 7 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x0 wax1 d4x1 lmu3 h.so d2x0 hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 9 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d4x3 wax0 av d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 10 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d3x0 wax1 d4x3 wax0 av d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 11 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d4x0 wax0 av d4x2
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 12 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut wax0 wax1 d4x1 lmu3 d3x0 hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 20 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 d4x3 wax0 d3x0 d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 20 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 d4x3 wax0 d3x0 d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 21 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 d4x0 wax0 d3x0 d4x2
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 13 ζ d1x0 h.q.he.1 h.so h.q.ha h.q.hc h.b0 h.q.hi h.pay.pole.1 ut ie wax1 d4x1 wax0 d3x0 hk hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 14 ζ h.q.he.1 d1x0 h.q.ha h.q.hc h.b0 h.q.hi h.pay.pole.1 ut hg ie wax1 d4x3 wax0 d3x0 hk h.so
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 15 ζ h.q.he.1 d1x0 h.q.ha h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 d4x3 wax0 d3x0 hk h.so
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 16 ζ h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 d4x0 wax0 d3x0 hk d4x2
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 22 ζ d1x0 h.q.hv.2 d3x0 h.q.hc h.b0 ie h.pay.pole.1 ut h.q.hi wax1 d4x1 wax0 h.so hk hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 23 ζ h.q.hv.2 d3x0 h.q.hc h.b0 d1x0 h.pay.pole.1 ut hg h.q.hi wax1 d4x3 wax0 h.so hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 24 ζ h.q.hv.2 d3x0 h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 ut hg wax1 d4x3 wax0 h.so hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 25 ζ h.q.hv.2 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x0 wax0 h.so hk d4x2
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 22 ζ d1x0 h.q.hv.2 d2x0 h.q.hc h.b0 ie h.pay.pole.1 ut h.q.hi wax1 d4x1 d4x0 h.so hk hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 17 ζ h.so h.q.he.1 d3x0 h.q.hc h.b0 d1x0 h.pay.pole.1 h.q.ha hg h.q.hi wax1 d4x3 wax0 av hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 18 ζ h.q.he.1 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 h.q.ha hg d3x0 wax1 d4x3 wax0 av hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 19 ζ h.so h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d4x0 wax0 av hk d4x2
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 26 ζ h.so d1x0 h.q.hv.2 h.q.hi hk h.q.hc h.b0 h.pay.pole.1 ut ie wax1 d4x1 wax0 d3x0 hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 27 ζ h.so h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.pay.pole.1 ut hg ie wax1 d4x3 wax0 d3x0 hk
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 28 ζ h.so h.q.hv.2 h.q.hi ie h.q.hc h.b0 h.pay.pole.1 ut hg d1x0 wax1 d4x3 wax0 d3x0 hk
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 29 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 d4x0 wax0 d3x0 d4x2
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 20 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 hg d3x1 d3x0 d1x0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 21 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 wax0 hg d3x3 d2x0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 22 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 hg d3x3 wax0 d2x0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 23 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 hg d3x0 wax0 d2x0 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 24 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d3x1 d3x0 av d1x0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 30 ζ h.so hk d2x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 wax0 hg d3x3 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 31 ζ h.so hk d2x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x3 wax0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 0 ζ h.so hk d2x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x0 wax0 d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 1 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x1 d3x0 h.so wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k10 30 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 d3x0 hg d3x3 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 25 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d3x3 wax0 av d2x0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 26 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d3x0 wax0 av d2x0 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 1 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x1 d3x0 h.so wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 2 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 wax0 hg d3x3 d2x0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 3 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x3 d2x0 wax0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 4 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x0 d2x0 wax0 d3x2
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 27 ζ h.so hk h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d5x1 d5x0 av wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 28 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 wax0 hg d5x3 d4x0 av wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 29 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d5x3 wax0 d4x0 av wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 30 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d5x0 wax0 d4x0 av d5x2
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 27 ζ h.so hk h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d5x1 d5x0 av wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 2 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 wax0 hg d5x3 d4x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 5 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x3 wax0 d4x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 6 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 wax0 d4x0 d5x2
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k0 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k0 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k0 2 d3x1 d5x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k14 31 ζ h.so hk h.q.he.1 h.q.hi h.q.hc h.b0 wax0 ie h.pay.pole.1 h.q.ha wax3 hg d5x0 d4x0 av d5x2
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k0 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k0 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k0 3 d3x1 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 7 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 wax0 h.so d4x0 d5x2
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 8 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x1 d4x0 h.so d2x0 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 2 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 d4x0 hg d4x3 d2x0 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 0 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 d3x0 hg d4x3 wax0 av wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 1 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d4x0 wax0 av d4x2
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 9 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d4x1 d4x0 d2x0 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 10 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 wax0 hg d4x3 d3x0 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 11 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d4x3 wax0 d3x0 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 12 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d4x0 wax0 d3x0 d4x2
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 2 ζ h.q.he.1 d1x0 h.q.ha d2x0 h.q.hc h.b0 h.q.hi h.pay.pole.1 ut wax3 ie hg d4x1 d4x0 hk h.so
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 3 ζ h.q.he.1 d1x0 h.q.ha h.q.hc h.b0 h.q.hi h.pay.pole.1 ut wax3 ie hg d4x3 wax0 d3x0 hk h.so
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 4 ζ h.q.he.1 d1x0 h.q.ha h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d4x3 wax0 d3x0 hk h.so
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 5 ζ h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 hg d4x0 wax0 d3x0 hk d4x2
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 6 ζ h.so h.q.he.1 d2x0 h.q.hc h.b0 d1x0 h.pay.pole.1 h.q.ha wax3 h.q.hi hg d4x1 d4x0 av hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 13 ζ h.so d3x0 h.q.he.2 h.q.hc h.b0 d1x0 h.pay.pole.1 ut wax3 h.q.hi hg d4x3 wax0 hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 14 ζ d3x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 ut wax3 hg d4x3 wax0 hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 15 ζ h.so d3x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x0 wax0 hk d4x2
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 16 ζ h.q.hv.2 d2x0 h.q.hc h.b0 d1x0 h.pay.pole.1 ut wax3 h.q.hi hg d4x1 d4x0 h.so hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 13 ζ h.so d2x0 h.q.he.2 h.q.hc h.b0 d1x0 h.pay.pole.1 ut wax3 h.q.hi hg d4x3 d4x0 hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 7 ζ h.q.he.1 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 h.q.ha wax3 d3x0 hg d4x3 wax0 av hk ie
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 8 ζ h.so h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d4x0 wax0 av hk d4x2
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 17 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 h.pay.pole.1 ut wax3 ie hg d4x1 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 18 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pole.1 ut wax3 wax0 hg d4x3 d1x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 19 ζ h.so h.q.hv.2 h.q.hi ie h.q.hc h.b0 h.pay.pole.1 ut wax3 hk hg d4x3 d1x0 d3x0 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 20 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d4x0 wax0 d3x0 d4x2
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 9 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 d3x1 d3x0 d1x0 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 10 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 d3x3 d3x0 d1x0 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 2 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg d0x0 d3x3 lmu3 d2x0 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 11 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg d3x2 d3x0 wax0 d2x0 wax3
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 12 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d4x1 d4x0 av d1x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 13 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d4x3 d4x0 av d1x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 14 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 d4x3 lmu3 av wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 15 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha cm d4x2 d4x0 d3x0 av wax3
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 16 ζ hk h.q.he.1 h.so h.q.hc h.b0 h.q.hi d3x0 h.pay.pole.1 h.q.ha hg ie d4x0 d4x1 av d1x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 17 ζ hk h.q.he.1 h.so h.q.hc h.b0 d4x0 d3x0 h.pay.pole.1 h.q.ha hg h.q.hi ie d4x3 av d1x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 18 ζ hk h.q.he.1 h.so h.q.hc h.b0 h.q.hi d3x0 h.pay.pole.1 h.q.ha hg av ie d4x3 d4x0 d1x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 21 ζ h.so wax0 hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d4x2 d4x0 d2x0 wax3
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 22 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x1 d3x0 h.so wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 23 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x3 d3x0 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 3 ζ h.so hk h.q.he.1 wax0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 d3x3 lmu3 av d2x0 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 19 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d3x2 d3x0 wax0 av d2x0 wax3
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 22 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x1 d4x0 h.so wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 23 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x3 d4x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 20 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 d4x3 av lmu3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 21 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha cm d4x2 d4x0 av d3x0 wax3
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 24 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi d3x0 h.pay.pole.1 ut hg ie d4x1 d4x0 h.so d1x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 25 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi d3x0 h.pay.pole.1 ut hg ie d4x3 d4x0 h.so d1x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 26 ζ wax0 hk h.q.he.2 h.so h.q.hc h.b0 h.q.hi d3x0 h.pay.pole.1 ut hg ie d4x3 d2x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 21 ζ h.so wax0 hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d4x2 d4x0 d2x0 wax3
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 22 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 wax1 d5x1 d5x0 av wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 23 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 wax1 d5x3 d5x0 av wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 4 ζ h.so hk h.q.he.1 wax0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 d5x3 lmu2 d4x0 av wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 24 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d5x2 d5x0 wax0 d4x0 av wax3
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 22 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 wax1 d5x1 d5x0 av wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 23 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 wax1 d5x3 d5x0 av wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 14 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 d5x3 lmu2 av wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 15 ζ h.so hk h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha cm d5x2 d5x0 d3x0 av wax3
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k0 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k0 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k0 3 d3x1 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 25 ζ h.so hk h.q.he.1 av h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d5x2 d5x0 d4x0 wax0 wax3
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k0 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k0 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k0 3 d3x1 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 21 ζ h.so wax0 hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d5x2 d5x0 d4x0 wax3
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 27 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x1 d4x0 h.so d2x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 28 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x3 d4x0 d2x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 26 ζ h.so hk h.q.he.1 wax0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d3x0 d4x3 lmu av wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 27 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d4x2 d4x0 wax0 av wax3
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 29 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 d4x1 d4x0 d2x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 30 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 d4x3 d4x0 d2x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 28 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie h.pay.pole.1 ut hg d0x0 d4x3 lmu3 d3x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 31 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg d4x2 d4x0 wax0 d3x0 wax3
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 29 ζ h.q.he.1 d1x0 h.q.ha h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg d2x0 h.so d4x1 d4x0 hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 30 ζ h.q.he.1 d1x0 h.q.ha h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg d2x0 h.so d4x3 d4x0 hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 31 ζ h.q.he.1 d1x0 h.q.ha h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg h.so d4x3 wax0 d3x0 hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 0 ζ h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg d4x2 d4x0 wax0 d3x0 hk wax3
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 1 ζ h.q.he.1 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 h.q.ha hg d2x0 ie d4x1 d4x0 av hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 2 ζ h.q.he.1 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 h.q.ha hg d2x0 ie d4x3 d4x0 av hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 3 ζ h.q.he.1 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 h.q.ha hg d2x0 ie d4x3 d4x0 av hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 0 ζ h.so d3x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d4x2 d4x0 wax0 hk wax3
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 1 ζ h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 ut hg ie d4x1 d4x0 h.so hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 2 ζ d2x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 ut hg ie d4x3 d4x0 hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 3 ζ h.q.he.1 h.so h.q.hc h.b0 h.q.hi d1x0 h.pay.pole.1 h.q.ha hg d3x0 ie d4x3 wax0 av hk wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 4 ζ h.so h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d4x2 d4x0 wax0 av hk wax3
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 3 ζ h.so h.q.hv.2 h.q.hi ie h.q.hc h.b0 h.pay.pole.1 ut hg hk d4x0 d4x1 d1x0 d2x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 4 ζ h.so h.q.hv.2 h.q.hi ie h.q.hc h.b0 h.pay.pole.1 ut hg hk d4x0 d4x3 d1x0 d2x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 5 ζ h.so h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie h.pay.pole.1 ut hg hk d4x3 d1x0 d3x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 6 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pole.1 ut hg d4x2 d4x0 wax0 d3x0 wax3
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 5 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x1 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 6 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x3 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 7 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x3 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 8 ζ hk h.q.he.1 h.so h.q.ha d0x0 g0x0 h.b0 ie h.q.hi h.pay.pole.1 ut h.q.hr cm d3x2 lmu3 wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 9 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x1 d3x0 av d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 10 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x3 d3x0 av d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 11 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x3 d3x0 av d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 12 ζ h.so hk h.q.he.1 d0x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.q.hr cm d3x2 lmu3 av wax2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 7 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x1 d3x0 h.so wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 8 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 9 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 12 ζ h.so hk h.q.he.1 d0x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.q.hr cm d3x2 lmu3 av wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 7 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x1 d3x0 h.so wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 8 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 9 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 13 ζ h.so hk h.q.he.1 d0x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.q.hr cm d3x2 av lmu3 wax2
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 14 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x1 d3x0 av wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 15 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x3 d3x0 av wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 16 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x3 d3x0 av wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 12 ζ h.so hk h.q.he.1 d1x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.q.hr cm d3x2 lmu2 av wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 14 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x1 d3x0 av wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 15 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x3 d3x0 av wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 16 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x3 d3x0 av wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 12 ζ h.so hk h.q.he.1 d1x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.q.hr cm d3x2 lmu2 av wax2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 10 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x1 d3x0 h.so d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 11 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 12 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 12 ζ h.so hk h.q.he.1 d2x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.q.hr cm d3x2 lmu av wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 13 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x1 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 14 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 15 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x3 d3x0 d1x0 wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 21 ζ h.so hk h.q.hs h.q.hi g0x0 h.b0 ie h.pay.pole.1 ut cm d3x2 wax0 rv wax2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k18 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm h.pay.pole.1 ut y2 y hL lmu3 d2x0 d1x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k18 1 ζ cm hk d2x0 h.q.he.1 d0x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha y h.q.hr lmu3 y2 av d1x0 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k18 2 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha y2 lmu3 h.q.hr y av d2x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k18 3 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha y2 h.q.hr y d2x0 av lmu3 g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k18 4 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha lmu2 y y2 d3x0 av lmu3 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k18 5 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha y d1x0 lmu2 y2 av d3x0 g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k18 6 ζ cm hk d0x0 h.q.he.1 d3x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha y2 lmu d1x0 y av d2x0 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 5 ζ h.so hk h.q.hv.2 h.q.hi d0x0 ie h.b0 cm h.pay.pole.1 ut y2 d1x0 y lmu3 d3x0 d2x0 g0x0
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 6 ζ d1x0 h.q.he.1 lmu2 h.q.ha d2x0 h.q.hi h.b0 ie cm h.pay.pole.1 ut h.so y y2 d3x0 hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 7 ζ cm h.q.hr d3x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi lmu2 h.pay.pole.1 h.q.ha ie y y2 av hk g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k17 8 ζ cm h.q.hr d2x0 h.q.he.1 d3x0 h.so h.b0 h.q.hi lmu h.pay.pole.1 h.q.ha ie y y2 av hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 17 ζ h.so d1x0 h.q.hs h.q.hi ie h.b0 cm h.pay.pole.1 ut hk y2 rv y d3x0 d2x0 g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*128 ∨ 4*(k-r+w)=3*128 ∧ -3*128≤yW ∨ 4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k6 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k6 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 16 ζ hw av un h.pay.pole.1 ie h.so h.q.hc h.b0 h.q.hv.1 hg high.eq wax1 wax2 d0x2 wax0
   ·rcases fresh73 with d0x0|⟨d0x0,d0x1⟩|d0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 14 d0x0 wax0)
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (57) with d2x0|d2x0
      ·rcases step53 k (69) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k6 5 d3x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 17 ζ high.eq la av h.q.he.2 h.q.hc h.b0 d3x0 hg d2x0 h.pay.pole.1 un h.q.hL wax1 d0x1 wax0
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 18 ζ h.q.he.1 d2x0 high.eq h.b0 av d3x0 g0x0 h.q.hi cm h.q.hL wax1 d0x1 ie wax0 h.so
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 19 ζ d2x0 high.eq h.q.hi h.q.he.1 g0x0 wax0 ie h.pay.pole.1 ut h.q.hL wax1 d0x1 d3x0 cm
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f2 fg73k0 6 ay d3x1 d4x0)
        ·rcases step53 r (116) with d5x0|d5x0
         ·exact False.elim (WidePrice73.f9 fg73k7 0 wax0 d3x1 h.q.hv.1 ie h.b0 high.eq hg h.so d2x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 20 ζ h.pay.pole.1 ie d5x0 h.so wax0 g0x0 h.b0 high.eq cm ut h.q.hL wax1 d0x1 h.q.hi d3x1
       ·exact False.elim (WidePrice73.f9 fg73k7 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d3x2 hg h.q.hv.1 wax0)
    ·exact False.elim (WidePrice73.f3 fg73k2 21 wax0 d0x0)
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 21 ζ h.b0 high.eq h.so h.q.he.1 h.q.hc ie av h.pay.pole.1 un wax1 wax3 d1x3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 22 ζ h.q.hv.1 h.so d1x0 h.q.ha high.eq h.q.hc h.b0 hg ie h.pay.pole.1 ut h.q.hL wax2 d0x2 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k5 0 d4x0 h.b0 ie d1x0 h.q.hv.1 d3x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 22 ζ d4x0 d2x0 g0x0 h.b0 cm d1x0 h.so h.pay.pole.1 ut h.q.hL wax2 d0x2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k9 23 ζ h.q.he.1 h.q.hi d1x0 d3x0 g0x0 d2x0 cm h.pay.pole.1 ut h.q.hL wax2 d0x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 23 ζ ie high.eq h.q.hi h.so d2x1 h.q.hc d2x0 h.b0 hg h.pay.pole.1 ut h.q.hL wax2 d0x2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 24 ζ h.q.hi high.w2 lm g0x0 ie cm high.eq uv wax1 wax2 d1x2 av d0x0 wax0
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 25 ζ av h.q.hv.2 d0x1 lm h.q.hc hg h.q.he.2 h.pay.pole.1 un wax1 wax2 d1x2 d2x0 wax0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 26 ζ high.eq d3x0 h.q.he.1 h.q.hi g0x0 d0x1 cm h.pay.pole.1 ut wax1 wax2 d1x2 d2x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 27 ζ high.eq high.w2 d3x0 h.q.hi g0x0 ie cm h.pay.pole.1 ut wax1 wax2 d1x2 d3x1 wax0
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 28 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d2x0 h.pay.pole.1 ut wax1 wax2 d1x2 high.eq wax0
      ·exact False.elim (WidePrice73.f6 fg73k4 0 h.q.hi d0x2 high.w2 h.q.he.2 d2x0 d2x1)
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k6 6 h.q.hv.1 high.eq lm d0x1 d3x0 ay ie)
       ·rcases step53 k (106) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 18 ζ h.q.he.2 cm ya lm d4x0 g0x0 d3x0 high.eq h.pay.pole.1 ut wax1 wax2 d1x2 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 29 ζ h.q.he.1 hg d0x1 d2x0 h.q.hi h.q.hc high.eq d4x0 h.pay.pole.1 ut wax1 wax2 d1x2 wax0
      ·exact False.elim (WidePrice73.f6 fg73k4 1 d2x0 high.w2 d0x1 ie d2x1)
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f8 fg73k6 7 h.q.hv.1 d0x1 ay high.eq lm ie d3x0)
       ·rcases step53 k (106) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 19 ζ h.q.he.2 d4x0 lm high.eq g0x0 cm ya d3x0 h.pay.pole.1 ut wax1 wax2 d1x2 ie wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 30 ζ d4x0 high.eq ie d0x1 wax0 h.q.hc d2x0 h.pay.pole.1 ut wax1 wax2 d1x2 h.q.hi hg
      ·exact False.elim (WidePrice73.f6 fg73k4 2 d0x1 d2x0 high.w2 ie d2x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 31 ζ h.q.hi high.w2 ie g0x0 lm cm high.eq uv h.q.hL y7 d1x1 av d0x0 wax0
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 0 ζ lm h.q.hv.2 d0x1 av h.q.hc hg h.q.he.2 h.pay.pole.1 un h.q.hL y7 d1x1 d2x0 wax0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 1 ζ d0x1 d3x0 cm h.q.he.1 g0x0 h.q.hi high.eq h.pay.pole.1 ut h.q.hL y7 d1x1 d2x0 wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ ie high.w2 cm d3x0 g0x0 h.q.hi high.eq h.pay.pole.1 ut h.q.hL y7 d1x1 d3x1 wax0
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 3 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d2x0 h.pay.pole.1 ut h.q.hL y7 d1x1 high.eq wax0
       ·exact False.elim (WidePrice73.f6 fg73k4 0 h.q.hi d0x2 high.w2 h.q.he.2 d2x0 d2x1)
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f8 fg73k6 8 h.q.hv.1 high.eq lm ie d0x1 ay d3x0)
        ·rcases step53 k (138) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 20 ζ h.q.he.2 ya high.eq lm g0x0 d4x0 cm d3x0 h.pay.pole.1 ut h.q.hL y7 d1x1 ie wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 4 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d4x0 h.pay.pole.1 ut h.q.hL y7 d1x1 d2x0 eq7
       ·exact False.elim (WidePrice73.f6 fg73k4 3 d2x0 d0x1 high.w2 ie d2x1)
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exact False.elim (WidePrice73.f8 fg73k6 7 h.q.hv.1 d0x1 ay high.eq lm ie d3x0)
        ·rcases step53 k (138) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 21 ζ h.q.he.2 cm d4x0 lm g0x0 high.eq ya d3x0 h.pay.pole.1 ut h.q.hL y7 d1x1 ie wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ high.eq ie d0x1 d4x0 h.q.hc eq7 d2x0 h.pay.pole.1 ut h.q.hL y7 d1x1 h.q.hi hg
       ·exact False.elim (WidePrice73.f6 fg73k4 3 d2x0 d0x1 high.w2 ie d2x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 6 ζ h.q.hi high.w2 ie g0x0 cm high.eq lm uv h.q.hL wax1 d1x1 av d0x0 ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 7 ζ high.eq ie d0x1 h.q.he.1 g0x0 cm h.q.hi high.w2 h.pay.pole.1 ut h.q.hL wax1 d1x1 ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 8 ζ ie cm d0x1 h.q.hi g0x0 high.w2 lm h.pay.pole.1 ut h.q.hL wax1 d1x1 high.eq ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 9 ζ lm d0x2 high.eq d0x1 g0x0 h.q.hi cm h.pay.pole.1 ut h.q.hL wax1 d1x1 ie ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 10 ζ h.q.hi cm d0x1 d0x2 g0x0 high.eq lm h.pay.pole.1 ut h.q.hL wax1 d1x1 ie ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 11 ζ h.q.hi high.eq h.q.he.1 g0x1 h.q.ha d0x0 h.b0 ie h.so h.pay.pole.1 ut h.q.hL y y2 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 12 ζ h.so av g0x1 high.eq h.q.he.1 h.b0 g0x0 ie h.pay.pole.1 un d0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 13 ζ d0x0 h.q.hi lm g0x1 ie high.eq h.q.he.1 g0x0 high.w2 h.pay.pole.1 ut h.q.hL y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 14 ζ h.q.hi g0x1 h.q.he.1 d0x0 h.q.ha high.eq h.b0 ie h.so h.pay.pole.1 ut h.q.hL y y2 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 15 ζ g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 ie h.q.ha h.pay.pole.1 h.so d0x1 y y2 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 16 ζ d0x0 g0x0 h.q.hi lm high.eq ie h.q.he.1 cm high.w2 h.pay.pole.1 ut h.q.hL y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 17 ζ h.q.hi high.eq h.q.he.1 h.q.ha g0x1 lm h.b0 ie h.so h.pay.pole.1 ut h.q.hL y y2 g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
