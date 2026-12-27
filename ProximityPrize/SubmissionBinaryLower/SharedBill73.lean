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
private noncomputable def fg73r2:FQ.R:=.le (.v 0) (.k 128)
private noncomputable def fg73r3:FQ.R:=.le (.mul (4) (.v 1)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def fg73r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r6:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r7:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r8:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r9:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fg73r10:FQ.R:=.le (.v 0) (.mul (3) (.k 128))
private noncomputable def fg73r11:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r12:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r14:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 2)) (.k 0)
private noncomputable def fg73r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r16:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r17:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r20:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r22:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (0) (.k 128))
private noncomputable def fg73r24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (1) (.k 128))
private noncomputable def fg73r25:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (4) (.k 128))
private noncomputable def fg73r27:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (5) (.k 128))
private noncomputable def fg73r28:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.k 128))
private noncomputable def fg73r29:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r30:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r31:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r32:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r33:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 51))
private noncomputable def fg73r34:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r35:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fg73r36:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 2))
private noncomputable def fg73r37:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 2)) (.v 4))) (.mul (4) (.k 128))
private noncomputable def fg73r38:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r39:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r40:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r41:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r42:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r43:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r44:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r45:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.mul (4) (.v 0)))
private noncomputable def fg73r46:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 2)) (.v 1)) (.k 1)) (.v 4)) (.v 5)) (.k 0)
private noncomputable def fg73r47:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r48:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r49:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r50:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 2)
private noncomputable def fg73r51:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r52:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.k 0)
private noncomputable def fg73r53:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 0)))
private noncomputable def fg73r54:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 3)
private noncomputable def fg73r55:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r57:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 0)
private noncomputable def fg73r58:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r59:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r60:FQ.R:=.le (.v 5) (.k 83)
private noncomputable def fg73r61:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 6))) (.mul (5) (.k 128))
private noncomputable def fg73r63:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.k 128)
private noncomputable def fg73r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 4))) (.v 5)) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r65:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r66:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def fg73r67:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r68:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 3) (.v 2))
private noncomputable def fg73r69:FQ.R:=.le (.v 2) (.k 140)
private noncomputable def fg73r70:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r71:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r72:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r73:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r74:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r75:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r77:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r78:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r80:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r81:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r82:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r83:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r84:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r85:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r86:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r88:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 5))) (.v 6))
private noncomputable def fg73r89:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.k 0)
private noncomputable def fg73r90:FQ.R:=.le (.sub (.v 3) (.v 7)) (.mul (2) (.k 0))
private noncomputable def fg73r91:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 7)))
private noncomputable def fg73r92:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 6)
private noncomputable def fg73r93:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fg73r94:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 1))
private noncomputable def fg73r95:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 7))) (.v 3))
private noncomputable def fg73r96:FQ.R:=.le (.add (.v 7) (.v 0)) (.v 3)
private noncomputable def fg73r97:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 0))
private noncomputable def fg73r98:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fg73r99:FQ.R:=.le (.add (.v 5) (.v 4)) (.v 6)
private noncomputable def fg73r100:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 8)) (.v 3)) (.v 1))
private noncomputable def fg73r101:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fg73r102:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r103:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 1) (.v 6))
private noncomputable def fg73r104:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fg73r105:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r106:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r107:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 2))
private noncomputable def fg73r108:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r109:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 2)
private noncomputable def fg73r110:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 8)) (.v 4)) (.sub (.add (.mul (3) (.v 8)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r111:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r112:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r113:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 0)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r114:FQ.R:=.le (.sub (.v 4) (.v 8)) (.mul (2) (.k 50))
private noncomputable def fg73r115:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (4) (.k 128))
private noncomputable def fg73r116:FQ.R:=.le (.v 0) (.k 102)
private noncomputable def fg73r117:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r118:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 0))
private noncomputable def fg73r119:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 7))) (.v 5)) (.sub (.mul (2) (.v 8)) (.v 2))
private noncomputable def fg73r120:FQ.R:=.le (.add (.v 7) (.v 6)) (.v 1)
private noncomputable def fg73r121:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (4) (.k 128))
private noncomputable def fg73r122:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7424) (.sub (.v 0) (.v 1))) (.mul (7424) (.v 1))) (.mul (-20480) (.v 2))) (.mul (4676) (.v 3))) (.mul (5564) (.sub (.v 4) (.v 5)))) (.mul (-10240) (.v 6))) (.mul (-2748) (.sub (.v 7) (.v 5)))) (.mul (274) (.v 8))) (.mul (772707852288) (.v 9))) (.mul (305) (.v 10))) (.mul (164) (.v 11))) (.mul (104) (.v 12))) (.k 0)
private noncomputable def fg73r123:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r124:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r125:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r126:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r129:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r130:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r131:FQ.R:=.le (.mul (0) (.k 128)) (.v 12)
private noncomputable def fg73r132:FQ.R:=.le (.neg (.k 128)) (.v 10)
private noncomputable def fg73r133:FQ.R:=.le (.mul (-4) (.k 128)) (.v 11)
private noncomputable def fg73r134:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def fg73r135:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r136:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r137:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r138:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r139:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r140:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r141:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r142:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r143:FQ.R:=.le (.mul (-8) (.k 128)) (.v 11)
private noncomputable def fg73r144:FQ.R:=.le (.mul (-4) (.k 128)) (.v 12)
private noncomputable def fg73r145:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r146:FQ.R:=.le (.mul (-12) (.k 128)) (.v 11)
private noncomputable def fg73r147:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r148:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r149:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r150:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r151:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def fg73r152:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r153:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r154:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r155:FQ.R:=.le (.v 13) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r156:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul (2) (.v 7)))
private noncomputable def fg73r157:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r158:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7424) (.sub (.v 0) (.v 1))) (.mul (7424) (.v 1))) (.mul (-20480) (.v 2))) (.mul (4676) (.v 3))) (.mul (5564) (.sub (.v 4) (.v 5)))) (.mul (-10240) (.v 6))) (.mul (-2748) (.sub (.v 7) (.v 5)))) (.mul (274) (.v 8))) (.mul (20480) (.v 6))) (.mul (772707852288) (.v 9))) (.mul (-3112) (.v 10))) (.mul (305) (.v 11))) (.mul (164) (.v 12))) (.mul (104) (.v 13))) (.k 0)
private noncomputable def fg73r159:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r160:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r161:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r162:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r163:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fg73r164:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r165:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fg73r166:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def fg73r167:FQ.R:=.le (.mul (-12) (.k 128)) (.v 12)
private noncomputable def fg73r168:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 8)
private noncomputable def fg73r169:FQ.R:=.le (.mul (2) (.add (.k 70) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r170:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def fg73r171:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r172:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r173:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 12)
private noncomputable def fg73r174:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r175:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r176:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r177:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r178:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r179:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r180:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r181:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def fg73r182:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r183:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r184:FQ.R:=.le (.mul (9) (.k 128)) (.v 12)
private noncomputable def fg73r185:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 51))
private noncomputable def fg73r186:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fg73r187:FQ.R:=.le (.mul (-3) (.k 128)) (.v 12)
private noncomputable def fg73r188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r189:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r190:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r191:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r192:FQ.R:=.le (.mul (0) (.k 128)) (.v 13)
private noncomputable def fg73r193:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r194:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r195:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fg73r196:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r197:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 4)
private noncomputable def fg73r198:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r199:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 70))
private noncomputable def fg73r200:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r201:FQ.R:=.eq (.v 10) (.mul (2) (.k 128))
private noncomputable def fg73r202:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r203:FQ.R:=.eq (.v 10) (.mul (3) (.k 128))
private noncomputable def fg73r204:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r205:FQ.R:=.le (.mul (4) (.k 128)) (.v 10)
private noncomputable def fg73r206:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r207:FQ.R:=.le (.v 14) (.k 128)
private noncomputable def fg73r208:FQ.R:=.le (.mul (-5) (.k 128)) (.v 12)
private noncomputable def fg73r209:FQ.R:=.le (.sub (.v 14) (.k 128)) (.v 11)
private noncomputable def fg73r210:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r211:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r212:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r213:FQ.R:=.le (.v 14) (.mul (2) (.k 128))
private noncomputable def fg73r214:FQ.R:=.le (.v 14) (.mul (3) (.k 128))
private noncomputable def fg73r215:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r216:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r217:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def fg73r218:FQ.R:=.le (.mul (-9) (.k 128)) (.v 12)
private noncomputable def fg73r219:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fg73r220:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r221:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def fg73r222:FQ.R:=.le (.mul (-6) (.k 128)) (.v 12)
private noncomputable def fg73r223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r224:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r225:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fg73r226:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fg73r227:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fg73r228:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r229:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fg73r230:FQ.R:=.le (.v 4) (.k 89)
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
private noncomputable def fg73r262:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 15))) (.v 12)
private noncomputable def fg73r263:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 14))) (.v 13)
private noncomputable def fg73r264:FQ.R:=.le (.mul (2) (.k 128)) (.v 10)
private noncomputable def fg73r265:FQ.R:=.le (.mul (4) (.v 10)) (.v 11)
private noncomputable def fg73r266:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 14))) (.v 12)
private noncomputable def fg73r267:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 15))) (.v 13)
private noncomputable def fg73r268:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fg73r269:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r270:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fg73r271:FQ.R:=.le (.v 3) (.k 138)
private noncomputable def fg73r272:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fg73r273:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r274:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 11)
private noncomputable def fg73r275:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r276:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 16))) (.v 12)
private noncomputable def fg73r277:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 16))) (.v 13)
private noncomputable def fg73r278:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r279:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 12)
private noncomputable def fg73r280:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r281:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r282:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 17))) (.v 13)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r2,fg73r3,fg73r4],[1,1,4]⟩,⟨[fg73r5,fg73r6,fg73r7],[1,4,1]⟩,⟨[fg73r5,fg73r8,fg73r6],[1,1,4]⟩,⟨[fg73r5,fg73r6,fg73r8],[1,4,1]⟩,⟨[fg73r5,fg73r6,fg73r9],[1,4,1]⟩,⟨[fg73r5,fg73r7,fg73r6],[1,1,4]⟩,⟨[fg73r5,fg73r9,fg73r6],[1,1,4]⟩,⟨[fg73r10,fg73r3,fg73r4],[1,1,4]⟩,⟨[fg73r11,fg73r12,fg73r13],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r14,fg73r15],[4,-1]⟩,⟨[fg73r14,fg73r16],[4,1]⟩,⟨[fg73r14,fg73r17],[-4,1]⟩,⟨[fg73r14,fg73r18],[-4,1]⟩,⟨[fg73r15,fg73r16],[1,1]⟩,⟨[fg73r17,fg73r15],[1,-1]⟩,⟨[fg73r15,fg73r18],[-1,1]⟩,⟨[fg73r14,fg73r19],[4,-1]⟩,⟨[fg73r15,fg73r19],[1,-1]⟩,⟨[fg73r17,fg73r19],[1,-1]⟩,⟨[fg73r18,fg73r19],[1,-1]⟩,⟨[fg73r14,fg73r20],[4,1]⟩,⟨[fg73r15,fg73r20],[1,1]⟩,⟨[fg73r17,fg73r20],[1,1]⟩,⟨[fg73r18,fg73r20],[1,1]⟩,⟨[fg73r14,fg73r21],[-4,1]⟩,⟨[fg73r15,fg73r21],[-1,1]⟩,⟨[fg73r21,fg73r16],[1,1]⟩,⟨[fg73r22,fg73r16],[1,1]⟩,⟨[fg73r23,fg73r19],[1,-1]⟩,⟨[fg73r24,fg73r19],[1,-1]⟩,⟨[fg73r19,fg73r25],[1,-1]⟩,⟨[fg73r19,fg73r26],[1,-1]⟩,⟨[fg73r19,fg73r27],[1,-1]⟩,⟨[fg73r19,fg73r28],[1,-1]⟩,⟨[fg73r19,fg73r29],[1,1]⟩,⟨[fg73r23,fg73r25],[1,-1]⟩,⟨[fg73r24,fg73r25],[1,-1]⟩,⟨[fg73r25,fg73r26],[1,-1]⟩,⟨[fg73r25,fg73r27],[1,-1]⟩,⟨[fg73r25,fg73r28],[1,-1]⟩,⟨[fg73r25,fg73r29],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r23,fg73r26],[1,-1]⟩,⟨[fg73r24,fg73r26],[1,-1]⟩,⟨[fg73r26,fg73r27],[1,-1]⟩,⟨[fg73r26,fg73r28],[1,-1]⟩,⟨[fg73r26,fg73r29],[1,1]⟩,⟨[fg73r23,fg73r27],[1,-1]⟩,⟨[fg73r24,fg73r27],[1,-1]⟩,⟨[fg73r27,fg73r28],[1,-1]⟩,⟨[fg73r27,fg73r29],[1,1]⟩,⟨[fg73r23,fg73r28],[1,-1]⟩,⟨[fg73r24,fg73r28],[1,-1]⟩,⟨[fg73r28,fg73r29],[1,1]⟩,⟨[fg73r23,fg73r29],[1,1]⟩,⟨[fg73r24,fg73r29],[1,1]⟩,⟨[fg73r23,fg73r30],[1,1]⟩,⟨[fg73r24,fg73r30],[1,1]⟩,⟨[fg73r19,fg73r30],[1,1]⟩,⟨[fg73r25,fg73r30],[1,1]⟩,⟨[fg73r26,fg73r30],[1,1]⟩,⟨[fg73r27,fg73r30],[1,1]⟩,⟨[fg73r28,fg73r30],[1,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 3 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r31,fg73r32,fg73r33,fg73r34,fg73r35,fg73r36,fg73r37],[10,-6,10,2,12,-6,1]⟩,⟨[fg73r38,fg73r39,fg73r40,fg73r41,fg73r42,fg73r43],[1,1,1,2,-3,1]⟩,⟨[fg73r44,fg73r45,fg73r46,fg73r47,fg73r42],[-5,1,1,1,1]⟩,⟨[fg73r48,fg73r43,fg73r49,fg73r50,fg73r51],[1,-5,1,1,1]⟩,⟨[fg73r44,fg73r52,fg73r53,fg73r54,fg73r43],[-5,1,1,1,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r55,fg73r56,fg73r57,fg73r58,fg73r59,fg73r60,fg73r61,fg73r62],[12,4,12,4,28,12,4,-1]⟩]
private theorem fg73k5:WidePrice73.allOkay73 7 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r38,fg73r63,fg73r64,fg73r65,fg73r66,fg73r67,fg73r68,fg73r69,fg73r70],[14,1,2,6,6,2,6,10,12]⟩,⟨[fg73r71,fg73r72,fg73r73,fg73r74,fg73r65,fg73r75,fg73r59,fg73r76,fg73r77],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r38,fg73r56,fg73r78,fg73r79,fg73r65,fg73r80,fg73r81,fg73r82,fg73r70],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r83,fg73r84,fg73r74,fg73r65,fg73r59,fg73r85,fg73r86,fg73r77,fg73r87],[20,-4,24,56,4,8,8,8,-1]⟩,⟨[fg73r38,fg73r84,fg73r88,fg73r89,fg73r90,fg73r91,fg73r92],[3,2,1,2,1,1,3]⟩,⟨[fg73r38,fg73r52,fg73r93,fg73r94,fg73r95,fg73r96,fg73r97],[3,2,1,2,1,3,1]⟩,⟨[fg73r38,fg73r84,fg73r88,fg73r92,fg73r89,fg73r91,fg73r90],[3,2,1,3,2,1,1]⟩]
private theorem fg73k6:WidePrice73.allOkay73 8 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r25,fg73r98,fg73r73,fg73r99,fg73r86,fg73r100,fg73r101,fg73r102,fg73r103,fg73r104],[1,6,14,6,2,-6,12,2,6,16]⟩,⟨[fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r65,fg73r110,fg73r111,fg73r56,fg73r112],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[fg73r38,fg73r84,fg73r74,fg73r65,fg73r59,fg73r113,fg73r114,fg73r77,fg73r108,fg73r115],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[fg73r116,fg73r117,fg73r118,fg73r67,fg73r73,fg73r65,fg73r119,fg73r111,fg73r120,fg73r121],[16,6,-6,2,6,14,2,12,6,1]⟩]
private theorem fg73k7:WidePrice73.allOkay73 9 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r122,fg73r123,fg73r124,fg73r125,fg73r126,fg73r127,fg73r67,fg73r128,fg73r129,fg73r130],[1,-4676,7424,2816,274,772707852288,2816,305,164,104]⟩,⟨[fg73r122,fg73r123,fg73r124,fg73r125,fg73r126,fg73r127,fg73r67,fg73r128,fg73r129,fg73r131],[1,-4676,7424,2816,274,772707852288,2816,305,164,104]⟩,⟨[fg73r122,fg73r67,fg73r126,fg73r124,fg73r125,fg73r132,fg73r133,fg73r134,fg73r135,fg73r136],[1,2816,274,7424,2816,305,164,104,772707852288,-1169]⟩,⟨[fg73r122,fg73r67,fg73r126,fg73r124,fg73r125,fg73r132,fg73r133,fg73r131,fg73r135,fg73r136],[1,2816,274,7424,2816,305,164,104,772707852288,-1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r133,fg73r134,fg73r136],[1,7424,2816,274,5632,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r133,fg73r131,fg73r136],[1,7424,2816,274,5632,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r140,fg73r141,fg73r142,fg73r38,fg73r126,fg73r124,fg73r127,fg73r139,fg73r132,fg73r133,fg73r134,fg73r136],[1,2816,2816,2816,5632,274,7424,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r140,fg73r141,fg73r142,fg73r38,fg73r126,fg73r124,fg73r127,fg73r139,fg73r132,fg73r133,fg73r131,fg73r136],[1,2816,2816,2816,5632,274,7424,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r137,fg73r124,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r133,fg73r134,fg73r136],[1,2816,7424,274,5632,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r137,fg73r124,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r133,fg73r131,fg73r136],[1,2816,7424,274,5632,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r126,fg73r67,fg73r127,fg73r125,fg73r132,fg73r133,fg73r134,fg73r136],[1,7424,274,2816,772707852288,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r126,fg73r67,fg73r127,fg73r125,fg73r132,fg73r133,fg73r131,fg73r136],[1,7424,274,2816,772707852288,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r125,fg73r124,fg73r126,fg73r127,fg73r67,fg73r132,fg73r133,fg73r134,fg73r136],[1,2816,7424,274,772707852288,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r125,fg73r124,fg73r126,fg73r127,fg73r67,fg73r132,fg73r133,fg73r131,fg73r136],[1,2816,7424,274,772707852288,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r127,fg73r139,fg73r132,fg73r133,fg73r138,fg73r134,fg73r136],[1,7424,2816,274,772707850880,1408,305,164,5632,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r127,fg73r139,fg73r132,fg73r133,fg73r138,fg73r131,fg73r136],[1,7424,2816,274,772707850880,1408,305,164,5632,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r126,fg73r127,fg73r125,fg73r67,fg73r132,fg73r133,fg73r134,fg73r136],[1,7424,274,772707852288,2816,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r126,fg73r127,fg73r125,fg73r67,fg73r132,fg73r133,fg73r131,fg73r136],[1,7424,274,772707852288,2816,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r127,fg73r142,fg73r141,fg73r126,fg73r38,fg73r139,fg73r140,fg73r132,fg73r133,fg73r134,fg73r136],[1,7424,772707850880,2816,2816,274,5632,1408,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r127,fg73r142,fg73r141,fg73r126,fg73r38,fg73r139,fg73r140,fg73r132,fg73r133,fg73r131,fg73r136],[1,7424,772707850880,2816,2816,274,5632,1408,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r67,fg73r126,fg73r124,fg73r125,fg73r132,fg73r143,fg73r144,fg73r135,fg73r145],[1,2816,274,7424,2816,305,164,104,772707852288,-1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r143,fg73r144,fg73r145],[1,7424,2816,274,5632,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r140,fg73r141,fg73r142,fg73r38,fg73r126,fg73r124,fg73r127,fg73r139,fg73r132,fg73r143,fg73r144,fg73r145],[1,2816,2816,2816,5632,274,7424,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r137,fg73r124,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r143,fg73r144,fg73r145],[1,2816,7424,274,5632,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r142,fg73r140,fg73r124,fg73r126,fg73r38,fg73r141,fg73r127,fg73r139,fg73r132,fg73r143,fg73r144,fg73r145],[1,2816,2816,7424,274,5632,2816,772707850880,1408,305,164,104,-1169]⟩,⟨[fg73r122,fg73r125,fg73r124,fg73r126,fg73r127,fg73r67,fg73r132,fg73r143,fg73r144,fg73r145],[1,2816,7424,274,772707852288,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r127,fg73r139,fg73r132,fg73r143,fg73r138,fg73r144,fg73r145],[1,7424,2816,274,772707850880,1408,305,164,5632,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r126,fg73r67,fg73r127,fg73r125,fg73r132,fg73r143,fg73r144,fg73r145],[1,7424,274,2816,772707852288,2816,305,164,104,-1169]⟩,⟨[fg73r122,fg73r124,fg73r140,fg73r142,fg73r141,fg73r126,fg73r38,fg73r139,fg73r127,fg73r132,fg73r143,fg73r144,fg73r145],[1,7424,2816,2816,2816,274,5632,1408,772707850880,305,164,104,-1169]⟩,⟨[fg73r122,fg73r67,fg73r126,fg73r124,fg73r125,fg73r132,fg73r146,fg73r144,fg73r135,fg73r147],[1,2816,274,7424,2816,305,164,104,772707852288,1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r146,fg73r144,fg73r147],[1,7424,2816,274,5632,772707850880,1408,305,164,104,1169]⟩,⟨[fg73r122,fg73r140,fg73r141,fg73r142,fg73r38,fg73r126,fg73r124,fg73r127,fg73r139,fg73r132,fg73r146,fg73r144,fg73r147],[1,2816,2816,2816,5632,274,7424,772707850880,1408,305,164,104,1169]⟩]
private theorem fg73k8:WidePrice73.allOkay73 13 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r122,fg73r137,fg73r124,fg73r126,fg73r138,fg73r127,fg73r139,fg73r132,fg73r146,fg73r144,fg73r147],[1,2816,7424,274,5632,772707850880,1408,305,164,104,1169]⟩,⟨[fg73r122,fg73r142,fg73r140,fg73r124,fg73r126,fg73r38,fg73r141,fg73r127,fg73r139,fg73r132,fg73r146,fg73r144,fg73r147],[1,2816,2816,7424,274,5632,2816,772707850880,1408,305,164,104,1169]⟩,⟨[fg73r122,fg73r125,fg73r124,fg73r126,fg73r127,fg73r67,fg73r132,fg73r146,fg73r144,fg73r147],[1,2816,7424,274,772707852288,2816,305,164,104,1169]⟩,⟨[fg73r122,fg73r124,fg73r137,fg73r126,fg73r127,fg73r139,fg73r132,fg73r146,fg73r138,fg73r144,fg73r147],[1,7424,2816,274,772707850880,1408,305,164,5632,104,1169]⟩,⟨[fg73r122,fg73r124,fg73r139,fg73r142,fg73r141,fg73r126,fg73r38,fg73r127,fg73r140,fg73r132,fg73r146,fg73r144,fg73r147],[1,7424,1408,2816,2816,274,5632,772707850880,2816,305,164,104,1169]⟩,⟨[fg73r122,fg73r140,fg73r148,fg73r149,fg73r126,fg73r38,fg73r150,fg73r127,fg73r139,fg73r132,fg73r151,fg73r144,fg73r152],[1,5632,2816,4608,274,2816,7424,772707850880,1408,305,164,104,899]⟩,⟨[fg73r122,fg73r140,fg73r148,fg73r149,fg73r126,fg73r38,fg73r150,fg73r127,fg73r139,fg73r132,fg73r151,fg73r131,fg73r152],[1,5632,2816,4608,274,2816,7424,772707850880,1408,305,164,104,899]⟩,⟨[fg73r122,fg73r140,fg73r148,fg73r149,fg73r126,fg73r38,fg73r150,fg73r127,fg73r139,fg73r132,fg73r151,fg73r153,fg73r154],[1,5632,2816,4608,274,2816,7424,772707850880,1408,305,164,104,899]⟩]
private theorem fg73k9:WidePrice73.allOkay73 13 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r122,fg73r155,fg73r137,fg73r149,fg73r126,fg73r156,fg73r127,fg73r139,fg73r132,fg73r133,fg73r138,fg73r134,fg73r136],[1,7424,2816,7424,274,7424,772707850880,1408,305,164,20480,104,-3025]⟩,⟨[fg73r122,fg73r155,fg73r137,fg73r149,fg73r126,fg73r156,fg73r127,fg73r139,fg73r132,fg73r133,fg73r138,fg73r131,fg73r136],[1,7424,2816,7424,274,7424,772707850880,1408,305,164,20480,104,-3025]⟩,⟨[fg73r122,fg73r38,fg73r140,fg73r142,fg73r141,fg73r126,fg73r156,fg73r139,fg73r127,fg73r132,fg73r133,fg73r157,fg73r134,fg73r136],[1,27904,10240,17664,10240,274,7424,1408,772707850880,305,164,7424,104,-3025]⟩,⟨[fg73r122,fg73r38,fg73r140,fg73r142,fg73r141,fg73r126,fg73r156,fg73r139,fg73r127,fg73r132,fg73r133,fg73r157,fg73r131,fg73r136],[1,27904,10240,17664,10240,274,7424,1408,772707850880,305,164,7424,104,-3025]⟩,⟨[fg73r122,fg73r155,fg73r137,fg73r149,fg73r126,fg73r156,fg73r127,fg73r139,fg73r132,fg73r143,fg73r138,fg73r144,fg73r145],[1,7424,2816,7424,274,7424,772707850880,1408,305,164,20480,104,-3025]⟩,⟨[fg73r122,fg73r38,fg73r139,fg73r142,fg73r141,fg73r126,fg73r156,fg73r140,fg73r127,fg73r132,fg73r143,fg73r157,fg73r144,fg73r145],[1,27904,1408,17664,10240,274,7424,10240,772707850880,305,164,7424,104,-3025]⟩,⟨[fg73r122,fg73r155,fg73r137,fg73r149,fg73r126,fg73r156,fg73r127,fg73r139,fg73r132,fg73r146,fg73r138,fg73r144,fg73r147],[1,7424,2816,7424,274,7424,772707850880,1408,305,164,20480,104,3025]⟩,⟨[fg73r122,fg73r38,fg73r139,fg73r142,fg73r141,fg73r126,fg73r156,fg73r140,fg73r127,fg73r132,fg73r146,fg73r157,fg73r144,fg73r147],[1,27904,1408,17664,10240,274,7424,10240,772707850880,305,164,7424,104,3025]⟩,⟨[fg73r158,fg73r38,fg73r159,fg73r160,fg73r161,fg73r162,fg73r126,fg73r56,fg73r149,fg73r127,fg73r139,fg73r163,fg73r164,fg73r165,fg73r166],[1,13764,3596,17360,5084,780,274,780,7120,772707850880,1408,305,164,104,4080]⟩,⟨[fg73r158,fg73r162,fg73r136,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r159,fg73r127,fg73r139,fg73r163,fg73r167,fg73r165,fg73r166],[3,7424,205,1024,15872,822,7424,30720,15872,2318123552640,4224,915,492,312,22408]⟩,⟨[fg73r158,fg73r168,fg73r136,fg73r160,fg73r169,fg73r170,fg73r56,fg73r38,fg73r127,fg73r139,fg73r163,fg73r167,fg73r162,fg73r165,fg73r65],[3,822,205,31744,15872,8514,7424,31744,2318123552640,4224,915,492,7424,312,14848]⟩,⟨[fg73r158,fg73r162,fg73r160,fg73r126,fg73r171,fg73r172,fg73r56,fg73r65,fg73r38,fg73r127,fg73r139,fg73r129,fg73r173,fg73r165,fg73r174],[3,7424,31744,822,6536,9336,7424,5512,31744,2318123552640,4224,915,492,312,1271]⟩,⟨[fg73r158,fg73r175,fg73r176,fg73r160,fg73r149,fg73r172,fg73r56,fg73r168,fg73r38,fg73r127,fg73r139,fg73r163,fg73r173,fg73r165,fg73r147],[1,7336,22,20392,10130,2838,22,274,27728,772707850880,1408,305,164,104,1650]⟩,⟨[fg73r158,fg73r175,fg73r176,fg73r160,fg73r149,fg73r172,fg73r56,fg73r139,fg73r168,fg73r127,fg73r38,fg73r163,fg73r144,fg73r165,fg73r177],[1,7336,22,20392,10130,2838,22,1408,274,772707850880,27728,305,164,104,1158]⟩,⟨[fg73r158,fg73r175,fg73r176,fg73r160,fg73r149,fg73r172,fg73r56,fg73r127,fg73r168,fg73r38,fg73r139,fg73r163,fg73r167,fg73r165,fg73r178],[1,7336,22,20392,10130,2838,22,772707850880,274,27728,1408,305,164,104,1158]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r180,fg73r38,fg73r170,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r168,fg73r182,fg73r183,fg73r184],[3,1280,820,3072,30720,8514,1280,30720,2318123552640,4224,312,822,915,12800,492]⟩,⟨[fg73r158,fg73r127,fg73r162,fg73r168,fg73r170,fg73r56,fg73r138,fg73r185,fg73r186,fg73r139,fg73r129,fg73r187,fg73r165,fg73r188],[3,2318123552640,7424,822,8514,7424,31744,30720,46592,4224,915,492,312,205]⟩,⟨[fg73r158,fg73r168,fg73r189,fg73r127,fg73r170,fg73r56,fg73r138,fg73r65,fg73r139,fg73r129,fg73r187,fg73r162,fg73r165,fg73r188],[3,822,15872,2318123552640,8514,7424,31744,46592,4224,915,492,7424,312,205]⟩,⟨[fg73r158,fg73r190,fg73r138,fg73r170,fg73r56,fg73r168,fg73r58,fg73r162,fg73r127,fg73r139,fg73r163,fg73r131,fg73r191,fg73r192],[3,30720,31744,8514,7424,822,15872,7424,2318123552640,4224,915,492,205,312]⟩,⟨[fg73r158,fg73r65,fg73r38,fg73r58,fg73r193,fg73r170,fg73r138,fg73r168,fg73r127,fg73r139,fg73r163,fg73r131,fg73r192,fg73r191],[1,10240,7424,2816,7424,2838,20480,274,772707850880,1408,305,164,104,687]⟩]
private theorem fg73k10:WidePrice73.allOkay73 14 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r158,fg73r194,fg73r195,fg73r160,fg73r162,fg73r196,fg73r126,fg73r56,fg73r65,fg73r38,fg73r127,fg73r139,fg73r163,fg73r164,fg73r165,fg73r166],[5,527,15872,31744,17664,15872,1370,17664,19456,15872,3863539254400,7040,1525,820,520,16184]⟩,⟨[fg73r158,fg73r166,fg73r136,fg73r197,fg73r141,fg73r162,fg73r126,fg73r56,fg73r198,fg73r195,fg73r127,fg73r67,fg73r163,fg73r167,fg73r165,fg73r199],[5,16184,2987,51200,15872,17664,1370,17664,15872,15872,3863539261440,33536,1525,820,520,51200]⟩,⟨[fg73r158,fg73r38,fg73r136,fg73r200,fg73r196,fg73r195,fg73r160,fg73r56,fg73r162,fg73r65,fg73r127,fg73r139,fg73r163,fg73r167,fg73r165,fg73r201],[5,15872,2987,-1370,15872,15872,31744,17664,17664,19456,3863539254400,7040,1525,820,520,-17554]⟩,⟨[fg73r158,fg73r202,fg73r65,fg73r162,fg73r196,fg73r195,fg73r136,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r163,fg73r167,fg73r165,fg73r203],[15,1370,58368,52992,47616,47616,8961,52992,95232,47616,11590617763200,21120,4575,2460,1560,-51292]⟩,⟨[fg73r158,fg73r136,fg73r65,fg73r162,fg73r196,fg73r204,fg73r195,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r163,fg73r167,fg73r165,fg73r205],[5,2987,19456,17664,15872,1370,15872,17664,31744,15872,3863539254400,7040,1525,820,520,16184]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r207,fg73r208,fg73r209,fg73r162,fg73r165,fg73r166],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,7021,492,915,7424,312,22408]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r207,fg73r162,fg73r210,fg73r211],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,492,7936,7424,312,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r207,fg73r162,fg73r182],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,312,22408,492,7936,7424,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r207,fg73r206,fg73r162,fg73r210,fg73r211],[3,820,1024,822,7424,15872,30720,2318123552640,4224,22408,492,7936,7936,7424,312,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r207,fg73r206,fg73r162,fg73r182],[3,820,1024,822,7424,15872,30720,2318123552640,4224,312,22408,492,7936,7936,7424,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r207,fg73r208,fg73r162,fg73r165,fg73r209,fg73r166],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,7021,492,7424,312,915,22408]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r207,fg73r162,fg73r210,fg73r206,fg73r211],[3,820,1024,822,7424,15872,30720,2318123552640,4224,22408,492,7936,7424,312,7936,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r207,fg73r162,fg73r206,fg73r182],[3,820,1024,822,7424,15872,30720,2318123552640,4224,312,22408,492,7936,7424,7936,915]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r160,fg73r126,fg73r56,fg73r38,fg73r127,fg73r139,fg73r166,fg73r208,fg73r182,fg73r206,fg73r162,fg73r165,fg73r207],[3,1024,820,30720,822,7424,15872,2318123552640,4224,22408,492,915,7936,7424,312,7936]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r182,fg73r207,fg73r162,fg73r165,fg73r206],[3,1024,820,822,7424,15872,30720,2318123552640,4224,22408,492,915,7936,7424,312,7936]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r182,fg73r207,fg73r162,fg73r210,fg73r206],[3,1024,820,822,7424,15872,30720,2318123552640,4224,22408,492,915,7936,7424,312,7936]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r182,fg73r207,fg73r162,fg73r206],[3,1024,820,822,7424,15872,30720,2318123552640,4224,312,22408,492,915,7936,7424,7936]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r207,fg73r162,fg73r165,fg73r211],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,492,7936,7424,312,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r182,fg73r207,fg73r162,fg73r165],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,492,915,7936,7424,312]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r208,fg73r207,fg73r206,fg73r210,fg73r211],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,22408,492,7936,7936,312,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r207,fg73r206,fg73r182],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,312,22408,492,7936,7936,915]⟩,⟨[fg73r158,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r207,fg73r162,fg73r179,fg73r182],[3,1024,7936,822,7424,15872,30720,2318123552640,4224,312,22408,492,7936,7424,820,915]⟩,⟨[fg73r158,fg73r162,fg73r141,fg73r38,fg73r179,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r207,fg73r206,fg73r182],[3,7424,1024,15872,820,822,7424,30720,2318123552640,4224,312,22408,492,7936,7936,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r213,fg73r166,fg73r210,fg73r211],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,492,7936,22408,312,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r213,fg73r210,fg73r211],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,492,22408,7936,312,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r213,fg73r182],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,312,492,22408,7936,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r207,fg73r162,fg73r165,fg73r211],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,492,22408,7936,7424,312,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r207,fg73r162,fg73r210,fg73r211],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,492,22408,7936,7424,312,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r207,fg73r162,fg73r182],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,312,492,22408,7936,7424,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r213,fg73r166,fg73r206,fg73r210,fg73r211],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,492,7936,22408,7936,312,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r206,fg73r210,fg73r213,fg73r211],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,492,22408,7936,312,7936,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r206,fg73r213,fg73r182],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,312,492,22408,7936,7936,915]⟩]
private theorem fg73k11:WidePrice73.allOkay73 15 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r162,fg73r165,fg73r207,fg73r211],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,492,22408,7424,312,7936,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r213,fg73r166,fg73r210,fg73r206,fg73r211],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,492,7936,22408,312,7936,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r213,fg73r210,fg73r206,fg73r211],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,492,22408,7936,312,7936,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r213,fg73r206,fg73r182],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,312,492,22408,7936,7936,915]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r182,fg73r206,fg73r162,fg73r165,fg73r207],[3,1024,820,15872,822,7424,30720,2318123552640,4224,492,22408,915,7936,7424,312,7936]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r182,fg73r206,fg73r162,fg73r210,fg73r213],[3,1024,820,15872,822,7424,30720,2318123552640,4224,492,22408,915,7936,7424,312,7936]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r182,fg73r207,fg73r206,fg73r162,fg73r165],[3,1024,820,822,7424,15872,30720,2318123552640,4224,492,22408,915,7936,7936,7424,312]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r182,fg73r213,fg73r162,fg73r210,fg73r206],[3,1024,820,822,7424,15872,30720,2318123552640,4224,492,22408,915,7936,7424,312,7936]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r182,fg73r213,fg73r162,fg73r206],[3,1024,820,822,7424,15872,30720,2318123552640,4224,312,492,22408,915,7936,7424,7936]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r207,fg73r162,fg73r165,fg73r206,fg73r211],[3,820,1024,822,7424,15872,30720,2318123552640,4224,492,22408,7936,7424,312,7936,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r207,fg73r162,fg73r210,fg73r206,fg73r211],[3,820,1024,822,7424,15872,30720,2318123552640,4224,492,22408,7936,7424,312,7936,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r207,fg73r162,fg73r206,fg73r182],[3,820,1024,822,7424,15872,30720,2318123552640,4224,312,492,22408,7936,7424,7936,915]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r182,fg73r207,fg73r162,fg73r165],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,492,22408,915,7936,7424,312]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r182,fg73r213,fg73r210],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,492,22408,915,7936,312]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r206,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r207,fg73r165,fg73r211],[3,7424,820,1024,15872,7936,822,7424,30720,2318123552640,4224,492,22408,7936,312,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r212,fg73r213,fg73r166,fg73r206,fg73r210,fg73r211],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,492,7936,22408,7936,312,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r212,fg73r166,fg73r213,fg73r206,fg73r210,fg73r211],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,492,22408,7936,7936,312,915]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r213,fg73r206,fg73r182],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,312,492,22408,7936,7936,915]⟩,⟨[fg73r158,fg73r162,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r213,fg73r179,fg73r182],[3,7424,7936,1024,822,7424,15872,31744,2318123552640,4224,312,492,22408,7936,820,915]⟩,⟨[fg73r158,fg73r162,fg73r141,fg73r38,fg73r179,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r213,fg73r206,fg73r182],[3,7424,1024,15872,820,822,7424,30720,2318123552640,4224,312,492,22408,7936,7936,915]⟩,⟨[fg73r158,fg73r162,fg73r214,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r206,fg73r184],[3,7424,7936,820,1024,822,7424,15872,31744,2318123552640,4224,312,22408,915,7936,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r211,fg73r162,fg73r165,fg73r207,fg73r184],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,915,7424,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r211,fg73r213,fg73r210,fg73r184],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,22408,915,7936,312,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r211,fg73r207,fg73r162,fg73r165,fg73r184],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,915,7936,7424,312,492]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r162,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r206,fg73r165,fg73r207,fg73r184],[3,1024,820,7424,822,7424,15872,30720,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r162,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r206,fg73r210,fg73r213,fg73r184],[3,1024,820,7424,822,7424,15872,30720,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r206,fg73r162,fg73r165,fg73r184],[3,1024,820,822,7424,15872,30720,2318123552640,4224,22408,915,7936,7936,7424,312,492]⟩,⟨[fg73r158,fg73r141,fg73r179,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r213,fg73r206,fg73r162,fg73r210,fg73r184],[3,1024,820,822,7424,15872,30720,2318123552640,4224,22408,915,7936,7936,7424,312,492]⟩,⟨[fg73r158,fg73r162,fg73r214,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r210,fg73r206,fg73r184],[3,7424,7936,820,1024,822,7424,15872,31744,2318123552640,4224,22408,915,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r206,fg73r211,fg73r207,fg73r165,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,22408,7936,915,7936,312,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r206,fg73r211,fg73r213,fg73r210,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,22408,7936,915,7936,312,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r214,fg73r206,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,312,22408,915,7936,7936,492]⟩]
private theorem fg73k12:WidePrice73.allOkay73 15 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r158,fg73r162,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r214,fg73r179,fg73r184],[3,7424,7936,1024,822,7424,15872,31744,2318123552640,4224,312,22408,915,7936,820,492]⟩,⟨[fg73r158,fg73r162,fg73r141,fg73r38,fg73r179,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r214,fg73r206,fg73r184],[3,7424,1024,15872,820,822,7424,30720,2318123552640,4224,312,22408,915,7936,7936,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r162,fg73r165,fg73r184],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,915,7936,7424,312,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r162,fg73r210,fg73r184],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,915,7936,7424,312,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r207,fg73r162,fg73r184],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,312,22408,915,7936,7424,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r213,fg73r210,fg73r184],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,22408,915,7936,312,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r213,fg73r184],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,312,22408,915,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r214,fg73r184],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,312,22408,915,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r210,fg73r213,fg73r184],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,22408,915,312,7936,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r162,fg73r165,fg73r207,fg73r184],[3,820,1024,7936,822,7424,15872,30720,2318123552640,4224,22408,915,7424,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r206,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r214,fg73r210,fg73r184],[3,7424,820,7936,1024,822,7424,15872,31744,2318123552640,4224,22408,915,7936,312,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r162,fg73r165,fg73r206,fg73r184],[3,820,1024,822,7424,15872,30720,2318123552640,4224,22408,915,7936,7424,312,7936,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r162,fg73r210,fg73r206,fg73r184],[3,820,1024,822,7424,15872,30720,2318123552640,4224,22408,915,7936,7424,312,7936,492]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r207,fg73r162,fg73r206,fg73r184],[3,820,1024,822,7424,15872,30720,2318123552640,4224,312,22408,915,7936,7424,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r213,fg73r210,fg73r206,fg73r184],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r213,fg73r206,fg73r184],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,312,22408,915,7936,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r214,fg73r210,fg73r206,fg73r184],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r149,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r214,fg73r206,fg73r184],[3,7424,820,1024,822,7424,15872,31744,2318123552640,4224,312,22408,915,7936,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r165,fg73r206,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r210,fg73r206,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r207,fg73r206,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,312,22408,915,7936,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r206,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r207,fg73r165,fg73r184],[3,7424,820,1024,15872,7936,822,7424,30720,2318123552640,4224,22408,915,7936,312,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r213,fg73r210,fg73r206,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r213,fg73r206,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,312,22408,915,7936,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r206,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r213,fg73r210,fg73r184],[3,7424,820,1024,15872,7936,822,7424,30720,2318123552640,4224,22408,915,7936,312,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r214,fg73r210,fg73r206,fg73r184],[3,7424,820,1024,15872,822,7424,30720,2318123552640,4224,22408,915,7936,312,7936,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r206,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r182,fg73r214,fg73r210,fg73r184],[3,7424,820,1024,15872,7936,822,7424,30720,2318123552640,4224,22408,915,7936,312,492]⟩,⟨[fg73r158,fg73r215,fg73r198,fg73r67,fg73r127,fg73r160,fg73r162,fg73r126,fg73r56,fg73r216,fg73r166,fg73r217,fg73r129,fg73r218,fg73r210,fg73r145],[1,5888,4352,10240,772707852288,10240,5888,274,5888,17664,5592,-4352,305,164,104,1775]⟩,⟨[fg73r158,fg73r217,fg73r219,fg73r198,fg73r149,fg73r126,fg73r56,fg73r220,fg73r166,fg73r221,fg73r127,fg73r67,fg73r163,fg73r222,fg73r210,fg73r223],[1,-14912,1856,13056,13056,274,3712,16768,26712,25152,772707852288,36352,305,164,104,3951]⟩,⟨[fg73r158,fg73r65,fg73r224,fg73r217,fg73r56,fg73r198,fg73r135,fg73r170,fg73r38,fg73r168,fg73r163,fg73r222,fg73r160,fg73r210,fg73r162,fg73r223],[9,50176,33536,-8448,25088,8448,6954370670592,8646,67072,2466,2745,1476,75520,936,25088,2023]⟩,⟨[fg73r158,fg73r224,fg73r217,fg73r38,fg73r65,fg73r170,fg73r223,fg73r160,fg73r127,fg73r139,fg73r163,fg73r222,fg73r225,fg73r210,fg73r168],[1,17664,7424,27904,7424,17686,-1169,20480,772707850880,1408,305,164,7424,104,274]⟩,⟨[fg73r158,fg73r127,fg73r160,fg73r226,fg73r162,fg73r223,fg73r170,fg73r56,fg73r217,fg73r168,fg73r139,fg73r163,fg73r222,fg73r38,fg73r210,fg73r227],[1,772707850880,10240,4864,2560,111,2326,2560,-256,274,1408,305,164,9984,104,256]⟩]
private theorem fg73k13:WidePrice73.allOkay73 15 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r158,fg73r217,fg73r189,fg73r127,fg73r38,fg73r170,fg73r228,fg73r160,fg73r168,fg73r139,fg73r129,fg73r187,fg73r229,fg73r165,fg73r188],[1,7424,17664,772707850880,35328,17686,-7424,27904,274,1408,305,164,7424,104,-1169]⟩,⟨[fg73r158,fg73r216,fg73r162,fg73r230,fg73r196,fg73r217,fg73r126,fg73r56,fg73r166,fg73r160,fg73r127,fg73r139,fg73r163,fg73r131,fg73r192,fg73r191],[1,13312,5888,11776,10240,-10240,274,5888,17368,10240,772707850880,1408,305,164,104,1775]⟩,⟨[fg73r158,fg73r160,fg73r217,fg73r38,fg73r162,fg73r229,fg73r126,fg73r228,fg73r56,fg73r166,fg73r127,fg73r139,fg73r163,fg73r131,fg73r192,fg73r191],[5,51200,-15872,35328,17664,-15872,1370,-19456,17664,16184,3863539254400,7040,1525,820,520,2987]⟩,⟨[fg73r158,fg73r38,fg73r231,fg73r232,fg73r170,fg73r160,fg73r168,fg73r217,fg73r233,fg73r129,fg73r144,fg73r198,fg73r210,fg73r135,fg73r234],[3,35328,4864,6400,17730,37120,822,17408,3072,915,492,1792,312,2318123556864,-3507]⟩,⟨[fg73r158,fg73r198,fg73r141,fg73r235,fg73r232,fg73r126,fg73r166,fg73r149,fg73r127,fg73r67,fg73r129,fg73r144,fg73r236,fg73r210,fg73r234],[3,52992,8448,22272,10240,822,31624,56576,2318123556864,150528,915,492,75264,312,-3507]⟩,⟨[fg73r158,fg73r217,fg73r138,fg73r65,fg73r38,fg73r170,fg73r235,fg73r168,fg73r127,fg73r139,fg73r129,fg73r144,fg73r237,fg73r210,fg73r234],[1,3712,20480,13056,7424,10262,3712,274,772707850880,1408,305,164,6528,104,-1169]⟩,⟨[fg73r158,fg73r217,fg73r231,fg73r228,fg73r38,fg73r170,fg73r160,fg73r168,fg73r127,fg73r139,fg73r129,fg73r144,fg73r229,fg73r210,fg73r234],[1,1536,5888,-13312,11776,5910,10240,274,772707850880,1408,305,164,1536,104,-1169]⟩,⟨[fg73r158,fg73r168,fg73r196,fg73r232,fg73r170,fg73r38,fg73r238,fg73r138,fg73r127,fg73r139,fg73r129,fg73r144,fg73r217,fg73r210,fg73r234],[3,822,4224,8832,17730,22144,13184,74624,2318123552640,4224,915,492,22272,312,-3507]⟩,⟨[fg73r158,fg73r65,fg73r166,fg73r239,fg73r138,fg73r38,fg73r126,fg73r217,fg73r240,fg73r127,fg73r139,fg73r129,fg73r144,fg73r234,fg73r210],[1,13056,2520,2816,20480,7424,274,-2816,13056,772707850880,1408,305,164,2095,104]⟩,⟨[fg73r158,fg73r240,fg73r217,fg73r160,fg73r239,fg73r234,fg73r126,fg73r138,fg73r127,fg73r139,fg73r129,fg73r144,fg73r38,fg73r210,fg73r166],[1,13056,-2816,13056,2816,2095,274,7424,772707850880,1408,305,164,20480,104,2520]⟩,⟨[fg73r158,fg73r38,fg73r231,fg73r160,fg73r170,fg73r232,fg73r168,fg73r217,fg73r233,fg73r163,fg73r241,fg73r198,fg73r165,fg73r135,fg73r178],[3,35328,4864,37120,17730,6400,822,17408,3072,915,492,1792,312,2318123556864,3507]⟩,⟨[fg73r158,fg73r232,fg73r141,fg73r235,fg73r198,fg73r126,fg73r166,fg73r149,fg73r127,fg73r67,fg73r163,fg73r241,fg73r236,fg73r165,fg73r178],[3,10240,8448,22272,52992,822,31624,56576,2318123556864,150528,915,492,75264,312,3507]⟩,⟨[fg73r158,fg73r235,fg73r138,fg73r168,fg73r65,fg73r170,fg73r38,fg73r217,fg73r127,fg73r139,fg73r163,fg73r241,fg73r237,fg73r165,fg73r178],[1,3712,20480,274,13056,10262,7424,3712,772707850880,1408,305,164,6528,104,1169]⟩,⟨[fg73r158,fg73r160,fg73r231,fg73r168,fg73r228,fg73r170,fg73r38,fg73r217,fg73r127,fg73r139,fg73r163,fg73r241,fg73r229,fg73r165,fg73r178],[1,10240,5888,274,-13312,5910,11776,1536,772707850880,1408,305,164,1536,104,1169]⟩,⟨[fg73r158,fg73r168,fg73r196,fg73r232,fg73r170,fg73r38,fg73r238,fg73r138,fg73r127,fg73r139,fg73r163,fg73r241,fg73r217,fg73r165,fg73r178],[3,822,4224,8832,17730,22144,13184,74624,2318123552640,4224,915,492,22272,312,3507]⟩,⟨[fg73r158,fg73r65,fg73r166,fg73r239,fg73r38,fg73r126,fg73r217,fg73r242,fg73r127,fg73r139,fg73r163,fg73r241,fg73r138,fg73r165,fg73r243],[1,13056,2520,2816,7424,274,-2816,13056,772707850880,1408,305,164,20480,104,2095]⟩,⟨[fg73r158,fg73r217,fg73r160,fg73r239,fg73r242,fg73r126,fg73r243,fg73r138,fg73r127,fg73r139,fg73r163,fg73r241,fg73r38,fg73r165,fg73r166],[1,-2816,13056,2816,13056,274,2095,7424,772707850880,1408,305,164,20480,104,2520]⟩,⟨[fg73r158,fg73r38,fg73r231,fg73r160,fg73r170,fg73r168,fg73r217,fg73r232,fg73r233,fg73r163,fg73r167,fg73r198,fg73r165,fg73r135,fg73r244],[3,35328,4864,37120,17730,822,17408,6400,3072,915,492,1792,312,2318123556864,3507]⟩,⟨[fg73r158,fg73r217,fg73r160,fg73r235,fg73r65,fg73r170,fg73r168,fg73r38,fg73r231,fg73r127,fg73r139,fg73r163,fg73r167,fg73r165,fg73r244],[1,1536,3072,1536,5632,5910,274,6144,4352,772707850880,1408,305,164,104,1169]⟩,⟨[fg73r158,fg73r160,fg73r168,fg73r238,fg73r38,fg73r170,fg73r231,fg73r232,fg73r127,fg73r139,fg73r163,fg73r167,fg73r217,fg73r165,fg73r244],[1,9856,274,640,11136,5910,2816,1536,772707850880,1408,305,164,4608,104,1169]⟩,⟨[fg73r158,fg73r232,fg73r245,fg73r217,fg73r239,fg73r170,fg73r38,fg73r168,fg73r127,fg73r139,fg73r163,fg73r167,fg73r160,fg73r165,fg73r244],[1,4352,768,10240,2816,5910,12544,274,772707850880,1408,305,164,19712,104,1169]⟩,⟨[fg73r158,fg73r38,fg73r168,fg73r239,fg73r245,fg73r170,fg73r217,fg73r232,fg73r127,fg73r139,fg73r163,fg73r167,fg73r160,fg73r165,fg73r244],[1,12544,274,2816,768,5910,10240,4352,772707850880,1408,305,164,19712,104,1169]⟩,⟨[fg73r158,fg73r38,fg73r217,fg73r65,fg73r200,fg73r196,fg73r246,fg73r56,fg73r160,fg73r162,fg73r127,fg73r139,fg73r163,fg73r187,fg73r210,fg73r201],[5,15872,-15872,19456,-1370,15872,2987,17664,31744,17664,3863539254400,7040,1525,820,520,-17554]⟩,⟨[fg73r158,fg73r162,fg73r198,fg73r200,fg73r217,fg73r65,fg73r56,fg73r201,fg73r160,fg73r127,fg73r67,fg73r129,fg73r187,fg73r210,fg73r247],[5,17664,15872,-1370,-15872,35328,17664,-17554,15872,3863539261440,33536,1525,820,520,2987]⟩,⟨[fg73r158,fg73r248,fg73r38,fg73r232,fg73r200,fg73r160,fg73r217,fg73r65,fg73r201,fg73r231,fg73r127,fg73r139,fg73r163,fg73r187,fg73r210],[1,1169,9216,1536,-274,9216,4608,2560,5910,2816,772707850880,1408,305,164,104]⟩,⟨[fg73r158,fg73r38,fg73r202,fg73r65,fg73r249,fg73r196,fg73r217,fg73r56,fg73r160,fg73r162,fg73r127,fg73r139,fg73r163,fg73r187,fg73r210,fg73r203],[15,47616,1370,58368,8961,47616,-47616,52992,95232,52992,11590617763200,21120,4575,2460,1560,-51292]⟩,⟨[fg73r158,fg73r202,fg73r38,fg73r198,fg73r65,fg73r217,fg73r231,fg73r56,fg73r160,fg73r196,fg73r127,fg73r162,fg73r129,fg73r187,fg73r210,fg73r203],[3,274,1928,2816,24048,-4744,5974,7014,6672,1928,2318123556864,7014,915,492,312,-700]⟩,⟨[fg73r158,fg73r250,fg73r203,fg73r38,fg73r232,fg73r217,fg73r160,fg73r65,fg73r168,fg73r231,fg73r127,fg73r139,fg73r163,fg73r187,fg73r210],[1,1169,5910,9216,1536,4608,9216,2560,274,2816,772707850880,1408,305,164,104]⟩,⟨[fg73r158,fg73r38,fg73r217,fg73r65,fg73r196,fg73r204,fg73r232,fg73r56,fg73r160,fg73r162,fg73r127,fg73r139,fg73r163,fg73r187,fg73r210,fg73r205],[3,25653,1230,323,7731,822,2987,7014,33384,7014,2318123552640,4224,915,492,312,152]⟩]
private theorem fg73k14:WidePrice73.allOkay73 15 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r208,fg73r251,fg73r252,fg73r210,fg73r211],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,16184,820,3968,3968,520,1525]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r251,fg73r252,fg73r182],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,16184,820,3968,3968,1525]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r208,fg73r251,fg73r198,fg73r165,fg73r252,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,2460,11904,14080,1560,11904,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r208,fg73r251,fg73r198,fg73r210,fg73r252,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,2460,11904,14080,1560,11904,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r208,fg73r251,fg73r198,fg73r252,fg73r182],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,48552,2460,11904,14080,11904,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r208,fg73r182,fg73r251,fg73r198,fg73r165,fg73r252],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,2460,4575,11904,14080,1560,11904]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r208,fg73r182,fg73r251,fg73r198,fg73r210,fg73r252],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,2460,4575,11904,14080,1560,11904]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r208,fg73r182,fg73r251,fg73r198,fg73r252],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,48552,2460,4575,11904,14080,11904]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r251,fg73r208,fg73r209,fg73r253,fg73r162,fg73r165,fg73r166],[3,820,1024,915,822,7424,15872,30720,2318123552640,4224,7021,492,915,7021,7424,312,22408]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r208,fg73r251,fg73r252,fg73r198,fg73r210,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,2460,11904,11904,14080,1560,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r208,fg73r251,fg73r252,fg73r198,fg73r182],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,48552,2460,11904,11904,14080,4575]⟩,⟨[fg73r158,fg73r179,fg73r141,fg73r206,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r139,fg73r251,fg73r208,fg73r209,fg73r162,fg73r165,fg73r253,fg73r166],[3,820,1024,915,822,7424,15872,30720,2318123552640,4224,7021,492,915,7424,312,7021,22408]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r160,fg73r126,fg73r56,fg73r38,fg73r207,fg73r127,fg73r254,fg73r166,fg73r208,fg73r182,fg73r255,fg73r256,fg73r210],[15,52992,35844,72448,81152,4110,52992,33536,11904,11590617784320,33536,48552,2460,4575,11904,14080,1560]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r160,fg73r126,fg73r56,fg73r38,fg73r207,fg73r127,fg73r254,fg73r181,fg73r166,fg73r208,fg73r182,fg73r255,fg73r256],[15,52992,35844,72448,81152,4110,52992,33536,11904,11590617784320,33536,1560,48552,2460,4575,11904,14080]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r208,fg73r251,fg73r198,fg73r210,fg73r211],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,2460,11904,14080,1560,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r252,fg73r208,fg73r251,fg73r198,fg73r210,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,11904,2460,11904,14080,1560,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r208,fg73r251,fg73r198,fg73r182],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,2460,11904,14080,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r208,fg73r182,fg73r251,fg73r198,fg73r210],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,2460,4575,11904,14080,1560]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r208,fg73r182,fg73r251,fg73r198],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,2460,4575,11904,14080]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r206,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r251,fg73r208,fg73r209,fg73r253,fg73r165,fg73r166],[3,7424,820,1024,15872,915,822,7424,30720,2318123552640,4224,7021,492,915,7021,312,22408]⟩,⟨[fg73r158,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r166,fg73r208,fg73r251,fg73r252,fg73r179,fg73r182],[5,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,16184,820,3968,3968,11948,1525]⟩,⟨[fg73r158,fg73r162,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r208,fg73r251,fg73r198,fg73r179,fg73r182],[15,52992,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,2460,11904,14080,35844,4575]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r252,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r212,fg73r166,fg73r251,fg73r165,fg73r211],[5,11948,19456,17664,15872,3968,1370,17664,31744,15872,3863539254400,7040,820,16184,3968,520,1525]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r212,fg73r257,fg73r166,fg73r252,fg73r210,fg73r211],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,820,3968,16184,3968,520,1525]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r212,fg73r166,fg73r257,fg73r252,fg73r210,fg73r211],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,820,16184,3968,3968,520,1525]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r257,fg73r252,fg73r182],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,820,16184,3968,3968,1525]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r166,fg73r251,fg73r198,fg73r165,fg73r211],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,2460,48552,11904,14080,1560,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r252,fg73r166,fg73r251,fg73r198,fg73r165,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,2460,11904,48552,11904,14080,1560,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r166,fg73r257,fg73r198,fg73r210,fg73r252,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,2460,48552,11904,14080,1560,11904,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r212,fg73r166,fg73r257,fg73r198,fg73r252,fg73r182],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,2460,48552,11904,14080,11904,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r166,fg73r182,fg73r251,fg73r198,fg73r165],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,2460,48552,4575,11904,14080,1560]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r166,fg73r182,fg73r257,fg73r198,fg73r210,fg73r252],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,2460,48552,4575,11904,14080,1560,11904]⟩]
private theorem fg73k15:WidePrice73.allOkay73 16 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r212,fg73r166,fg73r182,fg73r257,fg73r198,fg73r252],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,2460,48552,4575,11904,14080,11904]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r166,fg73r198,fg73r165,fg73r251,fg73r211],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,2460,48552,14080,1560,11904,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r166,fg73r257,fg73r252,fg73r198,fg73r210,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,2460,48552,11904,11904,14080,1560,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r212,fg73r166,fg73r257,fg73r252,fg73r198,fg73r182],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,2460,48552,11904,11904,14080,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r38,fg73r126,fg73r56,fg73r213,fg73r160,fg73r127,fg73r254,fg73r212,fg73r166,fg73r182,fg73r255,fg73r256,fg73r210],[15,52992,35844,72448,33536,4110,52992,11904,81152,11590617784320,33536,2460,48552,4575,11904,14080,1560]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r38,fg73r126,fg73r56,fg73r213,fg73r160,fg73r127,fg73r254,fg73r181,fg73r212,fg73r166,fg73r182,fg73r255,fg73r256],[15,52992,35844,72448,33536,4110,52992,11904,81152,11590617784320,33536,1560,2460,48552,4575,11904,14080]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r252,fg73r166,fg73r257,fg73r198,fg73r210,fg73r211],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,2460,11904,48552,11904,14080,1560,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r212,fg73r166,fg73r257,fg73r198,fg73r182],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,2460,48552,11904,14080,4575]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r212,fg73r166,fg73r182,fg73r257,fg73r198,fg73r210],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,2460,48552,4575,11904,14080,1560]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r212,fg73r166,fg73r182,fg73r257,fg73r198],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,2460,48552,4575,11904,14080]⟩,⟨[fg73r158,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r212,fg73r166,fg73r257,fg73r252,fg73r179,fg73r182],[5,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,820,16184,3968,3968,11948,1525]⟩,⟨[fg73r158,fg73r162,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r212,fg73r166,fg73r257,fg73r198,fg73r179,fg73r182],[15,52992,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,2460,48552,11904,14080,35844,4575]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r252,fg73r211,fg73r251,fg73r165,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,16184,3968,1525,3968,520,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r252,fg73r211,fg73r257,fg73r210,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,16184,3968,1525,3968,520,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r258,fg73r252,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,16184,1525,3968,3968,820]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r252,fg73r211,fg73r251,fg73r198,fg73r165,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,11904,4575,11904,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r252,fg73r211,fg73r257,fg73r198,fg73r210,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,11904,4575,11904,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r259,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r166,fg73r255,fg73r209,fg73r256,fg73r210,fg73r184],[15,52992,35844,72448,7329,4110,52992,33536,81152,11590617784320,33536,19236,11904,4575,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r260,fg73r198,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,936,4575,11904,14080,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r160,fg73r126,fg73r56,fg73r38,fg73r207,fg73r127,fg73r254,fg73r181,fg73r166,fg73r182,fg73r256,fg73r255,fg73r184],[15,52992,35844,72448,81152,4110,52992,33536,11904,11590617784320,33536,1560,48552,4575,14080,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r38,fg73r126,fg73r56,fg73r213,fg73r160,fg73r127,fg73r254,fg73r181,fg73r166,fg73r182,fg73r256,fg73r255,fg73r184],[15,52992,35844,72448,33536,4110,52992,11904,81152,11590617784320,33536,1560,48552,4575,14080,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r198,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r258,fg73r252,fg73r184],[15,52992,35844,72448,14080,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r258,fg73r198,fg73r252,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r252,fg73r211,fg73r198,fg73r165,fg73r251,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,11904,4575,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r252,fg73r211,fg73r198,fg73r210,fg73r257,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,11904,4575,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r259,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r166,fg73r255,fg73r256,fg73r210,fg73r209,fg73r184],[15,52992,35844,72448,7329,4110,52992,33536,81152,11590617784320,33536,19236,11904,14080,1560,4575,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r198,fg73r260,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,936,4575,14080,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r258,fg73r252,fg73r198,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,11904,14080,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r198,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r252,fg73r258,fg73r210,fg73r184],[15,52992,35844,72448,14080,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,11904,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r198,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r252,fg73r258,fg73r184],[15,52992,35844,72448,14080,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r214,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r166,fg73r255,fg73r209,fg73r256,fg73r210,fg73r184],[15,52992,35844,72448,7329,4110,52992,33536,81152,11590617784320,33536,48552,11904,4575,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r258,fg73r198,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,2460]⟩]
private theorem fg73k16:WidePrice73.allOkay73 16 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r214,fg73r126,fg73r56,fg73r160,fg73r127,fg73r139,fg73r166,fg73r253,fg73r261,fg73r206,fg73r210,fg73r184],[3,7424,820,1024,15872,7021,822,7424,30720,2318123552640,4224,22408,915,915,7021,312,492]⟩,⟨[fg73r158,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r258,fg73r252,fg73r179,fg73r184],[5,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,16184,1525,3968,3968,11948,820]⟩,⟨[fg73r158,fg73r162,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r251,fg73r198,fg73r179,fg73r184],[15,52992,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,35844,2460]⟩,⟨[fg73r158,fg73r162,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r257,fg73r198,fg73r179,fg73r184],[15,52992,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,35844,2460]⟩,⟨[fg73r158,fg73r162,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r258,fg73r198,fg73r179,fg73r184],[15,52992,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,35844,2460]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r182,fg73r251,fg73r165,fg73r252,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,16184,1525,3968,520,3968,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r182,fg73r251,fg73r210,fg73r252,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,16184,1525,3968,520,3968,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r251,fg73r252,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,16184,1525,3968,3968,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r252,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r182,fg73r251,fg73r165,fg73r184],[5,11948,19456,17664,15872,3968,1370,17664,31744,15872,3863539254400,7040,16184,1525,3968,520,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r182,fg73r257,fg73r210,fg73r252,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,16184,1525,3968,520,3968,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r166,fg73r182,fg73r257,fg73r252,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,520,16184,1525,3968,3968,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r252,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r182,fg73r257,fg73r210,fg73r184],[5,11948,19456,17664,15872,3968,1370,17664,31744,15872,3863539254400,7040,16184,1525,3968,520,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r182,fg73r258,fg73r210,fg73r252,fg73r184],[5,11948,19456,17664,15872,1370,17664,31744,15872,3863539254400,7040,16184,1525,3968,520,3968,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r252,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r182,fg73r258,fg73r210,fg73r184],[5,11948,19456,17664,15872,3968,1370,17664,31744,15872,3863539254400,7040,16184,1525,3968,520,820]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r252,fg73r170,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r181,fg73r168,fg73r261,fg73r73,fg73r184],[3,3260,3856,8644,3660,915,1194,8644,26864,23204,2318123552640,4224,312,822,915,9772,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r251,fg73r198,fg73r165,fg73r252,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r251,fg73r198,fg73r210,fg73r252,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r251,fg73r198,fg73r252,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r251,fg73r198,fg73r165,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r257,fg73r198,fg73r210,fg73r252,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r257,fg73r198,fg73r252,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r257,fg73r198,fg73r210,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r258,fg73r198,fg73r210,fg73r252,fg73r184],[15,52992,35844,72448,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r258,fg73r198,fg73r210,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r170,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r168,fg73r261,fg73r198,fg73r73,fg73r184],[3,8644,3260,6672,915,1194,8644,20388,24048,2318123556864,844,312,822,915,2816,9772,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r198,fg73r165,fg73r251,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,4575,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r198,fg73r210,fg73r257,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,4575,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r198,fg73r210,fg73r258,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,4575,14080,1560,11904,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r170,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r168,fg73r198,fg73r73,fg73r261,fg73r184],[3,8644,3260,6672,915,1194,8644,20388,24048,2318123556864,844,312,822,2816,9772,915,492]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r166,fg73r182,fg73r251,fg73r198,fg73r210,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,48552,4575,11904,14080,1560,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r251,fg73r198,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r252,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r181,fg73r166,fg73r182,fg73r257,fg73r198,fg73r184],[15,52992,35844,72448,11904,4110,52992,33536,81152,11590617784320,33536,1560,48552,4575,11904,14080,2460]⟩]
private theorem fg73k17:WidePrice73.allOkay73 16 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r158,fg73r162,fg73r179,fg73r141,fg73r38,fg73r206,fg73r160,fg73r56,fg73r168,fg73r127,fg73r139,fg73r259,fg73r262,fg73r209,fg73r253,fg73r263,fg73r264],[3,7424,820,1024,15872,6460,30720,7424,822,2318123552640,4224,5545,492,915,1476,312,1050]⟩,⟨[fg73r158,fg73r162,fg73r265,fg73r180,fg73r38,fg73r179,fg73r56,fg73r160,fg73r127,fg73r139,fg73r200,fg73r183,fg73r266,fg73r206,fg73r267,fg73r264],[15,12304,4575,12408,138840,4100,12304,153600,11590617763200,21120,-4110,52192,2460,7380,1560,5250]⟩,⟨[fg73r158,fg73r162,fg73r265,fg73r180,fg73r38,fg73r202,fg73r56,fg73r160,fg73r127,fg73r139,fg73r179,fg73r183,fg73r266,fg73r206,fg73r267,fg73r203],[15,12304,4575,12408,138840,1370,12304,153600,11590617763200,21120,4100,52192,2460,7380,1560,-3880]⟩,⟨[fg73r158,fg73r162,fg73r265,fg73r180,fg73r38,fg73r204,fg73r56,fg73r160,fg73r127,fg73r139,fg73r179,fg73r183,fg73r266,fg73r206,fg73r267,fg73r205],[15,12304,4575,12408,138840,4110,12304,153600,11590617763200,21120,4100,52192,2460,7380,1560,1140]⟩,⟨[fg73r158,fg73r149,fg73r168,fg73r268,fg73r232,fg73r269,fg73r170,fg73r270,fg73r217,fg73r127,fg73r139,fg73r129,fg73r144,fg73r160,fg73r210,fg73r234],[3,2816,822,4224,27904,57216,55874,4224,79488,2318123552640,4224,915,492,61440,312,-17811]⟩,⟨[fg73r158,fg73r149,fg73r269,fg73r232,fg73r217,fg73r170,fg73r168,fg73r268,fg73r270,fg73r127,fg73r139,fg73r129,fg73r144,fg73r160,fg73r210,fg73r234],[3,2816,57216,27904,79488,55874,822,4224,4224,2318123552640,4224,915,492,61440,312,-17811]⟩,⟨[fg73r158,fg73r149,fg73r268,fg73r217,fg73r232,fg73r170,fg73r271,fg73r168,fg73r270,fg73r127,fg73r139,fg73r163,fg73r241,fg73r160,fg73r165,fg73r178],[3,2816,4224,79488,27904,55874,57216,822,4224,2318123552640,4224,915,492,61440,312,17811]⟩,⟨[fg73r158,fg73r149,fg73r168,fg73r271,fg73r232,fg73r170,fg73r217,fg73r268,fg73r270,fg73r127,fg73r139,fg73r163,fg73r241,fg73r160,fg73r165,fg73r178],[3,2816,822,57216,27904,55874,79488,4224,4224,2318123552640,4224,915,492,61440,312,17811]⟩]
private theorem fg73k18:WidePrice73.allOkay73 16 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r252,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r272,fg73r208,fg73r261,fg73r273,fg73r165,fg73r166],[5,11948,19456,17664,15872,1525,1370,17664,31744,15872,3863539254400,7040,2443,820,1525,2443,520,16184]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r258,fg73r126,fg73r56,fg73r160,fg73r38,fg73r127,fg73r139,fg73r166,fg73r273,fg73r274,fg73r252,fg73r210,fg73r184],[5,11948,19456,17664,15872,2443,1370,17664,31744,15872,3863539254400,7040,16184,1525,1525,2443,520,820]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r214,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r166,fg73r275,fg73r274,fg73r256,fg73r210,fg73r255,fg73r184],[15,52992,35844,72448,7329,4110,52992,33536,81152,11590617784320,33536,48552,4575,4575,14080,1560,7329,2460]⟩,⟨[fg73r158,fg73r162,fg73r179,fg73r65,fg73r214,fg73r126,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r166,fg73r275,fg73r274,fg73r255,fg73r256,fg73r210,fg73r184],[15,52992,35844,72448,7329,4110,52992,33536,81152,11590617784320,33536,48552,4575,4575,7329,14080,1560,2460]⟩,⟨[fg73r158,fg73r179,fg73r65,fg73r162,fg73r196,fg73r252,fg73r38,fg73r56,fg73r160,fg73r168,fg73r127,fg73r139,fg73r129,fg73r276,fg73r261,fg73r273,fg73r267,fg73r264],[5,11948,19456,17664,15872,1508,15872,17664,31744,1370,3863539254400,7040,17,820,1508,2460,520,17554]⟩,⟨[fg73r158,fg73r168,fg73r179,fg73r206,fg73r65,fg73r275,fg73r162,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r266,fg73r73,fg73r274,fg73r256,fg73r277,fg73r264],[3,822,3260,1476,6672,915,8644,8644,17436,24048,2318123556864,844,492,6820,915,2816,312,4710]⟩,⟨[fg73r158,fg73r168,fg73r179,fg73r65,fg73r252,fg73r162,fg73r56,fg73r38,fg73r160,fg73r127,fg73r196,fg73r73,fg73r276,fg73r278,fg73r198,fg73r267,fg73r261,fg73r264],[3,822,3260,6672,915,8644,8644,17436,24048,2318123556864,844,6820,492,1476,2816,312,915,4710]⟩,⟨[fg73r158,fg73r168,fg73r179,fg73r206,fg73r65,fg73r275,fg73r162,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r274,fg73r276,fg73r209,fg73r256,fg73r263,fg73r264],[21,5754,50100,102,101264,16635,74148,74148,47032,113776,16226864898048,46828,6303,3444,102,19712,2184,73890]⟩,⟨[fg73r158,fg73r168,fg73r265,fg73r65,fg73r252,fg73r162,fg73r56,fg73r38,fg73r261,fg73r127,fg73r196,fg73r160,fg73r262,fg73r198,fg73r277,fg73r179,fg73r264],[15,4110,51,72448,11904,52992,52992,33536,4524,11590617784320,33536,81152,2460,14080,1560,35844,52866]⟩]
private theorem fg73k19:WidePrice73.allOkay73 17 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r158,fg73r168,fg73r179,fg73r206,fg73r65,fg73r275,fg73r162,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r274,fg73r279,fg73r209,fg73r256,fg73r277,fg73r280,fg73r264],[21,5754,50100,102,101264,6303,74148,74148,47032,113776,16226864898048,46828,6303,3444,102,19712,2184,10332,73890]⟩,⟨[fg73r158,fg73r168,fg73r179,fg73r206,fg73r65,fg73r275,fg73r162,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r274,fg73r279,fg73r280,fg73r256,fg73r263,fg73r209,fg73r264],[21,5754,50100,102,101264,6303,74148,74148,47032,113776,16226864898048,46828,6303,3444,10332,19712,2184,102,73890]⟩,⟨[fg73r158,fg73r168,fg73r179,fg73r206,fg73r65,fg73r275,fg73r162,fg73r56,fg73r38,fg73r160,fg73r127,fg73r254,fg73r279,fg73r259,fg73r274,fg73r256,fg73r263,fg73r281,fg73r264],[3,822,3260,3410,6672,915,8644,8644,10616,24048,2318123556864,844,492,3410,915,2816,312,1476,4710]⟩,⟨[fg73r158,fg73r265,fg73r65,fg73r209,fg73r254,fg73r255,fg73r38,fg73r56,fg73r160,fg73r168,fg73r127,fg73r139,fg73r162,fg73r276,fg73r275,fg73r282,fg73r179,fg73r264],[5,17,19456,1508,15872,1508,15872,17664,31744,1370,3863539254400,7040,17664,820,2460,520,11948,17622]⟩,⟨[fg73r158,fg73r168,fg73r73,fg73r206,fg73r65,fg73r275,fg73r162,fg73r56,fg73r38,fg73r274,fg73r127,fg73r254,fg73r160,fg73r266,fg73r256,fg73r282,fg73r179,fg73r264],[3,822,6820,1476,6672,915,8644,8644,17436,915,2318123556864,844,24048,492,2816,312,3260,4710]⟩]
private theorem fg73k20:WidePrice73.allOkay73 18 fg73c20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem commonBillShift73 (sel:FifthJet.Trial):JRulesB72 .e sel 128 ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 0 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 1 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 2 ζ un h.q.hc erz ezr h.q.hL z0x1 d1x1 d0x0 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 3 ζ un h.q.hc erz ezr h.q.hL z0x1 d1x2 d0x0 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 0 ζ h.limit re h.q.he.2 h.q.hc d0x1 h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 1 ζ h.limit re h.q.he.2 h.q.hc d0x1 h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x2 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 2 ζ h.q.hi ez vr h.q.hv.2 h.q.hc d0x1 ut h.pay.pole.1 h.q.hL z0x1 d1x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 3 ζ h.q.hi ez vr h.q.hv.2 h.q.hc d0x1 ut h.pay.pole.1 h.q.hL z0x1 d1x1 d2x2 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 4 ζ erz re h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 5 ζ erz re h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x2 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 6 ζ ez h.q.hv.2 vr h.q.hi h.q.hc erz h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 7 ζ ez h.q.hv.2 vr h.q.hi h.q.hc erz h.pay.pole.1 ut h.q.hL z0x1 d2x2 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 8 ζ re erz h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 9 ζ re erz h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x2 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 10 ζ erz h.q.hc un h.pay.pole.1 ezr h.q.hL z0x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 11 ζ erz h.q.hc un h.pay.pole.1 ezr h.q.hL z0x1 d2x2 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 12 ζ ezr erz h.q.hc h.pay.pole.1 un h.q.hL z0x1 d1x1 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 13 ζ ezr erz h.q.hc h.pay.pole.1 un h.q.hL z0x1 d1x2 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 14 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 15 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x2 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 16 ζ erz h.q.hc h.pay.pole.1 ezr un h.q.hL z0x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 17 ζ erz h.q.hc h.pay.pole.1 ezr un h.q.hL z0x1 d2x2 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 14 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 15 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x2 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 18 ζ erz h.pay.pole.1 vr h.q.hv.2 h.q.hc h.q.hi ut ez h.q.hL z0x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 19 ζ erz h.pay.pole.1 vr h.q.hv.2 h.q.hc h.q.hi ut ez h.q.hL z0x1 d2x2 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 20 ζ un h.q.hc erz ezr h.q.hL z0x1 d1x1 d0x0 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 4 ζ h.limit re h.q.he.2 h.q.hc d0x1 h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 5 ζ h.q.hi ut vr h.q.hv.2 h.q.hc d0x1 ez h.pay.pole.1 h.q.hL z0x1 d1x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x0 z0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 21 ζ erz re h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 22 ζ ez h.q.hv.2 vr h.q.hi h.q.hc erz h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x0 z0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 23 ζ re erz h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 24 ζ vr ez erz h.q.hc h.q.hi h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x0 z0x0)
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 25 ζ ezr erz h.q.hc h.pay.pole.1 un h.q.hL z0x1 d1x1 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 26 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 27 ζ erz h.q.hc un h.pay.pole.1 ezr h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x0 z0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 26 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 8 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 28 ζ erz ez vr h.q.hv.2 h.q.hc h.q.hi ut h.pay.pole.1 h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 9 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x0 z0x0)
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 29 ζ un h.q.hc erz ezr h.q.hL z0x1 d1x1 d0x0 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 6 ζ h.limit re h.q.he.2 h.q.hc d0x1 h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 7 ζ h.q.hi ut vr h.q.hv.2 h.q.hc d0x1 ez h.pay.pole.1 h.q.hL z0x1 d1x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 14 d2x0 z0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 30 ζ erz re h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k8 31 ζ ez h.q.hv.2 vr h.q.hi h.q.hc erz h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 14 d2x0 z0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 0 ζ re erz h.q.hc d1x0 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 1 ζ vr ez erz h.q.hc h.q.hi h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 14 d2x0 z0x0)
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 2 ζ ezr erz h.q.hc h.pay.pole.1 un h.q.hL z0x1 d1x1 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 3 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 4 ζ erz ut vr h.q.hv.2 h.q.hc h.q.hi h.pay.pole.1 ez h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 14 d2x0 z0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 3 ζ erz re h.q.hc h.pay.pole.1 ut h.q.hL z0x1 d1x0 d2x1 z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 4 ζ erz ut vr h.q.hv.2 h.q.hc h.q.hi h.pay.pole.1 ez h.q.hL z0x1 d2x1 z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 14 d2x0 z0x0)
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 5 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 6 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k9 7 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 8 ζ h.q.hi d0x0 ie h.q.hK h.so h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut h.q.hL z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 0 ζ z0x0 d0x0 ie h.so h.q.ha h.q.hc h.b0 h.q.he.1 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 jetCost hg
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 9 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pole.1 ut h.q.hL z0x1 jetCost hg
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k6 0 h.q.hv.1 z0x0 h.so h.q.ha h.q.hv.2 h.b0 d0x0 d2x0 hg)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 1 ζ hg z0x0 d2x0 h.q.hv.2 h.so h.q.hc h.b0 av d0x0 h.pay.pole.1 un h.q.hL z0x1 jetCost d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 10 ζ cm z0x0 ie d1x0 d2x0 h.b0 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 h.so jetCost h.q.he.1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 2 ζ h.q.hi z0x0 d2x1 h.q.ha d0x0 ie h.b0 h.so h.q.he.1 h.pay.pole.1 ut h.q.hL z0x1 jetCost d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 3 ζ d2x1 h.q.he.1 h.so h.q.ha d0x0 z0x0 h.b0 ie h.q.hi h.pay.pole.1 ut h.q.hL z0x1 jetCost d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 4 ζ z0x0 h.q.he.1 h.so h.q.ha d2x1 d0x0 h.b0 ie h.q.hi h.pay.pole.1 ut h.q.hL z0x1 jetCost d2x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 18 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 11 ζ h.so ie h.q.hc her gr h.b0 h.q.he.1 h.q.hi h.pay.pole.1 ut d0x1 z0x2 jetCost z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 12 ζ hw ef ie h.q.he.2 gr h.b0 cm h.q.hi h.pay.pole.1 ut h.q.hL z0x2 jetCost d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 13 ζ hw ef ie h.q.he.2 gr h.b0 ut cm h.pay.pole.1 h.q.hi h.q.hL z0x2 jetCost z0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 14 ζ hw ef ie h.q.he.2 gr h.b0 h.pay.pole.1 cm h.q.hi ut h.q.hL z0x1 jetCost z0x0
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
   specialize eqn3 g0x0
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax0 wax1 lmu3 d2x0 d3x1 hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 0 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 wax0 d2x0 d3x3 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 0 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax1 wax0 d2x0 d3x3 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 1 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d3x2 hg wax1 wax0 d2x0 d3x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 5 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax0 wax1 lmu h.so d3x1 hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 6 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 wax0 h.so d3x3 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 6 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 wax0 h.so d3x3 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 7 ζ hk h.q.hv.2 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d3x2 hg wax1 wax0 h.so d3x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 5 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d3x0 wax1 lmu2 h.so d4x1 hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 6 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x0 h.so d4x3 d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 6 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d3x0 h.so d4x3 d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 7 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax1 d3x0 h.so d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 2 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 av d4x1 d2x0 d3x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 3 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 av d4x3 d2x0 d3x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 3 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 av d4x3 d2x0 d3x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 4 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax1 wax0 av d2x0 d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 2 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 av d4x1 d2x0 d3x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 3 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 av d4x3 d2x0 d3x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 3 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 av d4x3 d2x0 d3x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 4 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax1 wax0 av d2x0 d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 5 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d3x0 wax0 av d4x1 d2x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 6 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d3x0 wax0 av d4x3 d2x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 6 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d3x0 wax0 av d4x3 d2x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 7 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax1 d3x0 wax0 av d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 8 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax0 wax1 lmu2 d2x0 h.so d3x1 hg
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 8 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 wax0 d2x0 h.so d3x3 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 8 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 wax0 d2x0 h.so d3x3 d3x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 9 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d3x2 hg wax1 wax0 d2x0 h.so d3x0
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 10 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x0 wax1 h.so d5x1 lmu3 hg
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 9 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 d4x0 av d5x3 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 9 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 d4x0 av d5x3 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 10 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg wax1 wax0 d4x0 av d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 11 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax0 wax1 lmu3 h.so d5x1 d4x0 hg
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 11 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 wax0 h.so d5x3 d4x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 11 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 wax0 h.so d5x3 d4x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 12 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x2 hg wax1 wax0 h.so d4x0 d5x0
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d3x1 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 1 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 2 d3x1 d5x0 hg)
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 13 ζ h.q.hv.2 hk ie h.q.hc h.b0 h.q.hi h.pay.pole.1 ut hg wax1 d5x0 d0x0 h.so d6x1 d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 12 ζ h.so hk h.q.he.1 ie h.q.hc h.b0 h.q.hi wax0 h.pay.pole.1 h.q.ha hg wax1 d5x0 d4x0 av d6x3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 12 ζ h.so hk h.q.he.1 ie h.q.hc h.b0 h.q.hi wax0 h.pay.pole.1 h.q.ha hg wax1 d5x0 d4x0 av d6x3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 13 ζ h.so hk h.q.he.1 ie h.q.hc h.b0 h.q.hi wax0 h.pay.pole.1 h.q.ha d6x2 hg wax1 d5x0 d4x0 av
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d3x1 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 1 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x1 hg d5x0)
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 14 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 wax0 h.so d6x1 d4x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 15 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 wax0 h.so d6x3 d4x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 15 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 wax0 h.so d6x3 d4x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 16 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d6x2 hg wax1 d5x0 wax0 h.so d4x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 11 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x0 wax1 lmu3 h.so d5x1 d2x0 hg
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 11 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x0 h.so d5x3 d2x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 11 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x0 h.so d5x3 d2x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 12 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x2 hg wax1 d4x0 h.so d2x0 d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 17 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 h.so d5x1 d4x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 14 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 wax0 av d5x3 d4x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 15 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d3x0 wax1 wax0 av d5x3 d4x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 16 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg wax1 wax0 av d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 17 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 h.so d5x1 d4x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 15 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d3x0 wax1 wax0 av d5x3 d4x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 15 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d3x0 wax1 wax0 av d5x3 d4x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 16 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg wax1 wax0 av d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 18 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x0 d5x0 h.so d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 17 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d4x0 wax0 av d5x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 17 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax1 d4x0 wax0 av d5x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 18 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg wax1 d4x0 wax0 av
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 19 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut wax0 wax1 lmu3 d3x0 d4x1 hg
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 19 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 wax0 d3x0 d4x3 d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 19 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax1 wax0 d3x0 d4x3 d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 20 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 hg wax1 wax0 d3x0 d4x0
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 0 d4x0 d1x1 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 20 ζ h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d4x2 hg wax1 wax0 d3x0 hk d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 0 d4x0 d1x1 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 21 ζ h.q.hv.2 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax1 wax0 h.so hk d4x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 0 d4x0 d1x1 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 21 ζ h.so h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax1 wax0 av hk d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 0 d4x0 d1x1 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 22 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 hg wax1 wax0 d3x0 d4x0
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 22 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 hg d3x0 d3x1 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 23 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 wax0 hg d2x0 d3x3 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 24 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut wax3 hg wax0 d2x0 d3x3 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 25 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d3x2 wax3 hg wax0 d2x0 d3x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 26 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d3x0 av d3x1 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 23 ζ h.so hk d2x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 wax0 hg d3x3 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 24 ζ h.so hk d2x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg wax0 d3x3 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 25 ζ h.so hk d2x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d3x2 wax3 hg wax0 d3x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 26 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x0 h.so d4x1 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 27 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x0 h.so d4x3 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 27 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x0 h.so d4x3 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 28 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 wax3 hg d3x0 h.so d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 26 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d4x0 av d4x1 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 23 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 d3x0 hg d4x3 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 24 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d3x0 d4x3 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 25 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 wax3 hg d3x0 d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 27 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 d0x0 hg d4x0 av d4x1 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 28 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg wax0 av d4x3 d2x0 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 28 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg wax0 av d4x3 d2x0 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 29 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 wax3 hg wax0 av d2x0 d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 30 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d3x0 d4x0 av d4x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 31 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d3x0 wax0 av d4x3 d2x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k15 31 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d3x0 wax0 av d4x3 d2x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 0 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 wax3 hg d3x0 wax0 av d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 1 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg av d3x1 d3x0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 29 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 wax0 hg d2x0 d3x3 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 30 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d2x0 d3x3 wax0 wax1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 31 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d3x2 wax3 hg d2x0 wax0 d3x0
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 0 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg h.so d5x1 d5x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 23 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 d5x0 hg d5x3 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 2 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg wax0 d4x0 av d5x3 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 3 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 wax3 hg wax0 d4x0 av d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 26 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 h.so d5x1 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 1 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 wax0 hg d5x3 d4x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 2 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg wax0 d5x3 d4x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 3 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x2 wax3 hg wax0 d4x0 d5x0
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 2 d3x1 d5x0 hg)
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 4 ζ h.q.hv.2 hk h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d5x0 d0x0 h.so d6x1 d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 5 ζ h.q.hv.2 hk h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d5x0 d0x0 h.so d6x3 d6x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 4 ζ h.so hk h.q.he.1 h.q.hi h.q.hc h.b0 wax0 ie h.pay.pole.1 h.q.ha wax3 hg d5x0 d4x0 av d6x3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 5 ζ h.so hk h.q.he.1 h.q.hi h.q.hc h.b0 wax0 ie h.pay.pole.1 h.q.ha d6x2 wax3 hg d5x0 d4x0 av
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x1 hg d5x0)
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 6 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 d6x0 d0x0 h.so d6x1
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 7 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 wax0 h.so d6x3 d4x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 7 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 wax0 h.so d6x3 d4x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 8 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d6x2 wax3 hg d5x0 wax0 h.so d4x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 9 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x0 h.so d5x1 d2x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 10 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x0 h.so d5x3 d2x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 10 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x0 h.so d5x3 d2x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 11 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x2 wax3 hg d4x0 h.so d2x0 d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 26 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 h.so d5x1 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 1 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 d4x0 hg d5x3 d2x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 2 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x0 d5x3 d2x0 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 3 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x2 wax3 hg d4x0 d2x0 d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 26 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 h.so d5x1 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k11 24 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d5x0 d5x3 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 6 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 d3x0 hg wax0 av d5x3 wax1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 7 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 wax3 hg wax0 av d5x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 12 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x0 d5x0 h.so d5x1
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 13 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut wax3 hg d4x0 d5x0 d5x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 8 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha wax3 hg d4x0 wax0 av d5x3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 9 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 wax3 hg d4x0 wax0 av
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 14 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg d4x0 d4x1 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 15 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 wax0 hg d3x0 d4x3 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 16 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut wax3 hg wax0 d3x0 d4x3 wax1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 17 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 wax3 hg wax0 d3x0 d4x0
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d4x0 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 10 ζ h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d4x2 wax3 hg wax0 d3x0 hk d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d4x0 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 18 ζ h.so d3x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 wax3 hg wax0 hk d4x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d4x0 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 11 ζ h.so h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 wax3 hg wax0 av hk d4x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d4x0 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 19 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 wax3 hg wax0 d3x0 d4x0
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 12 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg d0x0 wax1 d3x0 d3x1 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 13 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg d0x0 wax1 d3x0 d3x3 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 1 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg d0x0 lmu3 d2x0 d3x3 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 14 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d3x2 hg d3x0 wax0 d2x0 wax3
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 15 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 wax1 d4x0 av d4x1 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 16 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 wax1 d4x0 av d4x3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 17 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 lmu3 av d4x3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 18 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg d4x0 d3x0 av wax3
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 2 d3x1 d5x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 19 ζ h.so hk h.q.he.1 ie h.q.hc h.b0 h.q.hi d4x0 h.pay.pole.1 h.q.ha d5x2 hg d5x0 av d1x0 wax3
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 1 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 2 d3x1 d5x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 20 ζ h.so hk h.q.he.1 h.q.hi h.q.hc h.b0 d4x0 ie h.pay.pole.1 h.q.ha d5x2 hg d5x0 av d1x0 wax3
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x1 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 21 ζ h.so hk h.q.he.1 av h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg d5x0 d4x0 d1x0 wax3
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 6 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x1 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 20 ζ h.so wax0 hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x2 hg d4x0 d2x0 wax3
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 15 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 wax1 d3x0 av d3x1 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 16 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 wax1 d3x0 av d3x3 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 2 ζ h.so hk h.q.he.1 wax0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 lmu3 av d3x3 d2x0 wax3
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 22 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d3x2 hg d3x0 wax0 av d2x0 wax3
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 23 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 wax1 av d4x1 d4x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 24 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 wax1 av d4x3 d4x0 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 25 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d0x0 av d4x3 lmu3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 26 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg d4x0 av d3x0 wax3
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d4x0 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x1 hg d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 20 ζ h.so wax0 hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg d4x0 d2x0 wax3
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 21 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 h.so d5x1 d5x0 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 22 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 d5x3 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 3 ζ h.so hk h.q.he.1 wax0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 lmu2 d4x0 av d5x3 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 27 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg d5x0 wax0 d4x0 av wax3
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 23 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 h.so d5x1 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 22 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d5x0 d5x3 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 17 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d2x0 lmu2 av d5x3 wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 18 ζ h.so hk h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg d5x0 d3x0 av wax3
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x1 hg d5x0)
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 24 ζ h.q.hv.2 hk h.so h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d5x0 d0x0 d6x1 d6x0 wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 25 ζ h.q.hv.2 hk h.so h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d5x0 d0x0 d6x3 d6x0 wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 28 ζ h.so hk h.q.he.1 av h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d5x0 d4x0 wax0 d6x3 wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 29 ζ h.so hk h.q.he.1 av h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d6x2 hg d5x0 d4x0 wax0 wax3
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d3x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d3x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x1 hg d5x0)
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 26 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d5x0 d6x0 d0x0 h.so d6x1 wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 27 ζ h.q.hv.2 hk h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d5x0 d6x0 d0x0 h.so d6x3 wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 28 ζ h.so wax0 hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg d5x0 d6x3 d4x0 wax3
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 20 ζ h.so wax0 hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d6x2 hg d5x0 d4x0 wax3
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 23 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x0 h.so d4x1 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 22 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax1 d4x0 d4x3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 30 ζ h.so hk h.q.he.1 wax0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg d3x0 lmu av d4x3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 31 ζ h.so hk h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg d4x0 wax0 av wax3
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 29 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg d0x0 wax1 d4x0 d4x1 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 30 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg d0x0 wax1 d4x0 d4x3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 0 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie h.pay.pole.1 ut hg d0x0 lmu3 d3x0 d4x3 wax3
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 31 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 hg d4x0 wax0 d3x0 wax3
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d4x0 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 1 ζ h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d4x2 hg d4x0 wax0 d3x0 hk wax3
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d5x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 2 ζ h.so h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg d5x0 d4x0 av hk wax3
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d5x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 3 ζ h.so h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg d5x0 d4x0 av hk wax3
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d5x0)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d5x0 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 4 ζ h.so h.q.he.1 d2x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d5x2 hg d5x0 d4x0 av hk wax3
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (WidePrice73.f2 fg73k1 6 d1x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d5x0 hg)
         ·exact False.elim (WidePrice73.f2 fg73k1 7 d5x0 d1x1 hg)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 0 ζ h.so d3x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d5x2 hg d4x0 wax0 hk wax3
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x1 d4x0 hg)
        ·exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d4x0 hg)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 4 ζ h.so h.q.he.1 d3x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg d4x0 wax0 av hk wax3
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 hg d4x0)
        ·exact False.elim (WidePrice73.f2 fg73k1 3 d1x1 hg d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 1 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 hg d4x0 wax0 d3x0 wax3
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 5 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x0 d4x1 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 6 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 6 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 7 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 8 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d4x0 d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 9 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 9 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 10 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 8 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d4x0 d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 11 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 12 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 14 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 8 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d4x0 d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 11 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 13 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 14 ζ hk h.q.he.1 h.so h.q.ha d0x0 g0x0 h.b0 ie h.q.hi h.pay.pole.1 ut d4x2 cm lmu3 h.q.hr wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 15 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x1 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 16 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 16 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 17 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 18 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 19 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 19 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 20 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 18 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 21 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 22 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 22 ζ h.so hk h.q.he.1 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 18 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 21 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 23 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 24 ζ h.so hk h.q.he.1 d0x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 cm lmu3 av h.q.hr wax2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 3 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 3 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 4 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 h.so wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 18 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 6 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 18 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 21 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 23 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 7 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 18 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 21 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 23 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d4x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 24 ζ h.so hk h.q.he.1 d0x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 cm lmu3 av h.q.hr wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 3 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 3 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 4 ζ hk h.q.hv.2 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 h.so wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 25 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 av d4x1 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 8 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x3 d3x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 8 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x3 d3x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 6 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 25 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 av d4x1 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 26 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 av d4x3 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 27 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 av d4x3 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 7 ζ h.so hk d1x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 25 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 av d4x1 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 26 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 av d4x3 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 27 ζ h.so hk h.q.he.1 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 av d4x3 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 28 ζ h.so hk h.q.he.1 d0x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 cm av h.q.hr lmu3 wax2
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 9 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 h.so d4x1 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 29 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 29 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 30 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 9 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 h.so d4x1 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 21 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 31 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 9 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 h.so d4x1 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 23 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 31 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 9 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 h.so d4x1 d4x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 10 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 24 ζ h.so hk h.q.he.1 d1x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 cm lmu2 av h.q.hr wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 29 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 29 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 30 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 21 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 31 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 23 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha hg wax0 d3x0 av d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k16 31 ζ h.so hk h.q.he.1 d1x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 hg wax0 d3x0 av wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 10 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 24 ζ h.so hk h.q.he.1 d1x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 cm lmu2 av h.q.hr wax2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 11 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x1 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 12 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 12 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 h.so d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 13 ζ hk h.q.hv.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 h.so d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 14 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 14 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 15 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 16 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 17 ζ h.so hk h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 2 ζ hk h.q.hv.2 d0x0 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 h.so d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 5 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 10 ζ h.so hk d0x0 h.q.he.2 h.q.hc h.b0 h.q.hi ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k17 24 ζ h.so hk h.q.he.1 d2x0 g0x0 h.b0 h.q.hi ie h.pay.pole.1 h.q.ha d4x2 cm lmu av h.q.hr wax2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 18 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x0 d4x1 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 19 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 19 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 20 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 21 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d4x0 d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 22 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 22 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 23 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 21 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d4x0 d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 24 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 25 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d3x0 d4x3 d1x0 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k12 31 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pole.1 ut d4x2 hg wax0 d3x0 d1x0 wax2
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 21 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d4x0 d4x1 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 24 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 26 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pole.1 ut hg wax0 d4x0 d4x3 wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 15 ζ h.so hk h.q.hs h.q.hi g0x0 h.b0 ie h.pay.pole.1 ut d4x2 cm wax0 rv wax2
  ·have y2:=rest2 (by omega)
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 4 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm h.pay.pole.1 ut hL y lmu3 d2x0 y3 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 5 ζ cm hk d2x0 h.q.he.1 d0x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha y h.q.hr lmu3 av y3 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k20 0 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha lmu3 y lmu2 av y3 d2x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 6 ζ cm hk h.q.he.1 d0x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha h.q.hr y d2x0 av y3 lmu3 g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k20 1 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha lmu2 y d3x0 av y3 lmu3 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k20 2 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha y d1x0 lmu2 av y3 d3x0 g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 7 ζ cm hk d0x0 h.q.he.1 d3x0 h.so h.b0 h.q.hi ie h.pay.pole.1 h.q.ha lmu y lmu3 av y3 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 0 ζ h.so hk h.q.hv.2 h.q.hi d0x0 ie h.b0 cm h.pay.pole.1 ut d1x0 y lmu3 d3x0 y3 g0x0
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k20 3 ζ d1x0 h.q.he.1 lmu2 h.q.ha d2x0 h.q.hi h.b0 ie cm h.pay.pole.1 ut h.so y d3x0 y3 hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k20 4 ζ cm h.q.hr d3x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi lmu2 h.pay.pole.1 h.q.ha ie y av y3 hk g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k19 8 ζ cm d1x0 h.q.he.1 d3x0 h.so h.b0 h.q.hi lmu h.pay.pole.1 h.q.ha ie y av y3 hk g0x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 g0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 1 ζ h.so d1x0 h.q.hs h.q.hi hk h.b0 ie h.pay.pole.1 ut d4x1 rv y d3x0 y3 g0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 2 ζ h.so d1x0 h.q.hs h.q.hi d4x1 h.b0 ie h.pay.pole.1 ut hk rv y d3x0 y3 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 3 ζ h.so d1x0 h.q.hs h.q.hi d4x1 h.b0 ie h.pay.pole.1 ut hk rv y d3x0 y3 d4x0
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (WidePrice73.f8 fg73k6 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k6 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 27 ζ hw av un h.pay.pole.1 ie h.so h.q.hc h.b0 h.q.hv.1 hg high.eq wax1 wax2 d0x2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k6 3 d1x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 28 ζ high.eq la av h.q.he.2 h.q.hc h.b0 d1x0 hg d0x0 h.pay.pole.1 un h.q.hL wax1 d2x1 wax0
    ·rcases h.highCash64 high with ⟨d1x0,d1x1⟩|d1x0|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 29 ζ h.q.he.1 d0x0 high.eq h.b0 av d1x0 g0x0 h.q.hi cm h.q.hL wax1 ie d2x1 h.so wax0
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 30 ζ d0x0 high.eq h.q.hi h.q.he.1 g0x0 wax0 ie h.pay.pole.1 ut h.q.hL wax1 d1x0 d2x1 cm
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f2 fg73k1 8 ay d1x1 d2x0)
      ·rcases step53 r (116) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f9 fg73k7 0 wax0 d1x1 h.q.hv.1 ie h.b0 high.eq hg h.so d0x0 d3x0)
       ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k13 31 ζ h.pay.pole.1 ie d3x0 h.so wax0 g0x0 h.b0 high.eq cm ut h.q.hL wax1 h.q.hi d4x1 d1x1
     ·exact False.elim (WidePrice73.f9 fg73k7 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d1x2 hg h.q.hv.1 wax0)
   ·rcases step53 r (102) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f9 fg73k7 2 h.b0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so d1x0 hg h.q.he.2 wax0)
     ·exact False.elim (WidePrice73.f9 fg73k7 3 d0x0 d1x0 high.eq h.b0 h.q.ha h.q.hv.1 h.so hg ie wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 16 ζ h.pay.pole.1 h.so cm g0x0 h.b0 d1x0 d2x0 d0x0 ut wax1 wax3 d3x3 wax0
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 17 ζ cm d2x0 h.pay.pole.1 g0x0 h.b0 d1x0 h.q.he.1 ut wax1 wax3 h.so d3x3 wax0
     ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k4 0 h.q.he.2 d1x1 d2x0 d1x3 hg high.eq wax0)
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 0 ζ high.eq d2x0 h.pay.pole.1 h.q.hi g0x0 d1x0 ie cm ut wax1 wax3 d1x1 d3x3 wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 1 ζ h.q.hv.1 h.so d1x0 h.q.ha high.eq h.q.hc h.b0 hg ie h.pay.pole.1 ut h.q.hL wax2 d0x2 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f7 fg73k5 0 d4x0 h.b0 ie d1x0 h.q.hv.1 d3x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 18 ζ d4x0 d2x0 g0x0 h.b0 cm d1x0 h.so h.pay.pole.1 ut h.q.hL wax2 wax0 d0x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k10 19 ζ h.q.he.1 h.q.hi d1x0 d3x0 g0x0 d2x0 cm h.pay.pole.1 ut h.q.hL wax2 d0x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 2 ζ ie high.eq h.q.hi h.so d2x1 h.q.hc d2x0 h.b0 hg h.pay.pole.1 ut h.q.hL wax2 d0x2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 3 ζ h.q.hi high.w2 lm g0x0 ie cm high.eq uv wax1 wax2 av d1x2 d0x0 wax0
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 4 ζ av h.q.hv.2 d0x1 lm h.q.hc hg h.q.he.2 h.pay.pole.1 un wax1 wax2 d1x0 d2x2 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,_⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 5 ζ high.eq d2x0 h.q.he.1 h.q.hi g0x0 d0x1 cm h.pay.pole.1 ut wax1 wax2 d1x0 d3x2 wax0
      ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,_⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 6 ζ high.eq high.w2 d2x0 h.q.hi g0x0 ie cm h.pay.pole.1 ut wax1 wax2 d2x1 d3x2 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 7 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 h.pay.pole.1 ut wax1 wax2 high.eq d2x2 wax0
     ·exact False.elim (WidePrice73.f6 fg73k4 1 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k6 4 h.q.hv.1 high.eq lm d0x1 d2x0 ay ie)
      ·rcases step53 k (106) with d3x0|d3x0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 4 ζ h.q.he.2 cm ya lm d3x0 g0x0 d2x0 high.eq h.pay.pole.1 ut wax1 wax2 ie d4x2 wax0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 8 ζ h.q.he.1 hg d0x1 d1x0 h.q.hi h.q.hc high.eq d3x0 h.pay.pole.1 ut wax1 wax2 wax0 d4x2
     ·exact False.elim (WidePrice73.f6 fg73k4 2 d1x0 high.w2 d0x1 ie d1x1)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k6 5 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
      ·rcases step53 k (106) with d3x0|d3x0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 5 ζ h.q.he.2 d3x0 lm high.eq g0x0 cm ya d2x0 h.pay.pole.1 ut wax1 wax2 ie d4x2 wax0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 9 ζ d3x0 high.eq ie d0x1 wax0 h.q.hc d1x0 h.pay.pole.1 ut wax1 wax2 h.q.hi d4x2 hg
     ·exact False.elim (WidePrice73.f6 fg73k4 3 d0x1 d1x0 high.w2 ie d1x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 10 ζ h.q.hi high.w2 ie g0x0 lm cm high.eq uv h.q.hL y7 av d1x1 d0x0 wax0
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 11 ζ lm h.q.hv.2 d0x1 av h.q.hc hg h.q.he.2 h.pay.pole.1 un h.q.hL y7 d1x0 d2x1 wax0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d3x0,d3x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 12 ζ d0x1 d2x0 cm h.q.he.1 g0x0 h.q.hi high.eq h.pay.pole.1 ut h.q.hL y7 d1x0 d3x1 wax0
       ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d3x0,d3x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 13 ζ ie high.w2 cm d2x0 g0x0 h.q.hi high.eq h.pay.pole.1 ut h.q.hL y7 d2x1 d3x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 14 ζ cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 h.pay.pole.1 ut h.q.hL y7 high.eq d2x1 wax0
      ·exact False.elim (WidePrice73.f6 fg73k4 1 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k6 6 h.q.hv.1 high.eq lm ie d0x1 ay d2x0)
       ·rcases step53 k (138) with d3x0|d3x0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 6 ζ h.q.he.2 ya high.eq lm g0x0 d3x0 cm d2x0 h.pay.pole.1 ut h.q.hL y7 ie d4x1 wax0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 15 ζ h.q.he.1 hg d0x1 h.q.hi h.q.hc high.eq d3x0 h.pay.pole.1 ut h.q.hL y7 d1x0 d4x1 eq7
      ·exact False.elim (WidePrice73.f6 fg73k4 4 d1x0 d0x1 high.w2 ie d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k6 5 h.q.hv.1 d0x1 ay high.eq lm ie d2x0)
       ·rcases step53 k (138) with d3x0|d3x0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k18 7 ζ h.q.he.2 cm d3x0 lm g0x0 high.eq ya d2x0 h.pay.pole.1 ut h.q.hL y7 ie d4x1 wax0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 16 ζ high.eq ie d0x1 d3x0 h.q.hc eq7 d1x0 h.pay.pole.1 ut h.q.hL y7 h.q.hi d4x1 hg
      ·exact False.elim (WidePrice73.f6 fg73k4 4 d1x0 d0x1 high.w2 ie d1x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 17 ζ h.q.hi high.w2 ie g0x0 cm high.eq lm uv h.q.hL wax1 av d1x1 d0x0 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 18 ζ high.eq ie d0x1 h.q.he.1 g0x0 cm h.q.hi high.w2 h.pay.pole.1 ut h.q.hL wax1 d1x1 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 19 ζ ie cm d0x1 h.q.hi g0x0 high.w2 lm h.pay.pole.1 ut h.q.hL wax1 high.eq d1x1 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 20 ζ lm d0x2 high.eq d0x1 g0x0 h.q.hi cm h.pay.pole.1 ut h.q.hL wax1 ie d1x1 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 21 ζ h.q.hi cm d0x1 d0x2 g0x0 high.eq lm h.pay.pole.1 ut h.q.hL wax1 ie d1x1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 22 ζ h.q.hi high.eq h.q.he.1 g0x1 h.q.ha d0x0 h.b0 ie h.so h.pay.pole.1 ut h.q.hL y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 23 ζ h.so av g0x1 high.eq h.q.he.1 h.b0 g0x0 ie h.pay.pole.1 un d0x1 y y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 24 ζ d0x0 h.q.hi lm g0x1 ie high.eq h.q.he.1 g0x0 high.w2 h.pay.pole.1 ut h.q.hL y y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 25 ζ h.q.hi g0x1 h.q.he.1 d0x0 h.q.ha high.eq h.b0 ie h.so h.pay.pole.1 ut h.q.hL y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 26 ζ g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 ie h.q.ha h.pay.pole.1 h.so d0x1 y y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 27 ζ d0x0 g0x0 h.q.hi lm high.eq ie h.q.he.1 cm high.w2 h.pay.pole.1 ut h.q.hL y y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k14 28 ζ h.q.hi high.eq h.q.he.1 h.q.ha g0x1 lm h.b0 ie h.so h.pay.pole.1 ut h.q.hL y y3 g0x0
