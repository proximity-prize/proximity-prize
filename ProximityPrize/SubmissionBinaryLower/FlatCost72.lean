import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.FlatCuts72
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def cst72r0:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def cst72r1:FQ.R:=.eq (.v 0) (.k 0)
private noncomputable def cst72r2:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def cst72r3:FQ.R:=.eq (.v 1) (.k 0)
private noncomputable def cst72r4:FQ.R:=.le (.k 8) (.v 0)
private noncomputable def cst72r5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def cst72r6:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def cst72r7:FQ.R:=.eq (.sub (.v 0) (.v 1)) (.mul (2) (.v 2))
private noncomputable def cst72r8:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def cst72r9:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def cst72r10:FQ.R:=.le (.k 2) (.add (.v 0) (.v 3))
private noncomputable def cst72r11:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def cst72r12:FQ.R:=.eq (.v 0) (.mul (2) (.v 1))
private noncomputable def cst72r13:FQ.R:=.le (.sub (.neg (.v 2)) (.k 1)) (.v 0)
private noncomputable def cst72r14:FQ.R:=.eq (.v 2) (.mul (2) (.v 3))
private noncomputable def cst72r15:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def cst72r16:FQ.R:=.le (.v 1) (.neg (.k 9))
private noncomputable def cst72r17:FQ.R:=.le (.mul (2) (.v 2)) (.v 3)
private noncomputable def cst72r18:FQ.R:=.le (.k 8) (.v 2)
private noncomputable def cst72r19:FQ.R:=.eq (.v 0) (.sub (.neg (.v 3)) (.k 1))
private noncomputable def cst72r20:FQ.R:=.le (.neg (.k 8)) (.v 1)
private noncomputable def cst72r21:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def cst72r22:FQ.R:=.le (.add (.v 0) (.k 1)) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def cst72r23:FQ.R:=.le (.add (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3)) (.k 1)) (.v 0)
private noncomputable def cst72r24:FQ.R:=.eq (.mul (32) (.v 0)) (.sub (.v 1) (.v 2))
private noncomputable def cst72r25:FQ.R:=.eq (.v 2) (.k 0)
private noncomputable def cst72r26:FQ.R:=.le (.v 0) (.add (.mul (2) (.v 3)) (.k 1))
private noncomputable def cst72r27:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def cst72r28:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 1))) (.add (.v 0) (.v 3))
private noncomputable def cst72r29:FQ.R:=.eq (.mul (32) (.v 3)) (.sub (.v 4) (.v 5))
private noncomputable def cst72r30:FQ.R:=.le (.v 4) (.v 0)
private noncomputable def cst72r31:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def cst72r32:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def cst72r33:FQ.R:=.le (.v 2) (.k 15)
private noncomputable def cst72r34:FQ.R:=.le (.mul (2) (.v 3)) (.add (.v 0) (.v 4))
private noncomputable def cst72r35:FQ.R:=.le (.mul (2) (.v 5)) (.v 3)
private noncomputable def cst72r36:FQ.R:=.le (.v 2) (.k 16)
private noncomputable def cst72r37:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def cst72r38:FQ.R:=.le (.k 9) (.v 5)
private noncomputable def cst72r39:FQ.R:=.eq (.v 5) (.mul (2) (.v 6))
private noncomputable def cst72r40:FQ.R:=.le (.sub (.neg (.v 3)) (.k 1)) (.v 5)
private noncomputable def cst72r41:FQ.R:=.le (.v 6) (.neg (.k 9))
private noncomputable def cst72r42:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def cst72r43:FQ.R:=.eq (.sub (.v 1) (.v 2)) (.mul (2) (.v 3))
private noncomputable def cst72r44:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def cst72r45:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def cst72r46:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def cst72r47:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def cst72r48:FQ.R:=.le (.v 3) (.k 18)
private noncomputable def cst72r49:FQ.R:=.le (.add (.mul (2) (.v 5)) (.mul (3) (.v 6))) (.add (.v 1) (.v 4))
private noncomputable def cst72r50:FQ.R:=.le (.mul (2) (.v 6)) (.v 3)
private noncomputable def cst72r51:FQ.R:=.le (.v 2) (.k 18)
private noncomputable def cst72r52:FQ.R:=.le (.k 1) (.v 6)
private noncomputable def cst72r53:FQ.R:=.le (.mul (2) (.v 6)) (.add (.v 0) (.v 7))
private noncomputable def cst72r54:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def cst72r55:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def cst72r56:FQ.R:=.eq (.v 5) (.k 0)
private noncomputable def cst72r57:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 0))) (.mul (2) (.v 1))) (.mul (5) (.v 7))) (.k 2))
private noncomputable def cst72r58:FQ.R:=.le (.v 3) (.add (.mul (2) (.v 8)) (.k 1))
private noncomputable def cst72r59:FQ.R:=.le (.k 54) (.v 6)
private noncomputable def cst72r60:FQ.R:=.le (.v 2) (.k 17)
private noncomputable def cst72r61:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def cst72r62:FQ.R:=.eq (.v 1) (.add (.sub (.add (.v 2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def cst72r63:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 6))) (.mul (3) (.v 7))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r64:FQ.R:=.eq (.sub (.v 4) (.v 8)) (.mul (2) (.v 9))
private noncomputable def cst72r65:FQ.R:=.le (.add (.v 6) (.v 0)) (.k 1)
private noncomputable def cst72r66:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def cst72r67:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def cst72r68:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def cst72r69:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def cst72r70:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def cst72r71:FQ.R:=.le (.mul (2) (.v 4)) (.v 5)
private noncomputable def cst72r72:FQ.R:=.eq (.mul (32) (.v 7)) (.sub (.v 8) (.v 9))
private noncomputable def cst72r73:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def cst72r74:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def cst72r75:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def cst72r76:FQ.R:=.le (.add (.mul (2) (.v 8)) (.mul (3) (.v 5))) (.add (.v 1) (.v 6))
private noncomputable def cst72r77:FQ.R:=.le (.add (.v 8) (.v 1)) (.add (.mul (8) (.v 10)) (.k 1))
private noncomputable def cst72r78:FQ.R:=.le (.v 6) (.v 8)
private noncomputable def cst72r79:FQ.R:=.le (.k 33) (.v 5)
private noncomputable def cst72r80:FQ.R:=.le (.v 9) (.k 16)
private noncomputable def cst72r81:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def cst72r82:FQ.R:=.eq (.v 0) (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4))
private noncomputable def cst72r83:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.mul (3) (.v 7))) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def cst72r84:FQ.R:=.eq (.sub (.v 3) (.v 8)) (.mul (2) (.v 9))
private noncomputable def cst72r85:FQ.R:=.le (.add (.v 6) (.v 5)) (.k 1)
private noncomputable def cst72r86:FQ.R:=.le (.add (.v 8) (.v 0)) (.add (.mul (8) (.v 10)) (.k 1))
private noncomputable def cst72r87:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def cst72r88:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def cst72r89:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def cst72r90:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 1)) (.v 4)) (.v 5))
private noncomputable def cst72r91:FQ.R:=.le (.sub (.neg (.v 7)) (.k 1)) (.v 8)
private noncomputable def cst72r92:FQ.R:=.le (.v 7) (.add (.mul (2) (.v 9)) (.k 1))
private noncomputable def cst72r93:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def cst72r94:FQ.R:=.le (.v 9) (.k 9)
private noncomputable def cst72r95:FQ.R:=.eq (.add (.v 8) (.v 1)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 4)) (.mul (2) (.v 1))) (.v 3)) (.v 5)) (.mul (4) (.v 7))) (.v 10)) (.v 6))
private noncomputable def cst72r96:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def cst72r97:FQ.R:=.le (.sub (.sub (.add (.add (.v 0) (.v 0)) (.v 1)) (.mul (8) (.v 2))) (.k 2)) (.v 3)
private noncomputable def cst72r98:FQ.R:=.eq (.mul (32) (.v 4)) (.sub (.v 5) (.v 6))
private noncomputable def cst72r99:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def cst72r100:FQ.R:=.eq (.v 7) (.mul (2) (.v 8))
private noncomputable def cst72r101:FQ.R:=.le (.v 4) (.add (.mul (2) (.v 9)) (.k 1))
private noncomputable def cst72r102:FQ.R:=.le (.sub (.mul (4458) (.v 9)) (.mul (200) (.sub (.add (.v 0) (.v 1)) (.mul (8) (.v 2))))) (.v 10)
private noncomputable def cst72r103:FQ.R:=.le (.v 10) (.neg (.k 3))
private noncomputable def cst72r104:FQ.R:=.le (.v 8) (.neg (.k 9))
private noncomputable def cst72r105:FQ.R:=.eq (.add (.v 7) (.v 5)) (.add (.v 3) (.v 1))
private noncomputable def cst72r106:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def cst72r107:FQ.R:=.le (.mul (3) (.v 1)) (.v 2)
private noncomputable def cst72r108:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 0))) (.mul (4) (.v 1))) (.mul (2) (.v 4))) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def cst72r109:FQ.R:=.le (.sub (.sub (.add (.mul (3) (.v 1)) (.v 1)) (.mul (2) (.v 4))) (.v 7)) (.v 2)
private noncomputable def cst72r110:FQ.R:=.eq (.v 8) (.k 0)
private noncomputable def cst72r111:FQ.R:=.le (.v 6) (.add (.v 2) (.v 0))
private noncomputable def cst72r112:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 7))) (.mul (169) (.v 6))) (.mul (422) (.v 8))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 9))) (.mul (264) (.v 10))) (.v 11)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r113:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def cst72r114:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def cst72r115:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def cst72r116:FQ.R:=.le (.neg (.add (.sub (.v 5) (.v 2)) (.v 6))) (.v 9)
private noncomputable def cst72r117:FQ.R:=.le (.mul (2) (.v 1)) (.add (.v 2) (.v 0))
private noncomputable def cst72r118:FQ.R:=.le (.sub (.mul (3) (.v 1)) (.mul (2) (.v 3))) (.add (.v 2) (.v 0))
private noncomputable def cst72r119:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 1)) (.v 4)) (.v 1)) (.mul (2) (.v 3))) (.v 5)
private noncomputable def cst72r120:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def cst72r121:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 7)) (.v 0))
private noncomputable def cst72r122:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 5))) (.mul (140) (.v 4))) (.mul (169) (.v 7))) (.mul (422) (.v 6))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 9))) (.mul (264) (.v 10))) (.v 11)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r123:FQ.R:=.le (.add (.sub (.v 2) (.v 5)) (.v 7)) (.v 9)
private noncomputable def cst72r124:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.mul (3) (.v 2))) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def cst72r125:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def cst72r126:FQ.R:=.le (.sub (.mul (3) (.v 2)) (.mul (2) (.v 5))) (.add (.v 3) (.v 0))
private noncomputable def cst72r127:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 2)) (.v 6)) (.v 2)) (.mul (2) (.v 5))) (.v 7)
private noncomputable def cst72r128:FQ.R:=.le (.neg (.k 1)) (.v 8)
private noncomputable def cst72r129:FQ.R:=.eq (.v 9) (.k 0)
private noncomputable def cst72r130:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 7))) (.mul (140) (.v 6))) (.mul (169) (.v 4))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 8))) (.mul (264) (.v 10))) (.v 11)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r131:FQ.R:=.le (.mul (4) (.v 1)) (.v 2)
private noncomputable def cst72r132:FQ.R:=.eq (.sub (.v 3) (.v 4)) (.mul (2) (.v 5))
private noncomputable def cst72r133:FQ.R:=.le (.mul (2) (.v 6)) (.v 1)
private noncomputable def cst72r134:FQ.R:=.le (.add (.v 7) (.v 0)) (.k 1)
private noncomputable def cst72r135:FQ.R:=.eq (.mul (32) (.v 8)) (.sub (.v 9) (.v 10))
private noncomputable def cst72r136:FQ.R:=.eq (.v 11) (.sub (.add (.mul (2) (.v 9)) (.v 2)) (.v 3))
private noncomputable def cst72r137:FQ.R:=.le (.mul (5) (.v 11)) (.add (.add (.sub (.add (.mul (4) (.v 9)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 7))) (.k 2))
private noncomputable def cst72r138:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def cst72r139:FQ.R:=.le (.v 5) (.k 40)
private noncomputable def cst72r140:FQ.R:=.le (.k 4) (.v 6)
private noncomputable def cst72r141:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def cst72r142:FQ.R:=.le (.k 1) (.v 8)
private noncomputable def cst72r143:FQ.R:=.le (.v 5) (.k 12)
private noncomputable def cst72r144:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def cst72r145:FQ.R:=.le (.v 5) (.k 16)
private noncomputable def cst72r146:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def cst72r147:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 11)) (.v 12)) (.v 4))
private noncomputable def cst72r148:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def cst72r149:FQ.R:=.le (.v 9) (.k 15)
private noncomputable def cst72r150:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 0))) (.mul (3) (.v 1))) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def cst72r151:FQ.R:=.le (.mul (2) (.v 1)) (.add (.v 4) (.v 0))
private noncomputable def cst72r152:FQ.R:=.le (.neg (.k 1)) (.v 7)
private noncomputable def cst72r153:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 9)) (.mul (8) (.v 10))) (.k 2)) (.v 7)
private noncomputable def cst72r154:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def cst72r155:FQ.R:=.eq (.v 11) (.k 0)
private noncomputable def cst72r156:FQ.R:=.le (.k 0) (.add (.v 12) (.mul (200) (.sub (.add (.v 8) (.v 9)) (.mul (8) (.v 10)))))
private noncomputable def cst72r157:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 7))) (.mul (264) (.v 13))) (.v 12)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r158:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def cst72r159:FQ.R:=.eq (.v 3) (.add (.sub (.add (.v 4) (.v 5)) (.v 2)) (.v 6))
private noncomputable def cst72r160:FQ.R:=.le (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 0))) (.mul (3) (.v 1))) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def cst72r161:FQ.R:=.le (.mul (2) (.v 1)) (.add (.v 5) (.v 0))
private noncomputable def cst72r162:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def cst72r163:FQ.R:=.le (.k 0) (.add (.v 11) (.mul (200) (.sub (.add (.v 10) (.v 3)) (.mul (8) (.v 12)))))
private noncomputable def cst72r164:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 8))) (.mul (264) (.v 13))) (.v 11)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r165:FQ.R:=.eq (.v 7) (.k 0)
private noncomputable def cst72r166:FQ.R:=.le (.add (.v 8) (.v 3)) (.add (.v 13) (.v 9))
private noncomputable def cst72r167:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def cst72r168:FQ.R:=.eq (.mul (32) (.v 11)) (.sub (.v 12) (.v 2))
private noncomputable def cst72r169:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 12)) (.v 13)) (.v 4))
private noncomputable def cst72r170:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def cst72r171:FQ.R:=.le (.v 10) (.k 5)
private noncomputable def cst72r172:FQ.R:=.le (.v 9) (.k 10)
private noncomputable def cst72r173:FQ.R:=.le (.mul (4) (.v 7)) (.v 8)
private noncomputable def cst72r174:FQ.R:=.eq (.sub (.v 3) (.v 9)) (.mul (2) (.v 10))
private noncomputable def cst72r175:FQ.R:=.le (.add (.v 9) (.v 0)) (.add (.mul (8) (.v 11)) (.k 1))
private noncomputable def cst72r176:FQ.R:=.eq (.mul (32) (.v 12)) (.sub (.v 13) (.v 1))
private noncomputable def cst72r177:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 3))
private noncomputable def cst72r178:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def cst72r179:FQ.R:=.le (.v 10) (.k 11)
private noncomputable def cst72r180:FQ.R:=.le (.v 11) (.k 5)
private noncomputable def cst72r181:FQ.R:=.le (.mul (2) (.v 6)) (.add (.v 3) (.v 0))
private noncomputable def cst72r182:FQ.R:=.le (.add (.v 0) (.v 7)) (.k 1)
private noncomputable def cst72r183:FQ.R:=.le (.add (.v 8) (.v 1)) (.add (.mul (8) (.v 9)) (.k 1))
private noncomputable def cst72r184:FQ.R:=.eq (.v 10) (.k 0)
private noncomputable def cst72r185:FQ.R:=.le (.mul (2) (.v 11)) (.add (.v 4) (.v 0))
private noncomputable def cst72r186:FQ.R:=.le (.sub (.neg (.v 11)) (.k 1)) (.v 12)
private noncomputable def cst72r187:FQ.R:=.le (.k 0) (.add (.v 13) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 9)))))
private noncomputable def cst72r188:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 14))) (.mul (264) (.v 12))) (.v 13)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r189:FQ.R:=.le (.v 9) (.neg (.k 1))
private noncomputable def cst72r190:FQ.R:=.eq (.add (.v 12) (.v 10)) (.add (.v 14) (.v 1))
private noncomputable def cst72r191:FQ.R:=.le (.add (.v 8) (.v 3)) (.add (.mul (8) (.v 9)) (.k 1))
private noncomputable def cst72r192:FQ.R:=.le (.mul (2) (.v 11)) (.add (.v 2) (.v 0))
private noncomputable def cst72r193:FQ.R:=.le (.k 0) (.add (.v 13) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 9)))))
private noncomputable def cst72r194:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 14))) (.mul (322) (.v 7))) (.mul (264) (.v 12))) (.v 13)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r195:FQ.R:=.eq (.add (.v 12) (.v 10)) (.add (.v 7) (.v 3))
private noncomputable def cst72r196:FQ.R:=.eq (.v 14) (.k 0)
private noncomputable def cst72r197:FQ.R:=.le (.neg (.k 1)) (.v 6)
private noncomputable def cst72r198:FQ.R:=.le (.sub (.sub (.add (.add (.v 7) (.v 7)) (.v 8)) (.mul (8) (.v 9))) (.k 2)) (.v 6)
private noncomputable def cst72r199:FQ.R:=.le (.v 11) (.add (.mul (2) (.v 12)) (.k 1))
private noncomputable def cst72r200:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 12)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 7) (.v 8)) (.mul (8) (.v 9))))) (.v 13)
private noncomputable def cst72r201:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 2))) (.mul (140) (.v 7))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 6))) (.mul (264) (.v 14))) (.v 13)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r202:FQ.R:=.le (.neg (.v 0)) (.v 4)
private noncomputable def cst72r203:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def cst72r204:FQ.R:=.le (.v 12) (.neg (.k 2))
private noncomputable def cst72r205:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def cst72r206:FQ.R:=.le (.sub (.mul (3) (.v 7)) (.mul (2) (.v 8))) (.add (.v 3) (.v 0))
private noncomputable def cst72r207:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 9)) (.mul (3) (.v 0))) (.mul (4) (.v 7))) (.mul (2) (.v 8))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r208:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 7)) (.v 6)) (.v 7)) (.mul (2) (.v 8))) (.v 4)
private noncomputable def cst72r209:FQ.R:=.le (.neg (.k 1)) (.v 10)
private noncomputable def cst72r210:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 1)) (.mul (8) (.v 11))) (.k 2)) (.v 10)
private noncomputable def cst72r211:FQ.R:=.eq (.v 12) (.k 0)
private noncomputable def cst72r212:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 9))) (.mul (322) (.v 10))) (.mul (264) (.v 13))) (.v 14)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r213:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def cst72r214:FQ.R:=.le (.sub (.mul (3) (.v 6)) (.mul (2) (.v 7))) (.add (.v 3) (.v 0))
private noncomputable def cst72r215:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 8)) (.mul (3) (.v 0))) (.mul (4) (.v 6))) (.mul (2) (.v 7))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r216:FQ.R:=.le (.sub (.sub (.add (.mul (3) (.v 6)) (.v 6)) (.mul (2) (.v 7))) (.v 9)) (.v 4)
private noncomputable def cst72r217:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 1)) (.mul (8) (.v 11))) (.k 2)) (.v 10)
private noncomputable def cst72r218:FQ.R:=.le (.k 0) (.add (.v 13) (.mul (200) (.sub (.add (.v 9) (.v 1)) (.mul (8) (.v 11)))))
private noncomputable def cst72r219:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 10))) (.mul (264) (.v 14))) (.v 13)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r220:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def cst72r221:FQ.R:=.eq (.sub (.v 4) (.v 9)) (.mul (2) (.v 10))
private noncomputable def cst72r222:FQ.R:=.le (.mul (2) (.v 11)) (.v 7)
private noncomputable def cst72r223:FQ.R:=.le (.add (.v 9) (.v 1)) (.add (.mul (8) (.v 12)) (.k 1))
private noncomputable def cst72r224:FQ.R:=.eq (.mul (32) (.v 13)) (.sub (.v 14) (.v 2))
private noncomputable def cst72r225:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 14)) (.v 8)) (.v 4))
private noncomputable def cst72r226:FQ.R:=.le (.k 1) (.v 13)
private noncomputable def cst72r227:FQ.R:=.le (.v 12) (.k 2)
private noncomputable def cst72r228:FQ.R:=.le (.v 10) (.k 18)
private noncomputable def cst72r229:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def cst72r230:FQ.R:=.le (.v 12) (.k 16)
private noncomputable def cst72r231:FQ.R:=.le (.v 10) (.k 34)
private noncomputable def cst72r232:FQ.R:=.le (.k 8) (.v 11)
private noncomputable def cst72r233:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def cst72r234:FQ.R:=.le (.v 10) (.k 49)
private noncomputable def cst72r235:FQ.R:=.le (.v 12) (.k 20)
private noncomputable def cst72r236:FQ.R:=.le (.v 12) (.k 6)
private noncomputable def cst72r237:FQ.R:=.le (.v 10) (.k 15)
private noncomputable def cst72r238:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def cst72r239:FQ.R:=.le (.v 12) (.k 7)
private noncomputable def cst72r240:FQ.R:=.le (.v 10) (.k 19)
private noncomputable def cst72r241:FQ.R:=.le (.k 4) (.v 11)
private noncomputable def cst72r242:FQ.R:=.eq (.sub (.v 4) (.v 6)) (.mul (2) (.v 7))
private noncomputable def cst72r243:FQ.R:=.le (.sub (.mul (5) (.v 8)) (.mul (2) (.v 9))) (.v 10)
private noncomputable def cst72r244:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 11))) (.mul (4) (.v 8))) (.mul (2) (.v 9))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r245:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.mul (8) (.v 12)) (.k 1))
private noncomputable def cst72r246:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def cst72r247:FQ.R:=.le (.v 7) (.k 16)
private noncomputable def cst72r248:FQ.R:=.le (.add (.v 10) (.mul (2) (.v 14))) (.add (.v 5) (.v 4))
private noncomputable def cst72r249:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 8))) (.mul (4) (.v 9))) (.mul (2) (.v 10))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r250:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.mul (8) (.v 11)) (.k 1))
private noncomputable def cst72r251:FQ.R:=.eq (.mul (32) (.v 12)) (.sub (.v 13) (.v 2))
private noncomputable def cst72r252:FQ.R:=.le (.v 7) (.k 15)
private noncomputable def cst72r253:FQ.R:=.le (.v 11) (.k 2)
private noncomputable def cst72r254:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def cst72r255:FQ.R:=.le (.add (.v 14) (.mul (2) (.v 13))) (.add (.v 5) (.v 4))
private noncomputable def cst72r256:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def cst72r257:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 14))) (.add (.v 5) (.v 4))
private noncomputable def cst72r258:FQ.R:=.le (.v 10) (.k 23)
private noncomputable def cst72r259:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 3)) (.mul (8) (.v 9))) (.k 2)) (.v 10)
private noncomputable def cst72r260:FQ.R:=.eq (.mul (32) (.v 11)) (.sub (.v 12) (.v 4))
private noncomputable def cst72r261:FQ.R:=.le (.v 11) (.add (.mul (2) (.v 13)) (.k 1))
private noncomputable def cst72r262:FQ.R:=.le (.k 0) (.add (.v 14) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 9)))))
private noncomputable def cst72r263:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 10))) (.mul (264) (.v 15))) (.v 14)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r264:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def cst72r265:FQ.R:=.le (.v 13) (.neg (.k 1))
private noncomputable def cst72r266:FQ.R:=.le (.v 9) (.k 3)
private noncomputable def cst72r267:FQ.R:=.le (.v 8) (.v 2)
private noncomputable def cst72r268:FQ.R:=.le (.neg (.k 1)) (.v 9)
private noncomputable def cst72r269:FQ.R:=.eq (.mul (32) (.v 10)) (.sub (.v 11) (.v 4))
private noncomputable def cst72r270:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 12)) (.mul (4458) (.v 10))) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 13))))) (.v 14)
private noncomputable def cst72r271:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 14)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r272:FQ.R:=.le (.k 4) (.v 13)
private noncomputable def cst72r273:FQ.R:=.le (.neg (.k 1)) (.v 12)
private noncomputable def cst72r274:FQ.R:=.le (.add (.v 9) (.v 3)) (.add (.v 15) (.v 11))
private noncomputable def cst72r275:FQ.R:=.eq (.add (.v 15) (.v 11)) (.add (.v 9) (.v 3))
private noncomputable def cst72r276:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 3)) (.mul (8) (.v 9))) (.k 2)) (.v 7)
private noncomputable def cst72r277:FQ.R:=.le (.v 10) (.add (.mul (2) (.v 12)) (.k 1))
private noncomputable def cst72r278:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 14))) (.mul (322) (.v 7))) (.mul (264) (.v 15))) (.v 13)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r279:FQ.R:=.eq (.add (.v 15) (.v 11)) (.add (.v 7) (.v 3))
private noncomputable def cst72r280:FQ.R:=.le (.v 12) (.neg (.k 1))
private noncomputable def cst72r281:FQ.R:=.le (.add (.v 0) (.v 3)) (.k 1)
private noncomputable def cst72r282:FQ.R:=.le (.v 13) (.add (.mul (2) (.v 14)) (.k 1))
private noncomputable def cst72r283:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 13))) (.mul (200) (.sub (.add (.v 7) (.v 8)) (.mul (8) (.v 9))))) (.v 15)
private noncomputable def cst72r284:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 2))) (.mul (140) (.v 7))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 6))) (.mul (264) (.v 12))) (.v 15)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r285:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def cst72r286:FQ.R:=.le (.v 14) (.neg (.k 2))
private noncomputable def cst72r287:FQ.R:=.le (.add (.v 0) (.v 6)) (.k 1)
private noncomputable def cst72r288:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 1)) (.mul (8) (.v 9))) (.k 2)) (.v 7)
private noncomputable def cst72r289:FQ.R:=.eq (.mul (32) (.v 10)) (.sub (.v 11) (.v 2))
private noncomputable def cst72r290:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 12)) (.mul (4458) (.v 10))) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 9))))) (.v 13)
private noncomputable def cst72r291:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 7))) (.mul (264) (.v 14))) (.v 13)) (.mul (1946) (.v 15))) (.neg (.k 1))
private noncomputable def cst72r292:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def cst72r293:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def cst72r294:FQ.R:=.le (.k 4) (.v 9)
private noncomputable def cst72r295:FQ.R:=.eq (.v 15) (.k 0)
private noncomputable def cst72r296:FQ.R:=.le (.add (.v 7) (.v 1)) (.add (.v 14) (.v 11))
private noncomputable def cst72r297:FQ.R:=.eq (.add (.v 14) (.v 11)) (.add (.v 7) (.v 1))
private noncomputable def cst72r298:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 0))) (.mul (3) (.v 7))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r299:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 1)) (.mul (8) (.v 10))) (.k 2)) (.v 8)
private noncomputable def cst72r300:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 13)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 9) (.v 1)) (.mul (8) (.v 10))))) (.v 14)
private noncomputable def cst72r301:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 8))) (.mul (264) (.v 15))) (.v 14)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r302:FQ.R:=.eq (.v 2) (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 6))
private noncomputable def cst72r303:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.mul (3) (.v 7))) (.sub (.mul (2) (.v 4)) (.v 6))
private noncomputable def cst72r304:FQ.R:=.eq (.mul (32) (.v 8)) (.sub (.v 9) (.v 3))
private noncomputable def cst72r305:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 12)) (.mul (2) (.add (.neg (.v 8)) (.v 8))))) (.mul (1600) (.v 13))) (.mul (200) (.v 10))) (.v 14)
private noncomputable def cst72r306:FQ.R:=.le (.v 8) (.add (.mul (2) (.v 12)) (.k 1))
private noncomputable def cst72r307:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 14)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r308:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def cst72r309:FQ.R:=.eq (.add (.v 15) (.v 9)) (.add (.v 11) (.v 2))
private noncomputable def cst72r310:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def cst72r311:FQ.R:=.le (.sub (.sub (.add (.mul (4) (.v 7)) (.mul (2) (.v 9))) (.v 6)) (.v 5)) (.add (.v 11) (.k 1))
private noncomputable def cst72r312:FQ.R:=.le (.v 8) (.v 5)
private noncomputable def cst72r313:FQ.R:=.eq (.mul (32) (.v 9)) (.sub (.v 10) (.v 3))
private noncomputable def cst72r314:FQ.R:=.le (.mul (2) (.v 1)) (.v 5)
private noncomputable def cst72r315:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 11)) (.mul (2) (.add (.neg (.v 9)) (.v 9))))) (.mul (1600) (.v 12))) (.mul (200) (.v 8))) (.v 13)
private noncomputable def cst72r316:FQ.R:=.le (.v 9) (.add (.mul (2) (.v 11)) (.k 1))
private noncomputable def cst72r317:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 14))) (.mul (264) (.v 15))) (.v 13)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r318:FQ.R:=.eq (.add (.v 15) (.v 10)) (.add (.v 14) (.v 2))
private noncomputable def cst72r319:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def cst72r320:FQ.R:=.le (.v 10) (.v 14)
private noncomputable def cst72r321:FQ.R:=.eq (.mul (32) (.v 6)) (.sub (.v 7) (.v 2))
private noncomputable def cst72r322:FQ.R:=.le (.sub (.v 7) (.v 8)) (.add (.v 4) (.v 0))
private noncomputable def cst72r323:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 10)) (.mul (2) (.add (.neg (.v 6)) (.v 6))))) (.mul (1600) (.v 11))) (.mul (200) (.v 9))) (.v 12)
private noncomputable def cst72r324:FQ.R:=.le (.v 6) (.add (.mul (2) (.v 10)) (.k 1))
private noncomputable def cst72r325:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 7))) (.mul (1219) (.v 0))) (.mul (1198) (.v 13))) (.mul (322) (.v 8))) (.mul (264) (.v 14))) (.v 12)) (.mul (1946) (.v 15))) (.neg (.k 1))
private noncomputable def cst72r326:FQ.R:=.eq (.add (.v 14) (.v 7)) (.add (.v 8) (.v 1))
private noncomputable def cst72r327:FQ.R:=.eq (.v 13) (.k 0)
private noncomputable def cst72r328:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def cst72r329:FQ.R:=.le (.sub (.sub (.add (.mul (4) (.v 15)) (.mul (2) (.v 7))) (.v 5)) (.v 4)) (.add (.v 8) (.k 1))
private noncomputable def cst72r330:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def cst72r331:FQ.R:=.eq (.v 12) (.mul (2) (.v 13))
private noncomputable def cst72r332:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 14))) (.mul (264) (.v 12))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r333:FQ.R:=.le (.neg (.k 138)) (.v 15)
private noncomputable def cst72r334:FQ.R:=.le (.neg (.k 8)) (.v 13)
private noncomputable def cst72r335:FQ.R:=.le (.k 16) (.v 9)
private noncomputable def cst72r336:FQ.R:=.eq (.add (.v 12) (.v 11)) (.add (.v 14) (.v 1))
private noncomputable def cst72r337:FQ.R:=.le (.add (.sub (.sub (.neg (.v 9)) (.v 9)) (.v 1)) (.mul (8) (.v 10))) (.v 8)
private noncomputable def cst72r338:FQ.R:=.le (.sub (.mul (4458) (.v 13)) (.mul (200) (.sub (.add (.v 9) (.v 1)) (.mul (8) (.v 10))))) (.v 14)
private noncomputable def cst72r339:FQ.R:=.eq (.add (.v 15) (.v 12)) (.add (.v 8) (.v 1))
private noncomputable def cst72r340:FQ.R:=.le (.k 3) (.v 10)
private noncomputable def cst72r341:FQ.R:=.le (.add (.mul (2) (.v 12)) (.mul (3) (.v 7))) (.add (.v 4) (.v 0))
private noncomputable def cst72r342:FQ.R:=.le (.mul (2) (.v 7)) (.add (.v 3) (.v 0))
private noncomputable def cst72r343:FQ.R:=.le (.v 6) (.v 9)
private noncomputable def cst72r344:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 8))) (.mul (264) (.v 12))) (.v 14)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r345:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def cst72r346:FQ.R:=.le (.add (.v 8) (.v 1)) (.add (.v 12) (.v 15))
private noncomputable def cst72r347:FQ.R:=.le (.add (.mul (2) (.v 15)) (.mul (3) (.v 7))) (.add (.v 4) (.v 0))
private noncomputable def cst72r348:FQ.R:=.le (.mul (4) (.v 2)) (.v 5)
private noncomputable def cst72r349:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def cst72r350:FQ.R:=.le (.v 0) (.v 7)
private noncomputable def cst72r351:FQ.R:=.le (.sub (.mul (4458) (.v 10)) (.mul (200) (.sub (.add (.v 7) (.v 8)) (.mul (8) (.v 9))))) (.v 11)
private noncomputable def cst72r352:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 12))) (.mul (140) (.v 7))) (.mul (169) (.v 4))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 6))) (.mul (264) (.v 14))) (.v 11)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r353:FQ.R:=.le (.sub (.mul (2) (.v 13)) (.v 0)) (.v 12)
private noncomputable def cst72r354:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def cst72r355:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.add (.v 15) (.v 5)) (.v 13)) (.v 4)) (.v 12)) (.v 7)) (.k 5)) (.mul (5) (.v 14))
private noncomputable def cst72r356:FQ.R:=.le (.add (.mul (2) (.v 13)) (.mul (3) (.v 2))) (.add (.v 12) (.v 0))
private noncomputable def cst72r357:FQ.R:=.le (.mul (4) (.v 1)) (.v 6)
private noncomputable def cst72r358:FQ.R:=.le (.v 3) (.v 8)
private noncomputable def cst72r359:FQ.R:=.le (.sub (.mul (4458) (.v 11)) (.mul (200) (.sub (.add (.v 8) (.v 9)) (.mul (8) (.v 10))))) (.v 12)
private noncomputable def cst72r360:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 7))) (.mul (264) (.v 14))) (.v 12)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r361:FQ.R:=.le (.v 5) (.add (.v 2) (.v 0))
private noncomputable def cst72r362:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.add (.v 15) (.v 6)) (.v 13)) (.v 5)) (.v 2)) (.v 8)) (.k 5)) (.mul (5) (.v 14))
private noncomputable def cst72r363:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 13))) (.add (.v 5) (.v 2))
private noncomputable def cst72r364:FQ.R:=.le (.neg (.k 1)) (.v 5)
private noncomputable def cst72r365:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 7)) (.mul (8) (.v 8))) (.k 2)) (.v 5)
private noncomputable def cst72r366:FQ.R:=.eq (.mul (32) (.v 9)) (.sub (.v 10) (.v 11))
private noncomputable def cst72r367:FQ.R:=.le (.v 9) (.add (.mul (2) (.v 12)) (.k 1))
private noncomputable def cst72r368:FQ.R:=.le (.sub (.mul (4458) (.v 12)) (.mul (200) (.sub (.add (.v 6) (.v 7)) (.mul (8) (.v 8))))) (.v 13)
private noncomputable def cst72r369:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def cst72r370:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 14))) (.mul (140) (.v 6))) (.mul (169) (.v 4))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 5))) (.mul (264) (.v 15))) (.v 13)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r371:FQ.R:=.le (.mul (-2) (.v 6)) (.v 15)
private noncomputable def cst72r372:FQ.R:=.le (.add (.mul (2) (.v 10)) (.mul (3) (.v 2))) (.add (.v 14) (.v 0))
private noncomputable def cst72r373:FQ.R:=.le (.mul (4) (.v 1)) (.v 7)
private noncomputable def cst72r374:FQ.R:=.le (.add (.v 0) (.v 8)) (.k 1)
private noncomputable def cst72r375:FQ.R:=.le (.add (.v 10) (.v 3)) (.add (.mul (8) (.v 11)) (.k 1))
private noncomputable def cst72r376:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def cst72r377:FQ.R:=.le (.sub (.neg (.v 14)) (.k 1)) (.v 15)
private noncomputable def cst72r378:FQ.R:=.le (.k 0) (.add (.v 16) (.mul (200) (.sub (.add (.v 10) (.v 3)) (.mul (8) (.v 11)))))
private noncomputable def cst72r379:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 16)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r380:FQ.R:=.le (.v 11) (.neg (.k 1))
private noncomputable def cst72r381:FQ.R:=.eq (.add (.v 9) (.v 3)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 4) (.v 7)) (.mul (2) (.v 12))) (.v 6)) (.v 2)) (.mul (4) (.v 14))) (.v 10)) (.v 13))
private noncomputable def cst72r382:FQ.R:=.le (.mul (4) (.v 1)) (.v 8)
private noncomputable def cst72r383:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.v 6)) (.v 0))
private noncomputable def cst72r384:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 16)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r385:FQ.R:=.le (.sub (.sub (.add (.sub (.sub (.add (.add (.v 4) (.v 8)) (.mul (2) (.v 12))) (.v 6)) (.v 2)) (.mul (4) (.v 14))) (.v 10)) (.v 13)) (.add (.v 9) (.v 3))
private noncomputable def cst72r386:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 12))) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r387:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 9))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r388:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def cst72r389:FQ.R:=.le (.v 7) (.v 2)
private noncomputable def cst72r390:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 8)) (.mul (3) (.v 0))) (.mul (4) (.v 1))) (.mul (2) (.v 9))) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def cst72r391:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 1)) (.v 7)) (.v 1)) (.mul (2) (.v 9))) (.v 2)
private noncomputable def cst72r392:FQ.R:=.le (.sub (.sub (.add (.add (.v 7) (.v 7)) (.v 3)) (.mul (8) (.v 11))) (.k 2)) (.v 10)
private noncomputable def cst72r393:FQ.R:=.eq (.mul (32) (.v 12)) (.sub (.v 13) (.v 4))
private noncomputable def cst72r394:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 12))) (.mul (200) (.sub (.add (.v 7) (.v 3)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r395:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 7))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r396:FQ.R:=.le (.sub (.mul (3) (.v 1)) (.mul (2) (.v 8))) (.add (.v 5) (.v 0))
private noncomputable def cst72r397:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 9)) (.mul (3) (.v 0))) (.mul (4) (.v 1))) (.mul (2) (.v 8))) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def cst72r398:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 1)) (.v 7)) (.v 1)) (.mul (2) (.v 8))) (.v 2)
private noncomputable def cst72r399:FQ.R:=.le (.mul (2) (.v 12)) (.v 10)
private noncomputable def cst72r400:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 12)) (.mul (4458) (.v 10))) (.mul (200) (.sub (.add (.v 7) (.v 3)) (.mul (8) (.v 13))))) (.v 14)
private noncomputable def cst72r401:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 7))) (.mul (169) (.v 6))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 9))) (.mul (322) (.v 15))) (.mul (264) (.v 16))) (.v 14)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r402:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def cst72r403:FQ.R:=.le (.add (.sub (.v 5) (.v 2)) (.v 6)) (.v 15)
private noncomputable def cst72r404:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 1)) (.v 8)) (.v 1)) (.mul (2) (.v 9))) (.v 2)
private noncomputable def cst72r405:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 3)) (.mul (8) (.v 11))) (.k 2)) (.v 10)
private noncomputable def cst72r406:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 12))) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r407:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r408:FQ.R:=.le (.v 1) (.add (.mul (2) (.v 8)) (.k 1))
private noncomputable def cst72r409:FQ.R:=.le (.add (.sub (.sub (.neg (.v 9)) (.v 9)) (.v 3)) (.mul (8) (.v 10))) (.v 11)
private noncomputable def cst72r410:FQ.R:=.le (.mul (2) (.v 14)) (.v 12)
private noncomputable def cst72r411:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 16)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r412:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 13)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 14))))) (.v 15)
private noncomputable def cst72r413:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r414:FQ.R:=.eq (.add (.v 16) (.v 12)) (.add (.v 10) (.v 3))
private noncomputable def cst72r415:FQ.R:=.le (.v 5) (.v 3)
private noncomputable def cst72r416:FQ.R:=.le (.sub (.mul (3) (.v 6)) (.mul (2) (.v 7))) (.add (.v 2) (.v 8))
private noncomputable def cst72r417:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 9)) (.mul (3) (.v 8))) (.mul (4) (.v 6))) (.mul (2) (.v 7))) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def cst72r418:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.v 6)) (.mul (2) (.v 7))) (.v 3)
private noncomputable def cst72r419:FQ.R:=.le (.add (.sub (.sub (.neg (.v 5)) (.v 5)) (.v 0)) (.mul (8) (.v 11))) (.v 10)
private noncomputable def cst72r420:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 12))) (.mul (200) (.sub (.add (.v 5) (.v 0)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r421:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 5))) (.mul (169) (.v 4))) (.mul (422) (.v 13))) (.mul (1219) (.v 8))) (.mul (1198) (.v 9))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r422:FQ.R:=.eq (.add (.v 16) (.v 13)) (.add (.v 10) (.v 0))
private noncomputable def cst72r423:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 2)) (.mul (8) (.v 10))) (.k 2)) (.v 11)
private noncomputable def cst72r424:FQ.R:=.le (.k 0) (.add (.v 14) (.mul (200) (.sub (.add (.v 9) (.v 2)) (.mul (8) (.v 10)))))
private noncomputable def cst72r425:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 14)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r426:FQ.R:=.eq (.add (.v 15) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 12))) (.v 6)) (.v 5)) (.mul (4) (.v 16))) (.v 9)) (.v 13))
private noncomputable def cst72r427:FQ.R:=.le (.k 1) (.v 16)
private noncomputable def cst72r428:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 1)) (.mul (8) (.v 9))) (.k 2)) (.v 10)
private noncomputable def cst72r429:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 5)) (.v 0))
private noncomputable def cst72r430:FQ.R:=.le (.mul (2) (.v 13)) (.add (.v 4) (.v 0))
private noncomputable def cst72r431:FQ.R:=.le (.sub (.neg (.v 13)) (.k 1)) (.v 14)
private noncomputable def cst72r432:FQ.R:=.le (.v 11) (.add (.mul (2) (.v 15)) (.k 1))
private noncomputable def cst72r433:FQ.R:=.le (.k 0) (.add (.v 16) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 9)))))
private noncomputable def cst72r434:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 10))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r435:FQ.R:=.le (.v 15) (.neg (.k 1))
private noncomputable def cst72r436:FQ.R:=.le (.mul (2) (.v 12)) (.add (.v 2) (.v 0))
private noncomputable def cst72r437:FQ.R:=.le (.sub (.neg (.v 12)) (.k 1)) (.v 13)
private noncomputable def cst72r438:FQ.R:=.le (.v 10) (.add (.mul (2) (.v 14)) (.k 1))
private noncomputable def cst72r439:FQ.R:=.le (.k 0) (.add (.v 15) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 9)))))
private noncomputable def cst72r440:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 16))) (.mul (322) (.v 7))) (.mul (264) (.v 13))) (.v 15)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r441:FQ.R:=.eq (.v 16) (.k 0)
private noncomputable def cst72r442:FQ.R:=.eq (.add (.v 13) (.v 11)) (.add (.v 7) (.v 3))
private noncomputable def cst72r443:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 6)) (.v 8)) (.v 6)) (.mul (2) (.v 7))) (.v 4)
private noncomputable def cst72r444:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 12)) (.mul (4458) (.v 10))) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 13))))) (.v 14)
private noncomputable def cst72r445:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 15))) (.mul (322) (.v 9))) (.mul (264) (.v 16))) (.v 14)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r446:FQ.R:=.le (.add (.v 9) (.v 1)) (.add (.v 16) (.v 11))
private noncomputable def cst72r447:FQ.R:=.eq (.add (.v 16) (.v 11)) (.add (.v 9) (.v 1))
private noncomputable def cst72r448:FQ.R:=.le (.add (.sub (.sub (.neg (.v 8)) (.v 8)) (.v 1)) (.mul (8) (.v 11))) (.v 10)
private noncomputable def cst72r449:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 12))) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r450:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r451:FQ.R:=.eq (.add (.v 16) (.v 13)) (.add (.v 10) (.v 1))
private noncomputable def cst72r452:FQ.R:=.le (.add (.sub (.sub (.neg (.v 8)) (.v 8)) (.v 3)) (.mul (8) (.v 9))) (.v 10)
private noncomputable def cst72r453:FQ.R:=.le (.mul (2) (.v 13)) (.add (.v 2) (.v 0))
private noncomputable def cst72r454:FQ.R:=.le (.mul (2) (.v 15)) (.v 11)
private noncomputable def cst72r455:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 15)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 9))))) (.v 16)
private noncomputable def cst72r456:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 10))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r457:FQ.R:=.eq (.sub (.v 3) (.v 5)) (.mul (2) (.v 6))
private noncomputable def cst72r458:FQ.R:=.le (.add (.v 7) (.v 8)) (.k 1)
private noncomputable def cst72r459:FQ.R:=.eq (.mul (32) (.v 9)) (.sub (.v 10) (.v 1))
private noncomputable def cst72r460:FQ.R:=.le (.sub (.v 10) (.v 11)) (.add (.v 3) (.v 7))
private noncomputable def cst72r461:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 12)) (.mul (2) (.add (.neg (.v 9)) (.v 9))))) (.mul (1600) (.v 13))) (.mul (200) (.v 5))) (.v 14)
private noncomputable def cst72r462:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 5))) (.mul (169) (.v 4))) (.mul (422) (.v 10))) (.mul (1219) (.v 7))) (.mul (1198) (.v 8))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 14)) (.mul (1946) (.v 16))) (.neg (.k 1))
private noncomputable def cst72r463:FQ.R:=.eq (.add (.v 15) (.v 10)) (.add (.v 11) (.v 0))
private noncomputable def cst72r464:FQ.R:=.le (.k 2) (.sub (.add (.v 3) (.v 7)) (.mul (3) (.v 16)))
private noncomputable def cst72r465:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 12)) (.mul (2) (.add (.neg (.v 10)) (.v 10))))) (.mul (1600) (.v 13))) (.mul (200) (.v 6))) (.v 14)
private noncomputable def cst72r466:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 9))) (.mul (322) (.v 15))) (.mul (264) (.v 16))) (.v 14)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r467:FQ.R:=.eq (.add (.v 16) (.v 11)) (.add (.v 15) (.v 1))
private noncomputable def cst72r468:FQ.R:=.le (.v 11) (.v 15)
private noncomputable def cst72r469:FQ.R:=.le (.sub (.mul (4458) (.v 13)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 14))))) (.v 15)
private noncomputable def cst72r470:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r471:FQ.R:=.le (.k 17) (.v 9)
private noncomputable def cst72r472:FQ.R:=.eq (.add (.v 16) (.v 12)) (.add (.v 10) (.v 1))
private noncomputable def cst72r473:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def cst72r474:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def cst72r475:FQ.R:=.le (.v 12) (.add (.mul (2) (.v 14)) (.k 1))
private noncomputable def cst72r476:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r477:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def cst72r478:FQ.R:=.le (.add (.sub (.sub (.neg (.v 8)) (.v 8)) (.v 0)) (.mul (8) (.v 11))) (.v 10)
private noncomputable def cst72r479:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 8) (.v 0)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r480:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 8))) (.mul (169) (.v 4))) (.mul (422) (.v 13))) (.mul (1219) (.v 6))) (.mul (1198) (.v 5))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r481:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 0)) (.mul (8) (.v 10))) (.k 2)) (.v 11)
private noncomputable def cst72r482:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 13)) (.v 14)) (.v 3))
private noncomputable def cst72r483:FQ.R:=.eq (.v 15) (.mul (2) (.v 16))
private noncomputable def cst72r484:FQ.R:=.le (.v 16) (.neg (.k 9))
private noncomputable def cst72r485:FQ.R:=.eq (.add (.v 15) (.v 13)) (.add (.v 11) (.v 0))
private noncomputable def cst72r486:FQ.R:=.le (.k 19) (.v 9)
private noncomputable def cst72r487:FQ.R:=.le (.sub (.sub (.add (.add (.v 10) (.v 10)) (.v 2)) (.mul (8) (.v 11))) (.k 2)) (.v 9)
private noncomputable def cst72r488:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 12)) (.v 8)) (.v 5))
private noncomputable def cst72r489:FQ.R:=.le (.mul (2) (.v 13)) (.add (.v 5) (.v 0))
private noncomputable def cst72r490:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 11))))) (.v 16)
private noncomputable def cst72r491:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r492:FQ.R:=.eq (.add (.v 14) (.v 12)) (.add (.v 9) (.v 2))
private noncomputable def cst72r493:FQ.R:=.le (.k 1) (.v 15)
private noncomputable def cst72r494:FQ.R:=.eq (.mul (32) (.v 12)) (.sub (.v 13) (.v 3))
private noncomputable def cst72r495:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 5))
private noncomputable def cst72r496:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 11))))) (.v 15)
private noncomputable def cst72r497:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r498:FQ.R:=.eq (.add (.v 16) (.v 13)) (.add (.v 9) (.v 2))
private noncomputable def cst72r499:FQ.R:=.le (.k 3) (.v 11)
private noncomputable def cst72r500:FQ.R:=.le (.add (.v 9) (.v 2)) (.add (.mul (8) (.v 10)) (.k 1))
private noncomputable def cst72r501:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 9) (.v 2)) (.mul (8) (.v 10))))) (.v 15)
private noncomputable def cst72r502:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 11))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r503:FQ.R:=.le (.mul (-2) (.v 9)) (.v 16)
private noncomputable def cst72r504:FQ.R:=.le (.v 10) (.k 4)
private noncomputable def cst72r505:FQ.R:=.eq (.sub (.v 5) (.v 8)) (.mul (2) (.v 9))
private noncomputable def cst72r506:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 2)) (.mul (8) (.v 10))) (.k 2)) (.v 11)
private noncomputable def cst72r507:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 8) (.v 2)) (.mul (8) (.v 10))))) (.v 15)
private noncomputable def cst72r508:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 11))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r509:FQ.R:=.le (.k 42) (.v 6)
private noncomputable def cst72r510:FQ.R:=.le (.mul (-2) (.v 8)) (.v 16)
private noncomputable def cst72r511:FQ.R:=.le (.k 11) (.v 9)
private noncomputable def cst72r512:FQ.R:=.le (.add (.sub (.sub (.neg (.v 7)) (.v 7)) (.v 1)) (.mul (8) (.v 8))) (.v 9)
private noncomputable def cst72r513:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 7))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r514:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def cst72r515:FQ.R:=.le (.v 10) (.add (.mul (2) (.v 13)) (.k 1))
private noncomputable def cst72r516:FQ.R:=.le (.sub (.mul (4458) (.v 13)) (.mul (200) (.sub (.add (.v 7) (.v 1)) (.mul (8) (.v 8))))) (.v 14)
private noncomputable def cst72r517:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 7))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 14)) (.mul (1946) (.v 16))) (.neg (.k 1))
private noncomputable def cst72r518:FQ.R:=.le (.mul (-2) (.v 7)) (.v 15)
private noncomputable def cst72r519:FQ.R:=.le (.k 6) (.v 8)
private noncomputable def cst72r520:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 1)) (.mul (8) (.v 8))) (.k 2)) (.v 9)
private noncomputable def cst72r521:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r522:FQ.R:=.le (.sub (.mul (4458) (.v 12)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 8))))) (.v 13)
private noncomputable def cst72r523:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 14))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 13)) (.mul (1946) (.v 16))) (.neg (.k 1))
private noncomputable def cst72r524:FQ.R:=.le (.v 13) (.neg (.k 125))
private noncomputable def cst72r525:FQ.R:=.le (.k 13) (.v 7)
private noncomputable def cst72r526:FQ.R:=.le (.v 16) (.k 2)
private noncomputable def cst72r527:FQ.R:=.le (.v 12) (.k 0)
private noncomputable def cst72r528:FQ.R:=.le (.add (.sub (.sub (.neg (.v 6)) (.v 6)) (.v 1)) (.mul (8) (.v 8))) (.v 9)
private noncomputable def cst72r529:FQ.R:=.le (.mul (8) (.v 8)) (.add (.v 6) (.v 1))
private noncomputable def cst72r530:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 13))) (.mul (322) (.v 9))) (.mul (264) (.v 14))) (.v 15)) (.mul (1946) (.v 16))) (.neg (.k 1))
private noncomputable def cst72r531:FQ.R:=.le (.neg (.k 124)) (.v 15)
private noncomputable def cst72r532:FQ.R:=.le (.mul (-2) (.v 6)) (.v 14)
private noncomputable def cst72r533:FQ.R:=.le (.sub (.mul (5) (.v 7)) (.mul (2) (.v 8))) (.v 9)
private noncomputable def cst72r534:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.mul (4) (.v 7))) (.mul (2) (.v 8))) (.sub (.mul (2) (.v 4)) (.v 6))
private noncomputable def cst72r535:FQ.R:=.le (.sub (.sub (.add (.add (.v 11) (.v 11)) (.v 2)) (.mul (8) (.v 12))) (.k 2)) (.v 10)
private noncomputable def cst72r536:FQ.R:=.eq (.mul (32) (.v 13)) (.sub (.v 14) (.v 3))
private noncomputable def cst72r537:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 14)) (.v 9)) (.v 5))
private noncomputable def cst72r538:FQ.R:=.le (.v 11) (.k 1)
private noncomputable def cst72r539:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 11))) (.mul (169) (.v 6))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 10))) (.mul (264) (.v 15))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r540:FQ.R:=.le (.neg (.k 124)) (.v 16)
private noncomputable def cst72r541:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def cst72r542:FQ.R:=.le (.mul (-2) (.v 11)) (.v 15)
private noncomputable def cst72r543:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 0)) (.mul (8) (.v 11))) (.k 2)) (.v 10)
private noncomputable def cst72r544:FQ.R:=.le (.k 7) (.v 11)
private noncomputable def cst72r545:FQ.R:=.le (.v 7) (.k 6)
private noncomputable def cst72r546:FQ.R:=.le (.mul (4) (.v 6)) (.v 7)
private noncomputable def cst72r547:FQ.R:=.le (.add (.sub (.sub (.neg (.v 8)) (.v 8)) (.v 1)) (.mul (8) (.v 9))) (.v 10)
private noncomputable def cst72r548:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 12)) (.v 7)) (.v 4))
private noncomputable def cst72r549:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 8))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r550:FQ.R:=.le (.sub (.mul (4458) (.v 13)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 9))))) (.v 14)
private noncomputable def cst72r551:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 15))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 14)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r552:FQ.R:=.le (.k 8) (.v 9)
private noncomputable def cst72r553:FQ.R:=.le (.v 6) (.k 10)
private noncomputable def cst72r554:FQ.R:=.eq (.mul (32) (.v 10)) (.sub (.v 11) (.v 12))
private noncomputable def cst72r555:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 11)) (.v 5)) (.v 13))
private noncomputable def cst72r556:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 13))) (.mul (2) (.v 7))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r557:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 7) (.v 8)) (.mul (8) (.v 9))))) (.v 15)
private noncomputable def cst72r558:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 13))) (.mul (140) (.v 7))) (.mul (169) (.v 4))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 6))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r559:FQ.R:=.le (.mul (-2) (.v 7)) (.v 16)
private noncomputable def cst72r560:FQ.R:=.le (.k 1) (.v 14)
private noncomputable def cst72r561:FQ.R:=.le (.v 5) (.add (.v 4) (.v 0))
private noncomputable def cst72r562:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def cst72r563:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def cst72r564:FQ.R:=.eq (.add (.v 15) (.v 11)) (.add (.v 9) (.v 1))
private noncomputable def cst72r565:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def cst72r566:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 1)) (.mul (8) (.v 10))) (.k 2)) (.v 11)
private noncomputable def cst72r567:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 10))))) (.v 15)
private noncomputable def cst72r568:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 11))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r569:FQ.R:=.le (.v 15) (.neg (.k 139))
private noncomputable def cst72r570:FQ.R:=.eq (.add (.v 16) (.v 13)) (.add (.v 11) (.v 1))
private noncomputable def cst72r571:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def cst72r572:FQ.R:=.le (.add (.sub (.sub (.neg (.v 6)) (.v 6)) (.v 1)) (.mul (8) (.v 7))) (.v 8)
private noncomputable def cst72r573:FQ.R:=.eq (.mul (32) (.v 9)) (.sub (.v 10) (.v 2))
private noncomputable def cst72r574:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def cst72r575:FQ.R:=.eq (.v 11) (.mul (2) (.v 12))
private noncomputable def cst72r576:FQ.R:=.le (.v 9) (.add (.mul (2) (.v 13)) (.k 1))
private noncomputable def cst72r577:FQ.R:=.le (.sub (.mul (4458) (.v 13)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 7))))) (.v 14)
private noncomputable def cst72r578:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 15))) (.mul (322) (.v 8))) (.mul (264) (.v 11))) (.v 14)) (.mul (1946) (.v 16))) (.neg (.k 1))
private noncomputable def cst72r579:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def cst72r580:FQ.R:=.le (.neg (.k 8)) (.v 12)
private noncomputable def cst72r581:FQ.R:=.eq (.add (.v 11) (.v 10)) (.add (.v 8) (.v 1))
private noncomputable def cst72r582:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def cst72r583:FQ.R:=.eq (.v 14) (.mul (2) (.v 15))
private noncomputable def cst72r584:FQ.R:=.le (.v 15) (.neg (.k 9))
private noncomputable def cst72r585:FQ.R:=.eq (.add (.v 14) (.v 13)) (.add (.v 11) (.v 0))
private noncomputable def cst72r586:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 13))) (.add (.v 4) (.v 3))
private noncomputable def cst72r587:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 8)) (.mul (3) (.v 7))) (.mul (4) (.v 9))) (.mul (2) (.v 10))) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def cst72r588:FQ.R:=.le (.sub (.sub (.add (.add (.v 5) (.v 5)) (.v 0)) (.mul (8) (.v 11))) (.k 2)) (.v 12)
private noncomputable def cst72r589:FQ.R:=.eq (.v 13) (.mul (2) (.v 14))
private noncomputable def cst72r590:FQ.R:=.le (.v 6) (.k 16)
private noncomputable def cst72r591:FQ.R:=.le (.v 14) (.neg (.k 8))
private noncomputable def cst72r592:FQ.R:=.eq (.add (.v 13) (.v 16)) (.add (.v 12) (.v 0))
private noncomputable def cst72r593:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 16))) (.add (.v 4) (.v 3))
private noncomputable def cst72r594:FQ.R:=.le (.add (.v 8) (.v 0)) (.k 1)
private noncomputable def cst72r595:FQ.R:=.le (.sub (.mul (5) (.v 9)) (.mul (2) (.v 10))) (.v 11)
private noncomputable def cst72r596:FQ.R:=.le (.add (.sub (.sub (.neg (.v 6)) (.v 6)) (.v 1)) (.mul (8) (.v 13))) (.v 12)
private noncomputable def cst72r597:FQ.R:=.eq (.add (.v 14) (.v 16)) (.add (.v 12) (.v 1))
private noncomputable def cst72r598:FQ.R:=.le (.add (.v 11) (.mul (2) (.v 16))) (.add (.v 5) (.v 4))
private noncomputable def cst72r599:FQ.R:=.le (.sub (.mul (5) (.v 7)) (.mul (2) (.v 10))) (.v 11)
private noncomputable def cst72r600:FQ.R:=.le (.add (.sub (.sub (.neg (.v 8)) (.v 8)) (.v 1)) (.mul (8) (.v 12))) (.v 13)
private noncomputable def cst72r601:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 13))) (.mul (264) (.v 15))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r602:FQ.R:=.le (.neg (.k 2)) (.v 16)
private noncomputable def cst72r603:FQ.R:=.eq (.add (.v 15) (.v 14)) (.add (.v 13) (.v 1))
private noncomputable def cst72r604:FQ.R:=.le (.add (.v 11) (.mul (2) (.v 14))) (.add (.v 5) (.v 4))
private noncomputable def cst72r605:FQ.R:=.le (.add (.v 9) (.v 1)) (.add (.mul (8) (.v 10)) (.k 1))
private noncomputable def cst72r606:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 9) (.v 1)) (.mul (8) (.v 10))))) (.v 16)
private noncomputable def cst72r607:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 8))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r608:FQ.R:=.eq (.add (.v 14) (.v 12)) (.add (.v 8) (.v 1))
private noncomputable def cst72r609:FQ.R:=.le (.v 13) (.v 5)
private noncomputable def cst72r610:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 13))) (.add (.v 6) (.v 5))
private noncomputable def cst72r611:FQ.R:=.le (.add (.v 8) (.v 1)) (.add (.v 14) (.v 12))
private noncomputable def cst72r612:FQ.R:=.le (.mul (2) (.v 12)) (.add (.v 13) (.v 0))
private noncomputable def cst72r613:FQ.R:=.le (.sub (.neg (.v 12)) (.k 1)) (.v 14)
private noncomputable def cst72r614:FQ.R:=.le (.v 9) (.add (.mul (2) (.v 15)) (.k 1))
private noncomputable def cst72r615:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 6) (.v 7)) (.mul (8) (.v 8))))) (.v 16)
private noncomputable def cst72r616:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 13))) (.mul (140) (.v 6))) (.mul (169) (.v 4))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 5))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r617:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 13)
private noncomputable def cst72r618:FQ.R:=.eq (.mul (32) (.v 11)) (.sub (.v 12) (.v 13))
private noncomputable def cst72r619:FQ.R:=.le (.v 11) (.add (.mul (2) (.v 14)) (.k 1))
private noncomputable def cst72r620:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 8) (.v 9)) (.mul (8) (.v 10))))) (.v 15)
private noncomputable def cst72r621:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 7))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r622:FQ.R:=.le (.add (.sub (.add (.mul (2) (.v 12)) (.v 6)) (.v 2)) (.k 1)) (.v 5)
private noncomputable def cst72r623:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.add (.v 13) (.v 6)) (.v 12)) (.v 5)) (.v 2)) (.v 8)) (.k 5)) (.mul (5) (.v 16))
private noncomputable def cst72r624:FQ.R:=.le (.v 1) (.v 10)
private noncomputable def cst72r625:FQ.R:=.le (.mul (2) (.v 12)) (.add (.v 5) (.v 0))
private noncomputable def cst72r626:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 16))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 13))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r627:FQ.R:=.le (.add (.v 9) (.v 2)) (.add (.v 13) (.v 16))
private noncomputable def cst72r628:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 16))) (.add (.v 6) (.v 5))
private noncomputable def cst72r629:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 12))) (.add (.v 5) (.v 2))
private noncomputable def cst72r630:FQ.R:=.le (.sub (.sub (.add (.mul (3) (.v 8)) (.v 8)) (.mul (2) (.v 9))) (.v 6)) (.v 4)
private noncomputable def cst72r631:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 12)) (.mul (4458) (.v 10))) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 13))))) (.v 14)
private noncomputable def cst72r632:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 15))) (.mul (322) (.v 16))) (.mul (264) (.v 17))) (.v 14)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r633:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def cst72r634:FQ.R:=.le (.neg (.add (.sub (.v 3) (.v 4)) (.v 5))) (.v 16)
private noncomputable def cst72r635:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 8)) (.mul (3) (.v 0))) (.mul (4) (.v 9))) (.mul (2) (.v 10))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r636:FQ.R:=.le (.sub (.sub (.add (.mul (3) (.v 9)) (.v 9)) (.mul (2) (.v 10))) (.v 6)) (.v 4)
private noncomputable def cst72r637:FQ.R:=.le (.neg (.k 1)) (.v 11)
private noncomputable def cst72r638:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 1)) (.mul (8) (.v 12))) (.k 2)) (.v 11)
private noncomputable def cst72r639:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 15)) (.mul (4458) (.v 13))) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 12))))) (.v 16)
private noncomputable def cst72r640:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 11))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r641:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 7)) (.v 10)) (.v 7)) (.mul (2) (.v 8))) (.v 4)
private noncomputable def cst72r642:FQ.R:=.le (.sub (.sub (.add (.add (.v 10) (.v 10)) (.v 1)) (.mul (8) (.v 12))) (.k 2)) (.v 11)
private noncomputable def cst72r643:FQ.R:=.le (.mul (2) (.v 14)) (.add (.v 4) (.v 0))
private noncomputable def cst72r644:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def cst72r645:FQ.R:=.le (.k 0) (.add (.v 16) (.mul (200) (.sub (.add (.v 10) (.v 1)) (.mul (8) (.v 12)))))
private noncomputable def cst72r646:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 11))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r647:FQ.R:=.eq (.add (.v 11) (.v 1)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 9)) (.mul (2) (.v 13))) (.v 5)) (.v 4)) (.mul (4) (.v 14))) (.v 10)) (.v 15))
private noncomputable def cst72r648:FQ.R:=.le (.add (.v 11) (.v 1)) (.add (.v 17) (.v 13))
private noncomputable def cst72r649:FQ.R:=.eq (.add (.v 17) (.v 14)) (.add (.v 11) (.v 1))
private noncomputable def cst72r650:FQ.R:=.le (.neg (.add (.sub (.v 3) (.v 4)) (.v 5))) (.v 11)
private noncomputable def cst72r651:FQ.R:=.le (.sub (.mul (3) (.v 8)) (.mul (2) (.v 9))) (.add (.v 3) (.v 0))
private noncomputable def cst72r652:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 10)) (.mul (3) (.v 0))) (.mul (4) (.v 8))) (.mul (2) (.v 9))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r653:FQ.R:=.le (.add (.sub (.sub (.neg (.v 6)) (.v 6)) (.v 1)) (.mul (8) (.v 11))) (.v 12)
private noncomputable def cst72r654:FQ.R:=.le (.mul (2) (.v 15)) (.v 13)
private noncomputable def cst72r655:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 15)) (.mul (4458) (.v 13))) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 11))))) (.v 16)
private noncomputable def cst72r656:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 10))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r657:FQ.R:=.eq (.add (.v 17) (.v 14)) (.add (.v 12) (.v 1))
private noncomputable def cst72r658:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 5)) (.v 12)
private noncomputable def cst72r659:FQ.R:=.le (.sub (.mul (5) (.v 6)) (.mul (2) (.v 7))) (.v 8)
private noncomputable def cst72r660:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 9)) (.mul (3) (.v 0))) (.mul (4) (.v 6))) (.mul (2) (.v 7))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r661:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 6)) (.v 10)) (.v 6)) (.mul (2) (.v 7))) (.v 4)
private noncomputable def cst72r662:FQ.R:=.le (.sub (.neg (.v 14)) (.k 1)) (.v 16)
private noncomputable def cst72r663:FQ.R:=.le (.k 0) (.add (.v 17) (.mul (200) (.sub (.add (.v 10) (.v 1)) (.mul (8) (.v 12)))))
private noncomputable def cst72r664:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 9))) (.mul (322) (.v 11))) (.mul (264) (.v 16))) (.v 17)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r665:FQ.R:=.eq (.add (.v 16) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 8)) (.mul (2) (.v 13))) (.v 5)) (.v 4)) (.mul (4) (.v 14))) (.v 10)) (.v 15))
private noncomputable def cst72r666:FQ.R:=.le (.add (.sub (.sub (.neg (.v 7)) (.v 7)) (.v 3)) (.mul (8) (.v 9))) (.v 10)
private noncomputable def cst72r667:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 15)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 7) (.v 3)) (.mul (8) (.v 9))))) (.v 16)
private noncomputable def cst72r668:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 7))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 17))) (.mul (322) (.v 10))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r669:FQ.R:=.eq (.v 17) (.k 0)
private noncomputable def cst72r670:FQ.R:=.eq (.mul (32) (.v 8)) (.sub (.v 9) (.v 1))
private noncomputable def cst72r671:FQ.R:=.le (.mul (8) (.v 11)) (.add (.v 12) (.v 10))
private noncomputable def cst72r672:FQ.R:=.le (.sub (.v 12) (.k 1)) (.v 13)
private noncomputable def cst72r673:FQ.R:=.le (.mul (2) (.v 14)) (.v 11)
private noncomputable def cst72r674:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 15)) (.mul (2) (.add (.neg (.v 8)) (.v 8))))) (.mul (1600) (.v 14))) (.mul (200) (.v 10))) (.v 16)
private noncomputable def cst72r675:FQ.R:=.le (.v 8) (.add (.mul (2) (.v 15)) (.k 1))
private noncomputable def cst72r676:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 10))) (.mul (169) (.v 4))) (.mul (422) (.v 9))) (.mul (1219) (.v 6))) (.mul (1198) (.v 5))) (.mul (322) (.v 13))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r677:FQ.R:=.eq (.add (.v 17) (.v 9)) (.add (.v 13) (.v 0))
private noncomputable def cst72r678:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 1))) (.mul (2) (.v 8))) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def cst72r679:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 1)) (.v 9)) (.v 1)) (.mul (2) (.v 8))) (.v 2)
private noncomputable def cst72r680:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def cst72r681:FQ.R:=.le (.sub (.v 11) (.v 12)) (.add (.v 2) (.v 0))
private noncomputable def cst72r682:FQ.R:=.le (.sub (.mul (8) (.v 13)) (.mul (2) (.v 9))) (.v 12)
private noncomputable def cst72r683:FQ.R:=.le (.mul (2) (.v 14)) (.v 13)
private noncomputable def cst72r684:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 15)) (.mul (2) (.add (.neg (.v 10)) (.v 10))))) (.mul (1600) (.v 14))) (.mul (200) (.v 9))) (.v 16)
private noncomputable def cst72r685:FQ.R:=.le (.v 10) (.add (.mul (2) (.v 15)) (.k 1))
private noncomputable def cst72r686:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r687:FQ.R:=.eq (.add (.v 17) (.v 11)) (.add (.v 12) (.v 3))
private noncomputable def cst72r688:FQ.R:=.eq (.mul (32) (.v 8)) (.sub (.v 9) (.v 2))
private noncomputable def cst72r689:FQ.R:=.le (.sub (.v 11) (.k 1)) (.v 12)
private noncomputable def cst72r690:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 13)) (.mul (2) (.add (.neg (.v 8)) (.v 8))))) (.mul (1600) (.v 14))) (.mul (200) (.v 10))) (.v 15)
private noncomputable def cst72r691:FQ.R:=.le (.v 8) (.add (.mul (2) (.v 13)) (.k 1))
private noncomputable def cst72r692:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 16))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 15)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r693:FQ.R:=.le (.sub (.sub (.add (.mul (2) (.v 9)) (.mul (3) (.v 6))) (.v 4)) (.v 0)) (.mul (2) (.v 11))
private noncomputable def cst72r694:FQ.R:=.eq (.add (.v 17) (.v 9)) (.add (.v 12) (.v 1))
private noncomputable def cst72r695:FQ.R:=.le (.mul (2) (.v 8)) (.v 7)
private noncomputable def cst72r696:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 14)) (.mul (2) (.add (.neg (.v 9)) (.v 9))))) (.mul (1600) (.v 15))) (.mul (200) (.v 11))) (.v 16)
private noncomputable def cst72r697:FQ.R:=.le (.v 9) (.add (.mul (2) (.v 14)) (.k 1))
private noncomputable def cst72r698:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 11))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 13))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r699:FQ.R:=.le (.sub (.sub (.add (.mul (2) (.v 10)) (.mul (3) (.v 7))) (.v 4)) (.v 0)) (.mul (2) (.v 12))
private noncomputable def cst72r700:FQ.R:=.eq (.add (.v 17) (.v 10)) (.add (.v 13) (.v 1))
private noncomputable def cst72r701:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def cst72r702:FQ.R:=.le (.k 2) (.sub (.add (.v 4) (.v 0)) (.mul (3) (.v 7)))
private noncomputable def cst72r703:FQ.R:=.le (.sub (.mul (3) (.v 7)) (.mul (2) (.v 10))) (.add (.v 3) (.v 0))
private noncomputable def cst72r704:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 7)) (.v 8)) (.v 7)) (.mul (2) (.v 10))) (.v 4)
private noncomputable def cst72r705:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 13)) (.mul (2) (.add (.neg (.v 11)) (.v 11))))) (.mul (1600) (.v 14))) (.mul (200) (.v 8))) (.v 15)
private noncomputable def cst72r706:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 16))) (.mul (264) (.v 17))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r707:FQ.R:=.eq (.add (.v 17) (.v 12)) (.add (.v 16) (.v 1))
private noncomputable def cst72r708:FQ.R:=.le (.v 12) (.v 16)
private noncomputable def cst72r709:FQ.R:=.le (.add (.v 9) (.v 8)) (.add (.mul (8) (.v 10)) (.k 1))
private noncomputable def cst72r710:FQ.R:=.le (.sub (.v 9) (.k 1)) (.v 11)
private noncomputable def cst72r711:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 13)) (.mul (2) (.add (.neg (.v 14)) (.v 14))))) (.mul (1600) (.v 12))) (.mul (200) (.v 8))) (.v 15)
private noncomputable def cst72r712:FQ.R:=.le (.v 14) (.add (.mul (2) (.v 13)) (.k 1))
private noncomputable def cst72r713:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 16))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 11))) (.mul (264) (.v 17))) (.v 15)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r714:FQ.R:=.le (.sub (.sub (.add (.mul (2) (.v 16)) (.mul (3) (.v 1))) (.v 2)) (.v 0)) (.mul (2) (.v 9))
private noncomputable def cst72r715:FQ.R:=.eq (.add (.v 17) (.v 16)) (.add (.v 11) (.v 3))
private noncomputable def cst72r716:FQ.R:=.le (.mul (2) (.v 14)) (.add (.v 5) (.v 0))
private noncomputable def cst72r717:FQ.R:=.le (.v 12) (.add (.mul (2) (.v 16)) (.k 1))
private noncomputable def cst72r718:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 11))))) (.v 17)
private noncomputable def cst72r719:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r720:FQ.R:=.eq (.add (.v 15) (.v 13)) (.add (.v 9) (.v 2))
private noncomputable def cst72r721:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 1)) (.mul (8) (.v 12))) (.k 2)) (.v 13)
private noncomputable def cst72r722:FQ.R:=.eq (.mul (32) (.v 14)) (.sub (.v 15) (.v 2))
private noncomputable def cst72r723:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 15)) (.v 8)) (.v 4))
private noncomputable def cst72r724:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 6))) (.mul (1198) (.v 0))) (.mul (322) (.v 13))) (.mul (264) (.v 16))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r725:FQ.R:=.le (.neg (.k 138)) (.v 17)
private noncomputable def cst72r726:FQ.R:=.eq (.add (.v 16) (.v 15)) (.add (.v 13) (.v 1))
private noncomputable def cst72r727:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 10))))) (.v 17)
private noncomputable def cst72r728:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r729:FQ.R:=.eq (.add (.v 15) (.v 13)) (.add (.v 11) (.v 1))
private noncomputable def cst72r730:FQ.R:=.le (.k 24) (.v 9)
private noncomputable def cst72r731:FQ.R:=.le (.mul (2) (.v 9)) (.v 7)
private noncomputable def cst72r732:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 14)) (.v 8)) (.v 5))
private noncomputable def cst72r733:FQ.R:=.le (.v 13) (.add (.mul (2) (.v 15)) (.k 1))
private noncomputable def cst72r734:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 11) (.v 2)) (.mul (8) (.v 12))))) (.v 16)
private noncomputable def cst72r735:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 11))) (.mul (169) (.v 6))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 10))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r736:FQ.R:=.eq (.add (.v 17) (.v 14)) (.add (.v 10) (.v 2))
private noncomputable def cst72r737:FQ.R:=.le (.k 3) (.v 9)
private noncomputable def cst72r738:FQ.R:=.le (.sub (.mul (4458) (.v 13)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 8))))) (.v 14)
private noncomputable def cst72r739:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 15))) (.mul (322) (.v 9))) (.mul (264) (.v 16))) (.v 14)) (.mul (1946) (.v 17))) (.neg (.k 1))
private noncomputable def cst72r740:FQ.R:=.le (.v 5) (.k 32)
private noncomputable def cst72r741:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def cst72r742:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 11))) (.mul (264) (.v 14))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r743:FQ.R:=.le (.neg (.k 8)) (.v 15)
private noncomputable def cst72r744:FQ.R:=.eq (.add (.v 14) (.v 13)) (.add (.v 11) (.v 1))
private noncomputable def cst72r745:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 8))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r746:FQ.R:=.le (.k 9) (.v 14)
private noncomputable def cst72r747:FQ.R:=.eq (.add (.v 17) (.v 12)) (.add (.v 8) (.v 1))
private noncomputable def cst72r748:FQ.R:=.le (.add (.sub (.sub (.neg (.v 6)) (.v 6)) (.v 1)) (.mul (8) (.v 12))) (.v 11)
private noncomputable def cst72r749:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 12))))) (.v 16)
private noncomputable def cst72r750:FQ.R:=.le (.k 19) (.v 7)
private noncomputable def cst72r751:FQ.R:=.le (.v 9) (.k 2)
private noncomputable def cst72r752:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def cst72r753:FQ.R:=.le (.v 5) (.k 41)
private noncomputable def cst72r754:FQ.R:=.le (.mul (-2) (.v 6)) (.v 16)
private noncomputable def cst72r755:FQ.R:=.le (.k 5) (.v 8)
private noncomputable def cst72r756:FQ.R:=.le (.k 11) (.v 7)
private noncomputable def cst72r757:FQ.R:=.le (.sub (.sub (.add (.add (.v 10) (.v 10)) (.v 2)) (.mul (8) (.v 11))) (.k 2)) (.v 12)
private noncomputable def cst72r758:FQ.R:=.le (.add (.v 10) (.v 2)) (.add (.mul (8) (.v 11)) (.k 1))
private noncomputable def cst72r759:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r760:FQ.R:=.le (.mul (-2) (.v 10)) (.v 17)
private noncomputable def cst72r761:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 13)) (.v 14)) (.v 4))
private noncomputable def cst72r762:FQ.R:=.le (.v 12) (.add (.mul (2) (.v 15)) (.k 1))
private noncomputable def cst72r763:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 10))))) (.v 16)
private noncomputable def cst72r764:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 11))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r765:FQ.R:=.le (.k 12) (.v 9)
private noncomputable def cst72r766:FQ.R:=.le (.mul (-2) (.v 8)) (.v 17)
private noncomputable def cst72r767:FQ.R:=.le (.v 11) (.k 6)
private noncomputable def cst72r768:FQ.R:=.le (.v 7) (.add (.mul (2) (.v 8)) (.k 1))
private noncomputable def cst72r769:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 12)) (.v 9)) (.v 4))
private noncomputable def cst72r770:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 13))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r771:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 13) (.v 1)) (.mul (8) (.v 15))))) (.v 16)
private noncomputable def cst72r772:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 13))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r773:FQ.R:=.le (.mul (-2) (.v 13)) (.v 17)
private noncomputable def cst72r774:FQ.R:=.le (.k 6) (.v 15)
private noncomputable def cst72r775:FQ.R:=.le (.sub (.sub (.add (.add (.v 10) (.v 10)) (.v 1)) (.mul (8) (.v 11))) (.k 2)) (.v 12)
private noncomputable def cst72r776:FQ.R:=.le (.add (.v 10) (.v 1)) (.add (.mul (8) (.v 11)) (.k 1))
private noncomputable def cst72r777:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 10) (.v 1)) (.mul (8) (.v 11))))) (.v 16)
private noncomputable def cst72r778:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 6))) (.mul (1198) (.v 0))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r779:FQ.R:=.eq (.sub (.v 5) (.v 9)) (.mul (2) (.v 10))
private noncomputable def cst72r780:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 2)) (.mul (8) (.v 12))) (.k 2)) (.v 11)
private noncomputable def cst72r781:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 9) (.v 2)) (.mul (8) (.v 12))))) (.v 16)
private noncomputable def cst72r782:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 11))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r783:FQ.R:=.le (.k 16) (.v 10)
private noncomputable def cst72r784:FQ.R:=.le (.mul (-2) (.v 9)) (.v 17)
private noncomputable def cst72r785:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 9))) (.mul (4) (.v 6))) (.mul (2) (.v 7))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r786:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 9))) (.mul (1198) (.v 0))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r787:FQ.R:=.le (.v 11) (.k 7)
private noncomputable def cst72r788:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def cst72r789:FQ.R:=.le (.k 7) (.v 6)
private noncomputable def cst72r790:FQ.R:=.le (.k 5) (.v 9)
private noncomputable def cst72r791:FQ.R:=.le (.v 11) (.k 8)
private noncomputable def cst72r792:FQ.R:=.le (.k 6) (.v 9)
private noncomputable def cst72r793:FQ.R:=.le (.v 11) (.k 9)
private noncomputable def cst72r794:FQ.R:=.le (.add (.sub (.sub (.neg (.v 11)) (.v 11)) (.v 1)) (.mul (8) (.v 12))) (.v 10)
private noncomputable def cst72r795:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 14)) (.mul (4) (.v 4))) (.mul (2) (.v 11))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r796:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 11) (.v 1)) (.mul (8) (.v 12))))) (.v 16)
private noncomputable def cst72r797:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 11))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 9))) (.mul (322) (.v 10))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r798:FQ.R:=.le (.k 10) (.v 12)
private noncomputable def cst72r799:FQ.R:=.le (.mul (-2) (.v 11)) (.v 17)
private noncomputable def cst72r800:FQ.R:=.le (.v 7) (.k 9)
private noncomputable def cst72r801:FQ.R:=.le (.v 11) (.k 10)
private noncomputable def cst72r802:FQ.R:=.le (.k 10) (.v 9)
private noncomputable def cst72r803:FQ.R:=.le (.sub (.mul (5) (.v 7)) (.mul (2) (.v 9))) (.v 8)
private noncomputable def cst72r804:FQ.R:=.le (.sub (.sub (.add (.add (.v 11) (.v 11)) (.v 1)) (.mul (8) (.v 12))) (.k 2)) (.v 10)
private noncomputable def cst72r805:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 11))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r806:FQ.R:=.le (.v 9) (.k 11)
private noncomputable def cst72r807:FQ.R:=.le (.k 11) (.v 12)
private noncomputable def cst72r808:FQ.R:=.le (.mul (3) (.v 2)) (.v 3)
private noncomputable def cst72r809:FQ.R:=.eq (.v 4) (.add (.sub (.add (.v 5) (.v 6)) (.v 3)) (.v 7))
private noncomputable def cst72r810:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.mul (3) (.v 2))) (.sub (.mul (2) (.v 6)) (.v 7))
private noncomputable def cst72r811:FQ.R:=.le (.mul (4) (.v 2)) (.v 8)
private noncomputable def cst72r812:FQ.R:=.le (.mul (2) (.v 9)) (.v 2)
private noncomputable def cst72r813:FQ.R:=.le (.sub (.sub (.add (.add (.v 10) (.v 10)) (.v 4)) (.mul (8) (.v 11))) (.k 2)) (.v 12)
private noncomputable def cst72r814:FQ.R:=.eq (.mul (32) (.v 13)) (.sub (.v 14) (.v 5))
private noncomputable def cst72r815:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 14)) (.v 8)) (.v 3))
private noncomputable def cst72r816:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 10) (.v 4)) (.mul (8) (.v 11))))) (.v 16)
private noncomputable def cst72r817:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 6)) (.mul (463) (.v 3))) (.mul (140) (.v 10))) (.mul (169) (.v 7))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r818:FQ.R:=.le (.v 11) (.k 11)
private noncomputable def cst72r819:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 7)) (.v 10)) (.v 7)) (.mul (2) (.v 9))) (.v 4)
private noncomputable def cst72r820:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 14)) (.mul (4) (.v 4))) (.mul (2) (.v 10))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r821:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 10) (.v 1)) (.mul (8) (.v 12))))) (.v 16)
private noncomputable def cst72r822:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 11))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r823:FQ.R:=.le (.k 12) (.v 12)
private noncomputable def cst72r824:FQ.R:=.le (.v 6) (.add (.mul (2) (.v 7)) (.k 1))
private noncomputable def cst72r825:FQ.R:=.le (.v 8) (.v 9)
private noncomputable def cst72r826:FQ.R:=.le (.mul (2) (.v 12)) (.add (.v 4) (.v 0))
private noncomputable def cst72r827:FQ.R:=.le (.v 14) (.add (.mul (2) (.v 15)) (.k 1))
private noncomputable def cst72r828:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 17))) (.mul (264) (.v 13))) (.v 16)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r829:FQ.R:=.le (.mul (2) (.v 11)) (.add (.v 5) (.v 4))
private noncomputable def cst72r830:FQ.R:=.eq (.add (.v 13) (.v 11)) (.add (.v 17) (.v 1))
private noncomputable def cst72r831:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 11) (.v 1)) (.mul (8) (.v 15))))) (.v 16)
private noncomputable def cst72r832:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 11))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 17))) (.mul (264) (.v 12))) (.v 16)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r833:FQ.R:=.le (.v 5) (.k 31)
private noncomputable def cst72r834:FQ.R:=.eq (.add (.v 12) (.v 10)) (.add (.v 17) (.v 1))
private noncomputable def cst72r835:FQ.R:=.le (.add (.v 7) (.mul (2) (.v 10))) (.add (.v 5) (.v 4))
private noncomputable def cst72r836:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 1)) (.mul (8) (.v 11))) (.k 2)) (.v 12)
private noncomputable def cst72r837:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 8))) (.mul (1198) (.v 0))) (.mul (322) (.v 12))) (.mul (264) (.v 15))) (.v 16)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r838:FQ.R:=.eq (.add (.v 15) (.v 14)) (.add (.v 12) (.v 1))
private noncomputable def cst72r839:FQ.R:=.le (.add (.v 17) (.mul (2) (.v 14))) (.add (.v 5) (.v 4))
private noncomputable def cst72r840:FQ.R:=.le (.v 8) (.add (.mul (2) (.v 9)) (.k 1))
private noncomputable def cst72r841:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 11)) (.mul (3) (.v 0))) (.mul (4) (.v 8))) (.mul (2) (.v 9))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r842:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 1)) (.mul (8) (.v 12))) (.k 2)) (.v 13)
private noncomputable def cst72r843:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 16))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 13))) (.mul (264) (.v 14))) (.v 17)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r844:FQ.R:=.le (.neg (.k 2)) (.v 17)
private noncomputable def cst72r845:FQ.R:=.eq (.add (.v 14) (.v 16)) (.add (.v 13) (.v 1))
private noncomputable def cst72r846:FQ.R:=.le (.add (.v 10) (.mul (2) (.v 16))) (.add (.v 5) (.v 4))
private noncomputable def cst72r847:FQ.R:=.le (.k 17) (.v 7)
private noncomputable def cst72r848:FQ.R:=.le (.add (.v 9) (.mul (2) (.v 14))) (.add (.v 6) (.v 5))
private noncomputable def cst72r849:FQ.R:=.le (.add (.v 0) (.v 10)) (.k 1)
private noncomputable def cst72r850:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def cst72r851:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 11))))) (.v 16)
private noncomputable def cst72r852:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 10))) (.mul (322) (.v 17))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r853:FQ.R:=.eq (.add (.v 14) (.v 12)) (.add (.v 17) (.v 1))
private noncomputable def cst72r854:FQ.R:=.le (.sub (.sub (.add (.add (.v 11) (.v 11)) (.v 4)) (.mul (8) (.v 12))) (.k 2)) (.v 10)
private noncomputable def cst72r855:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 11) (.v 4)) (.mul (8) (.v 12))))) (.v 16)
private noncomputable def cst72r856:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 6)) (.mul (463) (.v 3))) (.mul (140) (.v 11))) (.mul (169) (.v 7))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 10))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r857:FQ.R:=.eq (.add (.v 17) (.v 14)) (.add (.v 10) (.v 4))
private noncomputable def cst72r858:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 14))) (.add (.v 7) (.v 3))
private noncomputable def cst72r859:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 14))) (.add (.v 6) (.v 5))
private noncomputable def cst72r860:FQ.R:=.le (.mul (2) (.v 13)) (.add (.v 3) (.v 0))
private noncomputable def cst72r861:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 6)) (.mul (463) (.v 3))) (.mul (140) (.v 11))) (.mul (169) (.v 7))) (.mul (422) (.v 17))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 10))) (.mul (264) (.v 14))) (.v 16)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r862:FQ.R:=.eq (.add (.v 14) (.v 17)) (.add (.v 10) (.v 4))
private noncomputable def cst72r863:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 17))) (.add (.v 7) (.v 3))
private noncomputable def cst72r864:FQ.R:=.le (.sub (.mul (2) (.v 13)) (.v 0)) (.v 5)
private noncomputable def cst72r865:FQ.R:=.le (.add (.v 9) (.v 2)) (.add (.v 15) (.v 13))
private noncomputable def cst72r866:FQ.R:=.le (.add (.v 4) (.k 1)) (.sub (.add (.mul (2) (.v 10)) (.v 17)) (.v 13))
private noncomputable def cst72r867:FQ.R:=.le (.add (.mul (2) (.v 10)) (.mul (3) (.v 2))) (.add (.v 13) (.v 0))
private noncomputable def cst72r868:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.add (.v 11) (.v 17)) (.v 10)) (.v 4)) (.v 13)) (.v 6)) (.k 5)) (.mul (5) (.v 14))
private noncomputable def cst72r869:FQ.R:=.le (.add (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 5)) (.k 1)) (.v 6)
private noncomputable def cst72r870:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def cst72r871:FQ.R:=.le (.sub (.neg (.v 13)) (.k 1)) (.v 15)
private noncomputable def cst72r872:FQ.R:=.le (.v 11) (.add (.mul (2) (.v 16)) (.k 1))
private noncomputable def cst72r873:FQ.R:=.le (.k 0) (.add (.v 17) (.mul (200) (.sub (.add (.v 8) (.v 3)) (.mul (8) (.v 9)))))
private noncomputable def cst72r874:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 18))) (.mul (322) (.v 10))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r875:FQ.R:=.le (.v 16) (.neg (.k 1))
private noncomputable def cst72r876:FQ.R:=.eq (.v 18) (.k 0)
private noncomputable def cst72r877:FQ.R:=.eq (.add (.v 10) (.v 3)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 4) (.v 7)) (.mul (2) (.v 12))) (.v 6)) (.v 2)) (.mul (4) (.v 13))) (.v 8)) (.v 14))
private noncomputable def cst72r878:FQ.R:=.le (.sub (.sub (.add (.sub (.sub (.add (.add (.v 4) (.v 7)) (.mul (2) (.v 12))) (.v 6)) (.v 2)) (.mul (4) (.v 13))) (.v 8)) (.v 14)) (.add (.v 10) (.v 3))
private noncomputable def cst72r879:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 15)) (.mul (4458) (.v 10))) (.mul (200) (.sub (.add (.v 7) (.v 8)) (.mul (8) (.v 9))))) (.v 16)
private noncomputable def cst72r880:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 17))) (.mul (140) (.v 7))) (.mul (169) (.v 4))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 6))) (.mul (264) (.v 18))) (.v 16)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r881:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def cst72r882:FQ.R:=.eq (.add (.v 18) (.v 11)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 12) (.v 5)) (.mul (2) (.v 11))) (.v 4)) (.v 17)) (.mul (4) (.v 13))) (.v 7)) (.v 14))
private noncomputable def cst72r883:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 3)) (.mul (8) (.v 10))) (.k 2)) (.v 8)
private noncomputable def cst72r884:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 16)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 9) (.v 3)) (.mul (8) (.v 10))))) (.v 17)
private noncomputable def cst72r885:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 2))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 18))) (.mul (322) (.v 8))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r886:FQ.R:=.le (.k 4) (.v 10)
private noncomputable def cst72r887:FQ.R:=.le (.neg (.k 1)) (.v 16)
private noncomputable def cst72r888:FQ.R:=.eq (.add (.v 15) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 4) (.v 7)) (.mul (2) (.v 12))) (.v 6)) (.v 2)) (.mul (4) (.v 14))) (.v 9)) (.v 13))
private noncomputable def cst72r889:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 2)) (.mul (8) (.v 9))) (.k 2)) (.v 10)
private noncomputable def cst72r890:FQ.R:=.eq (.mul (32) (.v 11)) (.sub (.v 12) (.v 3))
private noncomputable def cst72r891:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 8) (.v 2)) (.mul (8) (.v 9))))) (.v 15)
private noncomputable def cst72r892:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r893:FQ.R:=.eq (.add (.v 10) (.v 2)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 12))) (.v 6)) (.v 5)) (.mul (4) (.v 18))) (.v 8)) (.v 13))
private noncomputable def cst72r894:FQ.R:=.le (.add (.v 10) (.v 2)) (.add (.v 16) (.v 12))
private noncomputable def cst72r895:FQ.R:=.le (.k 1) (.v 18)
private noncomputable def cst72r896:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 2)) (.mul (8) (.v 10))) (.k 2)) (.v 8)
private noncomputable def cst72r897:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 14)) (.mul (4458) (.v 11))) (.mul (200) (.sub (.add (.v 9) (.v 2)) (.mul (8) (.v 10))))) (.v 15)
private noncomputable def cst72r898:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 8))) (.mul (264) (.v 16))) (.v 15)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r899:FQ.R:=.eq (.add (.v 16) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 12))) (.v 6)) (.v 5)) (.mul (4) (.v 18))) (.v 9)) (.v 13))
private noncomputable def cst72r900:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 1)) (.mul (8) (.v 10))) (.k 2)) (.v 11)
private noncomputable def cst72r901:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 16)) (.mul (4458) (.v 12))) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 10))))) (.v 17)
private noncomputable def cst72r902:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 18))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r903:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 5)) (.v 11)
private noncomputable def cst72r904:FQ.R:=.le (.k 32) (.v 9)
private noncomputable def cst72r905:FQ.R:=.le (.v 16) (.add (.mul (2) (.v 17)) (.k 1))
private noncomputable def cst72r906:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 13))))) (.v 18)
private noncomputable def cst72r907:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r908:FQ.R:=.le (.sub (.sub (.add (.v 8) (.mul (2) (.v 9))) (.v 6)) (.v 5)) (.v 11)
private noncomputable def cst72r909:FQ.R:=.eq (.add (.v 15) (.v 9)) (.add (.v 12) (.v 2))
private noncomputable def cst72r910:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 12))))) (.v 18)
private noncomputable def cst72r911:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r912:FQ.R:=.eq (.add (.v 11) (.v 2)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 9))) (.v 6)) (.v 5)) (.mul (4) (.v 13))) (.v 10)) (.v 14))
private noncomputable def cst72r913:FQ.R:=.le (.add (.v 10) (.v 8)) (.add (.mul (8) (.v 11)) (.k 1))
private noncomputable def cst72r914:FQ.R:=.le (.sub (.v 10) (.k 1)) (.v 12)
private noncomputable def cst72r915:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 14)) (.mul (2) (.add (.neg (.v 15)) (.v 15))))) (.mul (1600) (.v 13))) (.mul (200) (.v 8))) (.v 16)
private noncomputable def cst72r916:FQ.R:=.le (.mul (2) (.v 17)) (.add (.v 4) (.v 0))
private noncomputable def cst72r917:FQ.R:=.le (.sub (.neg (.v 17)) (.k 1)) (.v 18)
private noncomputable def cst72r918:FQ.R:=.le (.v 15) (.add (.mul (2) (.v 14)) (.k 1))
private noncomputable def cst72r919:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 16)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r920:FQ.R:=.le (.sub (.sub (.add (.mul (2) (.v 9)) (.mul (3) (.v 7))) (.v 4)) (.v 0)) (.mul (2) (.v 10))
private noncomputable def cst72r921:FQ.R:=.eq (.add (.v 18) (.v 9)) (.add (.v 12) (.v 1))
private noncomputable def cst72r922:FQ.R:=.le (.mul (8) (.v 12)) (.add (.v 13) (.v 8))
private noncomputable def cst72r923:FQ.R:=.le (.sub (.v 13) (.k 1)) (.v 14)
private noncomputable def cst72r924:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def cst72r925:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 16)) (.mul (2) (.add (.neg (.v 10)) (.v 10))))) (.mul (1600) (.v 15))) (.mul (200) (.v 8))) (.v 17)
private noncomputable def cst72r926:FQ.R:=.le (.v 10) (.add (.mul (2) (.v 16)) (.k 1))
private noncomputable def cst72r927:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 14))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r928:FQ.R:=.eq (.add (.v 18) (.v 11)) (.add (.v 14) (.v 1))
private noncomputable def cst72r929:FQ.R:=.le (.mul (8) (.v 11)) (.add (.v 12) (.v 6))
private noncomputable def cst72r930:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 15)) (.mul (2) (.add (.neg (.v 9)) (.v 9))))) (.mul (1600) (.v 14))) (.mul (200) (.v 6))) (.v 16)
private noncomputable def cst72r931:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 13))) (.mul (264) (.v 17))) (.v 16)) (.mul (1946) (.v 18))) (.neg (.k 1))
private noncomputable def cst72r932:FQ.R:=.le (.sub (.mul (8) (.v 13)) (.mul (2) (.v 6))) (.v 14)
private noncomputable def cst72r933:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 16)) (.mul (2) (.add (.neg (.v 11)) (.v 11))))) (.mul (1600) (.v 15))) (.mul (200) (.v 6))) (.v 17)
private noncomputable def cst72r934:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 14))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r935:FQ.R:=.eq (.add (.v 18) (.v 12)) (.add (.v 14) (.v 1))
private noncomputable def cst72r936:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def cst72r937:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 11))))) (.v 18)
private noncomputable def cst72r938:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r939:FQ.R:=.eq (.add (.v 9) (.v 2)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 12))) (.v 6)) (.v 5)) (.mul (4) (.v 14))) (.v 10)) (.v 13))
private noncomputable def cst72r940:FQ.R:=.le (.add (.v 9) (.v 2)) (.add (.v 15) (.v 12))
private noncomputable def cst72r941:FQ.R:=.le (.v 6) (.v 10)
private noncomputable def cst72r942:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 13)) (.v 9)) (.v 4))
private noncomputable def cst72r943:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 10) (.v 1)) (.mul (8) (.v 11))))) (.v 17)
private noncomputable def cst72r944:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 18))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r945:FQ.R:=.eq (.add (.v 15) (.v 13)) (.add (.v 18) (.v 1))
private noncomputable def cst72r946:FQ.R:=.le (.v 14) (.add (.mul (2) (.v 16)) (.k 1))
private noncomputable def cst72r947:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 9) (.v 1)) (.mul (8) (.v 12))))) (.v 17)
private noncomputable def cst72r948:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 6))) (.mul (1198) (.v 0))) (.mul (322) (.v 13))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r949:FQ.R:=.eq (.add (.v 18) (.v 15)) (.add (.v 13) (.v 1))
private noncomputable def cst72r950:FQ.R:=.le (.v 17) (.neg (.k 139))
private noncomputable def cst72r951:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 1)) (.mul (8) (.v 11))) (.k 2)) (.v 12)
private noncomputable def cst72r952:FQ.R:=.le (.mul (2) (.v 15)) (.add (.v 4) (.v 6))
private noncomputable def cst72r953:FQ.R:=.le (.sub (.neg (.v 15)) (.k 1)) (.v 16)
private noncomputable def cst72r954:FQ.R:=.le (.v 13) (.add (.mul (2) (.v 17)) (.k 1))
private noncomputable def cst72r955:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 9) (.v 1)) (.mul (8) (.v 11))))) (.v 18)
private noncomputable def cst72r956:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 6))) (.mul (1198) (.v 0))) (.mul (322) (.v 12))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r957:FQ.R:=.eq (.add (.v 16) (.v 14)) (.add (.v 12) (.v 1))
private noncomputable def cst72r958:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 15)) (.v 10)) (.v 4))
private noncomputable def cst72r959:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 13))))) (.v 17)
private noncomputable def cst72r960:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r961:FQ.R:=.eq (.add (.v 18) (.v 15)) (.add (.v 12) (.v 1))
private noncomputable def cst72r962:FQ.R:=.le (.k 24) (.v 7)
private noncomputable def cst72r963:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 10)) (.v 11)) (.v 4))
private noncomputable def cst72r964:FQ.R:=.le (.sub (.mul (4458) (.v 14)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 15))))) (.v 16)
private noncomputable def cst72r965:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 17))) (.mul (264) (.v 12))) (.v 16)) (.mul (1946) (.v 18))) (.neg (.k 1))
private noncomputable def cst72r966:FQ.R:=.le (.v 18) (.k 0)
private noncomputable def cst72r967:FQ.R:=.eq (.sub (.v 5) (.v 7)) (.mul (2) (.v 8))
private noncomputable def cst72r968:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.mul (4) (.v 9))) (.mul (2) (.v 10))) (.sub (.mul (2) (.v 4)) (.v 6))
private noncomputable def cst72r969:FQ.R:=.le (.sub (.sub (.add (.add (.v 7) (.v 7)) (.v 2)) (.mul (8) (.v 13))) (.k 2)) (.v 12)
private noncomputable def cst72r970:FQ.R:=.eq (.mul (32) (.v 14)) (.sub (.v 15) (.v 3))
private noncomputable def cst72r971:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 15)) (.v 11)) (.v 5))
private noncomputable def cst72r972:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 7) (.v 2)) (.mul (8) (.v 13))))) (.v 17)
private noncomputable def cst72r973:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 7))) (.mul (169) (.v 6))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r974:FQ.R:=.eq (.add (.v 18) (.v 15)) (.add (.v 12) (.v 2))
private noncomputable def cst72r975:FQ.R:=.le (.k 16) (.v 8)
private noncomputable def cst72r976:FQ.R:=.le (.v 12) (.add (.mul (2) (.v 17)) (.k 1))
private noncomputable def cst72r977:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r978:FQ.R:=.eq (.add (.v 16) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 13))) (.v 6)) (.v 5)) (.mul (4) (.v 15))) (.v 10)) (.v 14))
private noncomputable def cst72r979:FQ.R:=.le (.add (.v 9) (.v 2)) (.add (.v 16) (.v 13))
private noncomputable def cst72r980:FQ.R:=.le (.v 1) (.v 7)
private noncomputable def cst72r981:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 7) (.v 8)) (.mul (8) (.v 9))))) (.v 18)
private noncomputable def cst72r982:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 13))) (.mul (140) (.v 7))) (.mul (169) (.v 4))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 6))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r983:FQ.R:=.eq (.add (.v 16) (.v 11)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 12) (.v 5)) (.mul (2) (.v 11))) (.v 4)) (.v 13)) (.mul (4) (.v 15))) (.v 7)) (.v 14))
private noncomputable def cst72r984:FQ.R:=.le (.k 1) (.v 17)
private noncomputable def cst72r985:FQ.R:=.le (.v 1) (.v 9)
private noncomputable def cst72r986:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 9) (.v 2)) (.mul (8) (.v 10))))) (.v 18)
private noncomputable def cst72r987:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 11))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r988:FQ.R:=.eq (.add (.v 16) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 13))) (.v 6)) (.v 5)) (.mul (4) (.v 15))) (.v 9)) (.v 14))
private noncomputable def cst72r989:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def cst72r990:FQ.R:=.le (.sub (.sub (.add (.add (.v 10) (.v 10)) (.v 1)) (.mul (8) (.v 11))) (.k 2)) (.v 9)
private noncomputable def cst72r991:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def cst72r992:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 10))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r993:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 10) (.v 1)) (.mul (8) (.v 11))))) (.v 18)
private noncomputable def cst72r994:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 9))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r995:FQ.R:=.eq (.add (.v 16) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 8)) (.mul (2) (.v 13))) (.v 5)) (.v 4)) (.mul (4) (.v 15))) (.v 10)) (.v 14))
private noncomputable def cst72r996:FQ.R:=.le (.k 21) (.v 11)
private noncomputable def cst72r997:FQ.R:=.le (.sub (.sub (.add (.add (.v 7) (.v 7)) (.v 2)) (.mul (8) (.v 12))) (.k 2)) (.v 13)
private noncomputable def cst72r998:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 7) (.v 2)) (.mul (8) (.v 12))))) (.v 17)
private noncomputable def cst72r999:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 7))) (.mul (169) (.v 6))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 13))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1000:FQ.R:=.le (.mul (-2) (.v 7)) (.v 18)
private noncomputable def cst72r1001:FQ.R:=.le (.v 12) (.k 5)
private noncomputable def cst72r1002:FQ.R:=.le (.k 11) (.v 8)
private noncomputable def cst72r1003:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 14)) (.v 10)) (.v 4))
private noncomputable def cst72r1004:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 14)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1005:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 17))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 16)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1006:FQ.R:=.le (.v 16) (.neg (.k 125))
private noncomputable def cst72r1007:FQ.R:=.le (.v 7) (.k 12)
private noncomputable def cst72r1008:FQ.R:=.le (.mul (-2) (.v 6)) (.v 18)
private noncomputable def cst72r1009:FQ.R:=.le (.k 6) (.v 11)
private noncomputable def cst72r1010:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 14)) (.v 11)) (.v 4))
private noncomputable def cst72r1011:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 14)) (.mul (4) (.v 4))) (.mul (2) (.v 8))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1012:FQ.R:=.le (.sub (.mul (4458) (.v 15)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 16))))) (.v 17)
private noncomputable def cst72r1013:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1014:FQ.R:=.le (.v 9) (.k 19)
private noncomputable def cst72r1015:FQ.R:=.le (.k 7) (.v 16)
private noncomputable def cst72r1016:FQ.R:=.le (.mul (-2) (.v 8)) (.v 18)
private noncomputable def cst72r1017:FQ.R:=.le (.v 5) (.k 53)
private noncomputable def cst72r1018:FQ.R:=.le (.sub (.sub (.add (.add (.v 6) (.v 6)) (.v 1)) (.mul (8) (.v 13))) (.k 2)) (.v 12)
private noncomputable def cst72r1019:FQ.R:=.le (.v 13) (.k 7)
private noncomputable def cst72r1020:FQ.R:=.le (.k 18) (.v 7)
private noncomputable def cst72r1021:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 0))) (.mul (4) (.v 7))) (.mul (2) (.v 10))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r1022:FQ.R:=.le (.sub (.sub (.add (.add (.v 8) (.v 8)) (.v 1)) (.mul (8) (.v 13))) (.k 2)) (.v 12)
private noncomputable def cst72r1023:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 15)) (.v 11)) (.v 4))
private noncomputable def cst72r1024:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 13))))) (.v 17)
private noncomputable def cst72r1025:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1026:FQ.R:=.le (.k 20) (.v 9)
private noncomputable def cst72r1027:FQ.R:=.le (.add (.sub (.sub (.neg (.v 5)) (.v 5)) (.v 0)) (.mul (8) (.v 12))) (.v 13)
private noncomputable def cst72r1028:FQ.R:=.eq (.mul (32) (.v 14)) (.sub (.v 15) (.v 1))
private noncomputable def cst72r1029:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 15)) (.v 11)) (.v 3))
private noncomputable def cst72r1030:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 15)) (.mul (4) (.v 3))) (.mul (2) (.v 5))) (.mul (5) (.v 7))) (.k 2))
private noncomputable def cst72r1031:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 5) (.v 0)) (.mul (8) (.v 12))))) (.v 17)
private noncomputable def cst72r1032:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 5))) (.mul (169) (.v 4))) (.mul (422) (.v 15))) (.mul (1219) (.v 7))) (.mul (1198) (.v 8))) (.mul (322) (.v 13))) (.mul (264) (.v 18))) (.v 17)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1033:FQ.R:=.le (.k 8) (.v 12)
private noncomputable def cst72r1034:FQ.R:=.le (.v 6) (.k 22)
private noncomputable def cst72r1035:FQ.R:=.le (.mul (-2) (.v 5)) (.v 18)
private noncomputable def cst72r1036:FQ.R:=.le (.v 13) (.k 8)
private noncomputable def cst72r1037:FQ.R:=.le (.k 23) (.v 9)
private noncomputable def cst72r1038:FQ.R:=.le (.v 9) (.k 7)
private noncomputable def cst72r1039:FQ.R:=.le (.k 9) (.v 11)
private noncomputable def cst72r1040:FQ.R:=.le (.v 7) (.k 26)
private noncomputable def cst72r1041:FQ.R:=.le (.v 13) (.k 9)
private noncomputable def cst72r1042:FQ.R:=.le (.v 10) (.k 7)
private noncomputable def cst72r1043:FQ.R:=.le (.k 27) (.v 9)
private noncomputable def cst72r1044:FQ.R:=.le (.v 15) (.add (.mul (2) (.v 16)) (.k 1))
private noncomputable def cst72r1045:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 9) (.v 1)) (.mul (8) (.v 10))))) (.v 17)
private noncomputable def cst72r1046:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 9))) (.mul (169) (.v 5))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 8))) (.mul (264) (.v 14))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1047:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def cst72r1048:FQ.R:=.eq (.add (.v 8) (.v 1)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 18)) (.mul (2) (.v 11))) (.v 5)) (.v 4)) (.mul (4) (.v 13))) (.v 9)) (.v 12))
private noncomputable def cst72r1049:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 9))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1050:FQ.R:=.eq (.add (.v 9) (.v 1)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 8)) (.mul (2) (.v 12))) (.v 5)) (.v 4)) (.mul (4) (.v 14))) (.v 10)) (.v 13))
private noncomputable def cst72r1051:FQ.R:=.le (.add (.v 9) (.v 1)) (.add (.v 15) (.v 12))
private noncomputable def cst72r1052:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 12))) (.add (.v 5) (.v 4))
private noncomputable def cst72r1053:FQ.R:=.le (.sub (.mul (5) (.v 5)) (.mul (2) (.v 6))) (.v 7)
private noncomputable def cst72r1054:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 8)) (.mul (3) (.v 9))) (.mul (4) (.v 5))) (.mul (2) (.v 6))) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def cst72r1055:FQ.R:=.le (.sub (.sub (.add (.add (.v 10) (.v 10)) (.v 0)) (.mul (8) (.v 11))) (.k 2)) (.v 12)
private noncomputable def cst72r1056:FQ.R:=.eq (.mul (32) (.v 13)) (.sub (.v 14) (.v 1))
private noncomputable def cst72r1057:FQ.R:=.le (.v 9) (.v 10)
private noncomputable def cst72r1058:FQ.R:=.le (.v 14) (.v 3)
private noncomputable def cst72r1059:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 10) (.v 0)) (.mul (8) (.v 11))))) (.v 18)
private noncomputable def cst72r1060:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 10))) (.mul (169) (.v 4))) (.mul (422) (.v 14))) (.mul (1219) (.v 9))) (.mul (1198) (.v 8))) (.mul (322) (.v 12))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 5))) (.neg (.k 1))
private noncomputable def cst72r1061:FQ.R:=.le (.neg (.k 8)) (.v 16)
private noncomputable def cst72r1062:FQ.R:=.eq (.add (.v 15) (.v 14)) (.add (.v 12) (.v 0))
private noncomputable def cst72r1063:FQ.R:=.le (.add (.v 7) (.mul (2) (.v 14))) (.add (.v 4) (.v 3))
private noncomputable def cst72r1064:FQ.R:=.le (.v 11) (.v 6)
private noncomputable def cst72r1065:FQ.R:=.eq (.v 16) (.mul (2) (.v 17))
private noncomputable def cst72r1066:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 13))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1067:FQ.R:=.le (.neg (.k 2)) (.v 18)
private noncomputable def cst72r1068:FQ.R:=.le (.neg (.k 8)) (.v 17)
private noncomputable def cst72r1069:FQ.R:=.le (.add (.v 10) (.mul (2) (.v 15))) (.add (.v 5) (.v 4))
private noncomputable def cst72r1070:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 15))) (.add (.v 5) (.v 4))
private noncomputable def cst72r1071:FQ.R:=.le (.sub (.mul (5) (.v 6)) (.mul (2) (.v 7))) (.v 9)
private noncomputable def cst72r1072:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 18))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1073:FQ.R:=.le (.add (.v 9) (.mul (2) (.v 13))) (.add (.v 5) (.v 4))
private noncomputable def cst72r1074:FQ.R:=.le (.v 10) (.v 12)
private noncomputable def cst72r1075:FQ.R:=.le (.v 9) (.add (.mul (2) (.v 16)) (.k 1))
private noncomputable def cst72r1076:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 6) (.v 7)) (.mul (8) (.v 8))))) (.v 17)
private noncomputable def cst72r1077:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 12))) (.mul (140) (.v 6))) (.mul (169) (.v 4))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 5))) (.mul (264) (.v 15))) (.v 17)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r1078:FQ.R:=.eq (.add (.v 15) (.v 10)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 11) (.v 18)) (.mul (2) (.v 10))) (.v 4)) (.v 12)) (.mul (4) (.v 14))) (.v 6)) (.v 13))
private noncomputable def cst72r1079:FQ.R:=.le (.v 10) (.add (.mul (2) (.v 17)) (.k 1))
private noncomputable def cst72r1080:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 16))) (.mul (140) (.v 7))) (.mul (169) (.v 4))) (.mul (422) (.v 11))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 6))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r1081:FQ.R:=.eq (.add (.v 15) (.v 11)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 12) (.v 5)) (.mul (2) (.v 11))) (.v 4)) (.v 16)) (.mul (4) (.v 14))) (.v 7)) (.v 13))
private noncomputable def cst72r1082:FQ.R:=.le (.add (.mul (2) (.v 11)) (.mul (3) (.v 2))) (.add (.v 16) (.v 0))
private noncomputable def cst72r1083:FQ.R:=.le (.v 11) (.add (.mul (2) (.v 17)) (.k 1))
private noncomputable def cst72r1084:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 8) (.v 9)) (.mul (8) (.v 10))))) (.v 18)
private noncomputable def cst72r1085:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 2))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 7))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r1086:FQ.R:=.eq (.add (.v 16) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 13) (.v 6)) (.mul (2) (.v 12))) (.v 5)) (.v 2)) (.mul (4) (.v 15))) (.v 8)) (.v 14))
private noncomputable def cst72r1087:FQ.R:=.le (.sub (.mul (5) (.v 2)) (.mul (2) (.v 6))) (.v 5)
private noncomputable def cst72r1088:FQ.R:=.le (.add (.sub (.add (.mul (3) (.v 2)) (.v 7)) (.v 2)) (.mul (2) (.v 6))) (.v 8)
private noncomputable def cst72r1089:FQ.R:=.le (.sub (.sub (.add (.add (.v 7) (.v 7)) (.v 10)) (.mul (8) (.v 11))) (.k 2)) (.v 9)
private noncomputable def cst72r1090:FQ.R:=.eq (.mul (32) (.v 12)) (.sub (.v 13) (.v 14))
private noncomputable def cst72r1091:FQ.R:=.le (.v 4) (.add (.v 8) (.v 0))
private noncomputable def cst72r1092:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def cst72r1093:FQ.R:=.le (.sub (.sub (.mul (4458) (.v 17)) (.mul (4458) (.v 12))) (.mul (200) (.sub (.add (.v 7) (.v 10)) (.mul (8) (.v 11))))) (.v 18)
private noncomputable def cst72r1094:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 8))) (.mul (140) (.v 7))) (.mul (169) (.v 4))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 19))) (.v 18)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r1095:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def cst72r1096:FQ.R:=.le (.v 17) (.neg (.k 1))
private noncomputable def cst72r1097:FQ.R:=.eq (.add (.v 19) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 14) (.v 5)) (.mul (2) (.v 13))) (.v 4)) (.v 8)) (.mul (4) (.v 15))) (.v 7)) (.v 16))
private noncomputable def cst72r1098:FQ.R:=.le (.v 17) (.add (.mul (2) (.v 18)) (.k 1))
private noncomputable def cst72r1099:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 13))))) (.v 19)
private noncomputable def cst72r1100:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 9))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 16))) (.v 19)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1101:FQ.R:=.eq (.add (.v 12) (.v 2)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 9))) (.v 6)) (.v 5)) (.mul (4) (.v 14))) (.v 10)) (.v 15))
private noncomputable def cst72r1102:FQ.R:=.le (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 9))) (.v 6)) (.v 5)) (.mul (4) (.v 14))) (.v 10)) (.v 15)) (.add (.v 12) (.v 2))
private noncomputable def cst72r1103:FQ.R:=.le (.mul (2) (.v 16)) (.add (.v 4) (.v 0))
private noncomputable def cst72r1104:FQ.R:=.le (.sub (.neg (.v 16)) (.k 1)) (.v 17)
private noncomputable def cst72r1105:FQ.R:=.le (.v 14) (.add (.mul (2) (.v 18)) (.k 1))
private noncomputable def cst72r1106:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 12))))) (.v 19)
private noncomputable def cst72r1107:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 13))) (.mul (264) (.v 17))) (.v 19)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1108:FQ.R:=.eq (.add (.v 17) (.v 15)) (.add (.v 13) (.v 1))
private noncomputable def cst72r1109:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 10))))) (.v 18)
private noncomputable def cst72r1110:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 19))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1111:FQ.R:=.le (.v 16) (.k 7)
private noncomputable def cst72r1112:FQ.R:=.eq (.add (.v 15) (.v 12)) (.add (.v 19) (.v 1))
private noncomputable def cst72r1113:FQ.R:=.le (.v 13) (.v 8)
private noncomputable def cst72r1114:FQ.R:=.le (.v 15) (.add (.mul (2) (.v 17)) (.k 1))
private noncomputable def cst72r1115:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 9))))) (.v 19)
private noncomputable def cst72r1116:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 13))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 19)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1117:FQ.R:=.eq (.add (.v 16) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 7)) (.mul (2) (.v 12))) (.v 5)) (.v 4)) (.mul (4) (.v 15))) (.v 8)) (.v 14))
private noncomputable def cst72r1118:FQ.R:=.le (.v 17) (.k 9)
private noncomputable def cst72r1119:FQ.R:=.le (.v 5) (.k 128)
private noncomputable def cst72r1120:FQ.R:=.le (.mul (2) (.v 15)) (.v 16)
private noncomputable def cst72r1121:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 9))) (.mul (264) (.v 19))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1122:FQ.R:=.le (.v 11) (.k 16)
private noncomputable def cst72r1123:FQ.R:=.le (.k 10) (.v 15)
private noncomputable def cst72r1124:FQ.R:=.eq (.add (.v 19) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 13))) (.v 6)) (.v 5)) (.mul (4) (.v 16))) (.v 10)) (.v 14))
private noncomputable def cst72r1125:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 12)) (.v 2)) (.v 14))
private noncomputable def cst72r1126:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 14))) (.mul (2) (.v 8))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1127:FQ.R:=.le (.v 11) (.add (.mul (2) (.v 18)) (.k 1))
private noncomputable def cst72r1128:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 8) (.v 9)) (.mul (8) (.v 10))))) (.v 19)
private noncomputable def cst72r1129:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 14))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 3))) (.mul (322) (.v 7))) (.mul (264) (.v 17))) (.v 19)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r1130:FQ.R:=.eq (.add (.v 17) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 13) (.v 2)) (.mul (2) (.v 12))) (.v 6)) (.v 14)) (.mul (4) (.v 16))) (.v 8)) (.v 15))
private noncomputable def cst72r1131:FQ.R:=.le (.k 2) (.v 18)
private noncomputable def cst72r1132:FQ.R:=.le (.add (.sub (.sub (.neg (.v 8)) (.v 8)) (.v 1)) (.mul (8) (.v 10))) (.v 11)
private noncomputable def cst72r1133:FQ.R:=.le (.v 14) (.v 8)
private noncomputable def cst72r1134:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 13)) (.v 7)) (.v 4))
private noncomputable def cst72r1135:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 8))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1136:FQ.R:=.le (.v 12) (.add (.mul (2) (.v 18)) (.k 1))
private noncomputable def cst72r1137:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 10))))) (.v 19)
private noncomputable def cst72r1138:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 14))) (.mul (322) (.v 11))) (.mul (264) (.v 17))) (.v 19)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1139:FQ.R:=.le (.v 9) (.k 36)
private noncomputable def cst72r1140:FQ.R:=.eq (.add (.v 17) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 7)) (.mul (2) (.v 13))) (.v 5)) (.v 4)) (.mul (4) (.v 16))) (.v 8)) (.v 15))
private noncomputable def cst72r1141:FQ.R:=.le (.v 18) (.k 1)
private noncomputable def cst72r1142:FQ.R:=.le (.k 17) (.v 10)
private noncomputable def cst72r1143:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 10))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 9))) (.mul (264) (.v 19))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1144:FQ.R:=.eq (.add (.v 19) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 8)) (.mul (2) (.v 13))) (.v 5)) (.v 4)) (.mul (4) (.v 16))) (.v 10)) (.v 14))
private noncomputable def cst72r1145:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def cst72r1146:FQ.R:=.le (.k 17) (.v 11)
private noncomputable def cst72r1147:FQ.R:=.le (.v 13) (.add (.mul (2) (.v 18)) (.k 1))
private noncomputable def cst72r1148:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 11))) (.mul (264) (.v 16))) (.v 19)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1149:FQ.R:=.le (.k 37) (.v 7)
private noncomputable def cst72r1150:FQ.R:=.le (.v 9) (.k 4)
private noncomputable def cst72r1151:FQ.R:=.le (.k 17) (.v 12)
private noncomputable def cst72r1152:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 10) (.v 2)) (.mul (8) (.v 11))))) (.v 19)
private noncomputable def cst72r1153:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 16))) (.v 19)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1154:FQ.R:=.le (.v 11) (.k 17)
private noncomputable def cst72r1155:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def cst72r1156:FQ.R:=.le (.k 5) (.v 7)
private noncomputable def cst72r1157:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 19)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1158:FQ.R:=.eq (.add (.v 17) (.v 14)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 14))) (.v 6)) (.v 5)) (.mul (4) (.v 16))) (.v 10)) (.v 15))
private noncomputable def cst72r1159:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 13) (.v 1)) (.mul (8) (.v 18))))) (.v 19)
private noncomputable def cst72r1160:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 13))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 19)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1161:FQ.R:=.le (.k 18) (.v 18)
private noncomputable def cst72r1162:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def cst72r1163:FQ.R:=.eq (.add (.v 16) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 9)) (.mul (2) (.v 12))) (.v 5)) (.v 4)) (.mul (4) (.v 15))) (.v 13)) (.v 14))
private noncomputable def cst72r1164:FQ.R:=.le (.v 11) (.k 18)
private noncomputable def cst72r1165:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 19))) (.mul (322) (.v 11))) (.mul (264) (.v 16))) (.v 18)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1166:FQ.R:=.le (.k 19) (.v 10)
private noncomputable def cst72r1167:FQ.R:=.eq (.v 19) (.k 0)
private noncomputable def cst72r1168:FQ.R:=.le (.v 9) (.k 44)
private noncomputable def cst72r1169:FQ.R:=.eq (.add (.v 16) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 7)) (.mul (2) (.v 13))) (.v 5)) (.v 4)) (.mul (4) (.v 15))) (.v 8)) (.v 14))
private noncomputable def cst72r1170:FQ.R:=.le (.v 11) (.k 19)
private noncomputable def cst72r1171:FQ.R:=.le (.k 7) (.v 9)
private noncomputable def cst72r1172:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 11) (.v 1)) (.mul (8) (.v 12))))) (.v 19)
private noncomputable def cst72r1173:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 11))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 9))) (.mul (322) (.v 10))) (.mul (264) (.v 17))) (.v 19)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1174:FQ.R:=.le (.k 20) (.v 12)
private noncomputable def cst72r1175:FQ.R:=.le (.v 7) (.k 7)
private noncomputable def cst72r1176:FQ.R:=.eq (.add (.v 17) (.v 14)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 8)) (.mul (2) (.v 14))) (.v 5)) (.v 4)) (.mul (4) (.v 16))) (.v 11)) (.v 15))
private noncomputable def cst72r1177:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.mul (4) (.v 7))) (.mul (2) (.v 8))) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def cst72r1178:FQ.R:=.eq (.mul (32) (.v 11)) (.sub (.v 12) (.v 1))
private noncomputable def cst72r1179:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 12)) (.v 9)) (.v 3))
private noncomputable def cst72r1180:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 3))) (.mul (2) (.v 13))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def cst72r1181:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 13) (.v 0)) (.mul (8) (.v 18))))) (.v 19)
private noncomputable def cst72r1182:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 13))) (.mul (169) (.v 4))) (.mul (422) (.v 12))) (.mul (1219) (.v 6))) (.mul (1198) (.v 5))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 19)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1183:FQ.R:=.le (.v 8) (.k 8)
private noncomputable def cst72r1184:FQ.R:=.le (.k 20) (.v 18)
private noncomputable def cst72r1185:FQ.R:=.eq (.add (.v 16) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 1) (.v 9)) (.mul (2) (.v 12))) (.v 4)) (.v 3)) (.mul (4) (.v 15))) (.v 13)) (.v 14))
private noncomputable def cst72r1186:FQ.R:=.le (.k 9) (.v 9)
private noncomputable def cst72r1187:FQ.R:=.le (.v 11) (.k 20)
private noncomputable def cst72r1188:FQ.R:=.le (.mul (2) (.v 6)) (.v 2)
private noncomputable def cst72r1189:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 12)) (.v 5)) (.v 14))
private noncomputable def cst72r1190:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 14))) (.mul (2) (.v 8))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1191:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 14))) (.mul (140) (.v 8))) (.mul (169) (.v 4))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 7))) (.mul (264) (.v 17))) (.v 19)) (.mul (1946) (.v 2))) (.neg (.k 1))
private noncomputable def cst72r1192:FQ.R:=.eq (.add (.v 17) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 13) (.v 5)) (.mul (2) (.v 12))) (.v 4)) (.v 14)) (.mul (4) (.v 16))) (.v 8)) (.v 15))
private noncomputable def cst72r1193:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 11))))) (.v 18)
private noncomputable def cst72r1194:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 19))) (.mul (264) (.v 15))) (.v 18)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1195:FQ.R:=.eq (.add (.v 15) (.v 13)) (.add (.v 19) (.v 1))
private noncomputable def cst72r1196:FQ.R:=.le (.add (.v 5) (.v 0)) (.add (.mul (8) (.v 11)) (.k 1))
private noncomputable def cst72r1197:FQ.R:=.le (.sub (.mul (4458) (.v 16)) (.mul (200) (.sub (.add (.v 5) (.v 0)) (.mul (8) (.v 11))))) (.v 17)
private noncomputable def cst72r1198:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 5))) (.mul (169) (.v 4))) (.mul (422) (.v 13))) (.mul (1219) (.v 7))) (.mul (1198) (.v 8))) (.mul (322) (.v 18))) (.mul (264) (.v 14))) (.v 17)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1199:FQ.R:=.le (.neg (.k 7)) (.v 15)
private noncomputable def cst72r1200:FQ.R:=.eq (.add (.v 14) (.v 13)) (.add (.v 18) (.v 0))
private noncomputable def cst72r1201:FQ.R:=.le (.add (.v 19) (.mul (2) (.v 13))) (.add (.v 4) (.v 3))
private noncomputable def cst72r1202:FQ.R:=.le (.mul (2) (.v 15)) (.add (.v 3) (.v 7))
private noncomputable def cst72r1203:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 5) (.v 0)) (.mul (8) (.v 11))))) (.v 19)
private noncomputable def cst72r1204:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 2)) (.mul (463) (.v 3))) (.mul (140) (.v 5))) (.mul (169) (.v 4))) (.mul (422) (.v 14))) (.mul (1219) (.v 7))) (.mul (1198) (.v 8))) (.mul (322) (.v 12))) (.mul (264) (.v 16))) (.v 19)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1205:FQ.R:=.le (.v 17) (.neg (.k 9))
private noncomputable def cst72r1206:FQ.R:=.eq (.add (.v 16) (.v 14)) (.add (.v 12) (.v 0))
private noncomputable def cst72r1207:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 18))))) (.v 19)
private noncomputable def cst72r1208:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 11))) (.mul (264) (.v 15))) (.v 19)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1209:FQ.R:=.le (.v 16) (.k 8)
private noncomputable def cst72r1210:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 0))) (.mul (4) (.v 7))) (.mul (2) (.v 8))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r1211:FQ.R:=.le (.mul (2) (.v 15)) (.add (.v 4) (.v 0))
private noncomputable def cst72r1212:FQ.R:=.le (.mul (2) (.v 16)) (.v 15)
private noncomputable def cst72r1213:FQ.R:=.le (.sub (.mul (4458) (.v 17)) (.mul (200) (.sub (.add (.v 11) (.v 1)) (.mul (8) (.v 12))))) (.v 18)
private noncomputable def cst72r1214:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 11))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 19))) (.v 18)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1215:FQ.R:=.le (.k 9) (.v 16)
private noncomputable def cst72r1216:FQ.R:=.eq (.add (.v 19) (.v 14)) (.add (.v 10) (.v 1))
private noncomputable def cst72r1217:FQ.R:=.le (.add (.v 9) (.mul (2) (.v 14))) (.add (.v 5) (.v 4))
private noncomputable def cst72r1218:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 13))))) (.v 19)
private noncomputable def cst72r1219:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 19)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1220:FQ.R:=.eq (.add (.v 17) (.v 15)) (.add (.v 12) (.v 1))
private noncomputable def cst72r1221:FQ.R:=.le (.add (.v 11) (.v 12)) (.add (.mul (8) (.v 13)) (.k 1))
private noncomputable def cst72r1222:FQ.R:=.le (.sub (.add (.mul (2229) (.add (.mul (2) (.v 16)) (.mul (2) (.add (.neg (.v 9)) (.v 9))))) (.mul (1600) (.v 15))) (.mul (200) (.v 12))) (.v 17)
private noncomputable def cst72r1223:FQ.R:=.le (.v 19) (.k 1)
private noncomputable def cst72r1224:FQ.R:=.le (.sub (.neg (.v 18)) (.k 1)) (.v 20)
private noncomputable def cst72r1225:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 12))) (.mul (169) (.v 6))) (.mul (422) (.v 10))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 14))) (.mul (264) (.v 20))) (.v 17)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1226:FQ.R:=.le (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 10))) (.v 6)) (.v 5)) (.mul (4) (.v 18))) (.v 12)) (.v 19)) (.add (.v 14) (.v 2))
private noncomputable def cst72r1227:FQ.R:=.le (.add (.v 3) (.v 4)) (.k 1)
private noncomputable def cst72r1228:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 3))) (.mul (4) (.v 5))) (.mul (2) (.v 6))) (.sub (.mul (2) (.v 8)) (.v 9))
private noncomputable def cst72r1229:FQ.R:=.le (.sub (.sub (.add (.add (.v 1) (.v 1)) (.v 11)) (.mul (8) (.v 12))) (.k 2)) (.v 10)
private noncomputable def cst72r1230:FQ.R:=.le (.v 3) (.v 1)
private noncomputable def cst72r1231:FQ.R:=.eq (.v 9) (.sub (.add (.mul (2) (.v 14)) (.v 7)) (.v 0))
private noncomputable def cst72r1232:FQ.R:=.le (.mul (5) (.v 9)) (.add (.add (.sub (.add (.mul (4) (.v 14)) (.mul (4) (.v 0))) (.mul (2) (.v 1))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def cst72r1233:FQ.R:=.le (.v 16) (.add (.mul (2) (.v 18)) (.k 1))
private noncomputable def cst72r1234:FQ.R:=.le (.sub (.mul (4458) (.v 19)) (.mul (200) (.sub (.add (.v 1) (.v 11)) (.mul (8) (.v 12))))) (.v 20)
private noncomputable def cst72r1235:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 8)) (.mul (463) (.v 0))) (.mul (140) (.v 1))) (.mul (169) (.v 9))) (.mul (422) (.v 14))) (.mul (1219) (.v 3))) (.mul (1198) (.v 4))) (.mul (322) (.v 10))) (.mul (264) (.v 17))) (.v 20)) (.mul (1946) (.v 5))) (.neg (.k 1))
private noncomputable def cst72r1236:FQ.R:=.eq (.add (.v 17) (.v 14)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 13) (.v 7)) (.mul (2) (.v 14))) (.v 9)) (.v 0)) (.mul (4) (.v 16))) (.v 1)) (.v 15))
private noncomputable def cst72r1237:FQ.R:=.le (.k 1) (.v 19)
private noncomputable def cst72r1238:FQ.R:=.le (.v 2) (.k 32)
private noncomputable def cst72r1239:FQ.R:=.le (.v 18) (.k 9)
private noncomputable def cst72r1240:FQ.R:=.le (.k 129) (.v 9)
private noncomputable def cst72r1241:FQ.R:=.le (.sub (.mul (5) (.v 1)) (.mul (2) (.v 2))) (.v 3)
private noncomputable def cst72r1242:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 1))) (.mul (2) (.v 2))) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def cst72r1243:FQ.R:=.le (.v 4) (.v 8)
private noncomputable def cst72r1244:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 12)) (.v 3)) (.v 14))
private noncomputable def cst72r1245:FQ.R:=.le (.mul (2) (.v 16)) (.v 17)
private noncomputable def cst72r1246:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 5)) (.mul (463) (.v 14))) (.mul (140) (.v 8))) (.mul (169) (.v 6))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 4))) (.mul (322) (.v 7))) (.mul (264) (.v 20))) (.v 19)) (.mul (1946) (.v 1))) (.neg (.k 1))
private noncomputable def cst72r1247:FQ.R:=.eq (.add (.v 20) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 13) (.v 3)) (.mul (2) (.v 12))) (.v 6)) (.v 14)) (.mul (4) (.v 17))) (.v 8)) (.v 15))
private noncomputable def cst72r1248:FQ.R:=.le (.k 10) (.v 16)
private noncomputable def cst72r1249:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 14)) (.mul (4) (.v 5))) (.mul (2) (.v 10))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1250:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 10))) (.mul (169) (.v 6))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 12))) (.mul (264) (.v 20))) (.v 19)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1251:FQ.R:=.eq (.add (.v 20) (.v 14)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 9)) (.mul (2) (.v 14))) (.v 6)) (.v 5)) (.mul (4) (.v 17))) (.v 10)) (.v 15))
private noncomputable def cst72r1252:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 13))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 20))) (.v 19)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1253:FQ.R:=.le (.k 17) (.v 18)
private noncomputable def cst72r1254:FQ.R:=.eq (.add (.v 20) (.v 12)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 9)) (.mul (2) (.v 12))) (.v 5)) (.v 4)) (.mul (4) (.v 16))) (.v 13)) (.v 14))
private noncomputable def cst72r1255:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 13)) (.v 11)) (.v 4))
private noncomputable def cst72r1256:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1257:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 13))) (.mul (1219) (.v 0))) (.mul (1198) (.v 8))) (.mul (322) (.v 12))) (.mul (264) (.v 20))) (.v 19)) (.mul (1946) (.v 9))) (.neg (.k 1))
private noncomputable def cst72r1258:FQ.R:=.eq (.add (.v 20) (.v 13)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 11)) (.mul (2) (.v 13))) (.v 5)) (.v 4)) (.mul (4) (.v 16))) (.v 6)) (.v 14))
private noncomputable def cst72r1259:FQ.R:=.le (.k 16) (.v 18)
private noncomputable def cst72r1260:FQ.R:=.le (.v 7) (.k 32)
private noncomputable def cst72r1261:FQ.R:=.le (.v 14) (.add (.mul (2) (.v 19)) (.k 1))
private noncomputable def cst72r1262:FQ.R:=.le (.sub (.mul (4458) (.v 19)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 13))))) (.v 20)
private noncomputable def cst72r1263:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 20)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1264:FQ.R:=.le (.v 13) (.k 16)
private noncomputable def cst72r1265:FQ.R:=.le (.k 33) (.v 7)
private noncomputable def cst72r1266:FQ.R:=.le (.v 10) (.v 6)
private noncomputable def cst72r1267:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 14)) (.v 15)) (.v 4))
private noncomputable def cst72r1268:FQ.R:=.le (.v 13) (.add (.mul (2) (.v 19)) (.k 1))
private noncomputable def cst72r1269:FQ.R:=.le (.sub (.mul (4458) (.v 19)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 12))))) (.v 20)
private noncomputable def cst72r1270:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 10))) (.mul (322) (.v 11))) (.mul (264) (.v 18))) (.v 20)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1271:FQ.R:=.eq (.add (.v 18) (.v 14)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 15)) (.mul (2) (.v 14))) (.v 5)) (.v 4)) (.mul (4) (.v 17))) (.v 6)) (.v 16))
private noncomputable def cst72r1272:FQ.R:=.le (.v 4) (.add (.mul (2) (.v 5)) (.k 1))
private noncomputable def cst72r1273:FQ.R:=.le (.sub (.mul (5) (.v 4)) (.mul (2) (.v 5))) (.v 6)
private noncomputable def cst72r1274:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.sub (.mul (2) (.v 8)) (.v 9))
private noncomputable def cst72r1275:FQ.R:=.le (.sub (.sub (.add (.add (.v 2) (.v 2)) (.v 11)) (.mul (8) (.v 12))) (.k 2)) (.v 10)
private noncomputable def cst72r1276:FQ.R:=.eq (.mul (32) (.v 13)) (.sub (.v 14) (.v 15))
private noncomputable def cst72r1277:FQ.R:=.eq (.v 9) (.sub (.add (.mul (2) (.v 14)) (.v 6)) (.v 1))
private noncomputable def cst72r1278:FQ.R:=.le (.sub (.mul (4458) (.v 19)) (.mul (200) (.sub (.add (.v 2) (.v 11)) (.mul (8) (.v 12))))) (.v 20)
private noncomputable def cst72r1279:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 8)) (.mul (463) (.v 1))) (.mul (140) (.v 2))) (.mul (169) (.v 9))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 7))) (.mul (322) (.v 10))) (.mul (264) (.v 18))) (.v 20)) (.mul (1946) (.v 4))) (.neg (.k 1))
private noncomputable def cst72r1280:FQ.R:=.eq (.add (.v 18) (.v 14)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 15) (.v 6)) (.mul (2) (.v 14))) (.v 9)) (.v 1)) (.mul (4) (.v 17))) (.v 2)) (.v 16))
private noncomputable def cst72r1281:FQ.R:=.le (.k 33) (.v 3)
private noncomputable def cst72r1282:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def cst72r1283:FQ.R:=.le (.sub (.sub (.add (.add (.v 9) (.v 9)) (.v 2)) (.mul (8) (.v 12))) (.k 2)) (.v 13)
private noncomputable def cst72r1284:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 15)) (.v 8)) (.v 5))
private noncomputable def cst72r1285:FQ.R:=.le (.sub (.mul (4458) (.v 19)) (.mul (200) (.sub (.add (.v 9) (.v 2)) (.mul (8) (.v 12))))) (.v 20)
private noncomputable def cst72r1286:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 13))) (.mul (264) (.v 18))) (.v 20)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1287:FQ.R:=.eq (.add (.v 18) (.v 15)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 15))) (.v 6)) (.v 5)) (.mul (4) (.v 17))) (.v 9)) (.v 16))
private noncomputable def cst72r1288:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def cst72r1289:FQ.R:=.le (.k 35) (.v 10)
private noncomputable def cst72r1290:FQ.R:=.le (.v 15) (.v 6)
private noncomputable def cst72r1291:FQ.R:=.le (.sub (.mul (4458) (.v 19)) (.mul (200) (.sub (.add (.v 6) (.v 1)) (.mul (8) (.v 11))))) (.v 20)
private noncomputable def cst72r1292:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 14))) (.mul (1219) (.v 0))) (.mul (1198) (.v 15))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 20)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1293:FQ.R:=.le (.k 18) (.v 11)
private noncomputable def cst72r1294:FQ.R:=.le (.v 7) (.k 41)
private noncomputable def cst72r1295:FQ.R:=.le (.sub (.add (.sub (.mul (4) (.v 10)) (.mul (3) (.v 0))) (.mul (4) (.v 6))) (.mul (2) (.v 11))) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def cst72r1296:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 15)) (.v 7)) (.v 4))
private noncomputable def cst72r1297:FQ.R:=.le (.sub (.mul (4458) (.v 19)) (.mul (200) (.sub (.add (.v 8) (.v 1)) (.mul (8) (.v 13))))) (.v 20)
private noncomputable def cst72r1298:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 10))) (.mul (322) (.v 12))) (.mul (264) (.v 17))) (.v 20)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1299:FQ.R:=.le (.v 13) (.k 18)
private noncomputable def cst72r1300:FQ.R:=.le (.v 11) (.k 4)
private noncomputable def cst72r1301:FQ.R:=.le (.k 42) (.v 9)
private noncomputable def cst72r1302:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 10))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 20)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1303:FQ.R:=.le (.k 41) (.v 9)
private noncomputable def cst72r1304:FQ.R:=.eq (.add (.v 18) (.v 15)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 7)) (.mul (2) (.v 15))) (.v 5)) (.v 4)) (.mul (4) (.v 17))) (.v 8)) (.v 16))
private noncomputable def cst72r1305:FQ.R:=.le (.sub (.mul (4458) (.v 18)) (.mul (200) (.sub (.add (.v 13) (.v 1)) (.mul (8) (.v 19))))) (.v 20)
private noncomputable def cst72r1306:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 13))) (.mul (169) (.v 5))) (.mul (422) (.v 12))) (.mul (1219) (.v 0))) (.mul (1198) (.v 6))) (.mul (322) (.v 10))) (.mul (264) (.v 16))) (.v 20)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1307:FQ.R:=.le (.v 8) (.k 6)
private noncomputable def cst72r1308:FQ.R:=.le (.k 19) (.v 19)
private noncomputable def cst72r1309:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 15)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def cst72r1310:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 12))) (.mul (264) (.v 18))) (.v 20)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1311:FQ.R:=.le (.v 9) (.k 8)
private noncomputable def cst72r1312:FQ.R:=.le (.k 20) (.v 13)
private noncomputable def cst72r1313:FQ.R:=.le (.k 50) (.v 7)
private noncomputable def cst72r1314:FQ.R:=.eq (.add (.v 18) (.v 15)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 10)) (.mul (2) (.v 15))) (.v 5)) (.v 4)) (.mul (4) (.v 17))) (.v 6)) (.v 16))
private noncomputable def cst72r1315:FQ.R:=.le (.mul (2) (.v 17)) (.v 18)
private noncomputable def cst72r1316:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 4)) (.mul (463) (.v 5))) (.mul (140) (.v 9))) (.mul (169) (.v 6))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 1))) (.mul (322) (.v 13))) (.mul (264) (.v 21))) (.v 20)) (.mul (1946) (.v 7))) (.neg (.k 1))
private noncomputable def cst72r1317:FQ.R:=.le (.v 12) (.k 17)
private noncomputable def cst72r1318:FQ.R:=.le (.k 37) (.v 10)
private noncomputable def cst72r1319:FQ.R:=.le (.k 10) (.v 17)
private noncomputable def cst72r1320:FQ.R:=.eq (.add (.v 21) (.v 15)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 15))) (.v 6)) (.v 5)) (.mul (4) (.v 18))) (.v 9)) (.v 16))
private noncomputable def cst72r1321:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 8))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 10))) (.mul (322) (.v 12))) (.mul (264) (.v 21))) (.v 20)) (.mul (1946) (.v 6))) (.neg (.k 1))
private noncomputable def cst72r1322:FQ.R:=.eq (.add (.v 21) (.v 15)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 7)) (.mul (2) (.v 15))) (.v 5)) (.v 4)) (.mul (4) (.v 18))) (.v 8)) (.v 16))
private noncomputable def cst72r1323:FQ.R:=.le (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (522) (.v 3)) (.mul (463) (.v 4))) (.mul (140) (.v 6))) (.mul (169) (.v 5))) (.mul (422) (.v 15))) (.mul (1219) (.v 0))) (.mul (1198) (.v 11))) (.mul (322) (.v 12))) (.mul (264) (.v 21))) (.v 20)) (.mul (1946) (.v 8))) (.neg (.k 1))
private noncomputable def cst72r1324:FQ.R:=.le (.v 13) (.k 19)
private noncomputable def cst72r1325:FQ.R:=.le (.v 9) (.k 6)
private noncomputable def cst72r1326:FQ.R:=.le (.k 45) (.v 7)
private noncomputable def cst72r1327:FQ.R:=.eq (.add (.v 21) (.v 15)) (.sub (.sub (.add (.sub (.sub (.add (.add (.v 2) (.v 10)) (.mul (2) (.v 15))) (.v 5)) (.v 4)) (.mul (4) (.v 18))) (.v 6)) (.v 16))
@[reducible] private noncomputable def cst72c0:List FQ.C:=[⟨[cst72r0,cst72r1],[1,1]⟩]
private theorem cst72k0:FQ.allOk 1 cst72c0=true:=by decide +kernel
@[reducible] private noncomputable def cst72c1:List FQ.C:=[⟨[cst72r2,cst72r3,cst72r0],[1,1,2]⟩,⟨[cst72r2,cst72r4,cst72r5],[1,2,1]⟩,⟨[cst72r2,cst72r6,cst72r3],[1,2,1]⟩]
private theorem cst72k1:FQ.allOk 2 cst72c1=true:=by decide +kernel
@[reducible] private noncomputable def cst72c2:List FQ.C:=[⟨[cst72r7,cst72r8,cst72r6,cst72r9],[1,1,1,2]⟩]
private theorem cst72k2:FQ.allOk 3 cst72c2=true:=by decide +kernel
@[reducible] private noncomputable def cst72c3:List FQ.C:=[⟨[cst72r7,cst72r8,cst72r10,cst72r11,cst72r9],[1,1,1,1,2]⟩,⟨[cst72r12,cst72r13,cst72r14,cst72r15,cst72r16],[1,1,1,2,2]⟩,⟨[cst72r12,cst72r17,cst72r18,cst72r19,cst72r20],[-1,1,2,1,2]⟩,⟨[cst72r21,cst72r22],[-1,1]⟩,⟨[cst72r21,cst72r23],[1,1]⟩,⟨[cst72r24,cst72r25,cst72r26,cst72r27,cst72r11],[-1,1,32,1,64]⟩,⟨[cst72r22,cst72r28],[1,1]⟩]
private theorem cst72k3:FQ.allOk 4 cst72c3=true:=by decide +kernel
@[reducible] private noncomputable def cst72c4:List FQ.C:=[⟨[cst72r7,cst72r29,cst72r30,cst72r8,cst72r31,cst72r32,cst72r33],[1,1,1,1,32,1,2]⟩,⟨[cst72r7,cst72r8,cst72r34,cst72r35,cst72r36,cst72r37,cst72r38],[1,1,1,2,2,1,4]⟩]
private theorem cst72k4:FQ.allOk 6 cst72c4=true:=by decide +kernel
@[reducible] private noncomputable def cst72c5:List FQ.C:=[⟨[cst72r7,cst72r34,cst72r8,cst72r39,cst72r40,cst72r37,cst72r36,cst72r41],[1,1,1,2,2,1,2,4]⟩,⟨[cst72r42,cst72r43,cst72r44,cst72r45,cst72r46,cst72r47,cst72r48,cst72r49],[1,1,1,2,1,3,2,1]⟩,⟨[cst72r7,cst72r8,cst72r34,cst72r39,cst72r40,cst72r36,cst72r37,cst72r41],[1,1,1,2,2,2,1,4]⟩,⟨[cst72r7,cst72r29,cst72r30,cst72r8,cst72r50,cst72r32,cst72r51,cst72r52],[1,1,1,1,32,1,2,64]⟩]
private theorem cst72k5:FQ.allOk 7 cst72c5=true:=by decide +kernel
@[reducible] private noncomputable def cst72c6:List FQ.C:=[⟨[cst72r7,cst72r29,cst72r53,cst72r8,cst72r31,cst72r32,cst72r54,cst72r55,cst72r51],[1,2,1,1,64,2,1,2,2]⟩,⟨[cst72r7,cst72r29,cst72r8,cst72r53,cst72r31,cst72r32,cst72r36,cst72r54,cst72r55],[1,2,1,1,64,2,2,1,2]⟩]
private theorem cst72k6:FQ.allOk 8 cst72c6=true:=by decide +kernel
@[reducible] private noncomputable def cst72c7:List FQ.C:=[⟨[cst72r7,cst72r29,cst72r56,cst72r57,cst72r8,cst72r58,cst72r54,cst72r59,cst72r60,cst72r61],[4,-4,4,1,2,128,5,5,8,256]⟩]
private theorem cst72k7:FQ.allOk 9 cst72c7=true:=by decide +kernel
@[reducible] private noncomputable def cst72c8:List FQ.C:=[⟨[cst72r42,cst72r62,cst72r63,cst72r64,cst72r65,cst72r3,cst72r66,cst72r67,cst72r68,cst72r69,cst72r70],[7,-2,1,2,3,2,2,2,3,4,3]⟩,⟨[cst72r42,cst72r43,cst72r71,cst72r65,cst72r72,cst72r46,cst72r73,cst72r74,cst72r48,cst72r75,cst72r76],[1,1,3,1,2,1,64,2,2,6,1]⟩]
private theorem cst72k8:FQ.allOk 10 cst72c8=true:=by decide +kernel
@[reducible] private noncomputable def cst72c9:List FQ.C:=[⟨[cst72r42,cst72r62,cst72r63,cst72r64,cst72r77,cst72r78,cst72r67,cst72r68,cst72r61,cst72r79,cst72r80,cst72r81],[4,-2,1,2,2,3,2,3,3,3,4,16]⟩,⟨[cst72r82,cst72r83,cst72r84,cst72r85,cst72r86,cst72r87,cst72r68,cst72r88,cst72r80,cst72r89,cst72r81],[-2,1,2,3,2,2,3,7,4,3,16]⟩,⟨[cst72r24,cst72r90,cst72r47,cst72r91,cst72r92,cst72r93,cst72r94,cst72r95,cst72r96],[1,-1,1,1,5,1,10,1,32]⟩,⟨[cst72r97,cst72r98,cst72r99,cst72r100,cst72r101,cst72r102,cst72r103,cst72r104,cst72r105,cst72r106,cst72r69],[100,-100,100,100,3200,1,1,200,-100,800,1942]⟩]
private theorem cst72k9:FQ.allOk 11 cst72c9=true:=by decide +kernel
@[reducible] private noncomputable def cst72c10:List FQ.C:=[⟨[cst72r42,cst72r107,cst72r108,cst72r109,cst72r110,cst72r111,cst72r112,cst72r113,cst72r114,cst72r115,cst72r37,cst72r116,cst72r54],[528,30,100,364,422,391,1,798,264,1,928,322,504]⟩,⟨[cst72r42,cst72r117,cst72r118,cst72r119,cst72r120,cst72r99,cst72r121,cst72r122,cst72r110,cst72r114,cst72r115,cst72r11,cst72r123],[375,409,282,141,1,422,153,1,1198,264,1,282,322]⟩,⟨[cst72r42,cst72r124,cst72r125,cst72r126,cst72r127,cst72r128,cst72r47,cst72r129,cst72r130,cst72r3,cst72r114,cst72r115,cst72r88],[528,169,39,145,463,322,323,422,1,522,264,1,636]⟩,⟨[cst72r42,cst72r131,cst72r132,cst72r133,cst72r134,cst72r135,cst72r136,cst72r137,cst72r138,cst72r114,cst72r139,cst72r140,cst72r141],[5,5,9,20,5,6,-5,1,7,6,18,40,192]⟩,⟨[cst72r42,cst72r131,cst72r132,cst72r133,cst72r134,cst72r135,cst72r136,cst72r137,cst72r138,cst72r142,cst72r114,cst72r143,cst72r52],[5,5,9,20,5,6,-5,1,7,192,6,18,40]⟩,⟨[cst72r42,cst72r131,cst72r132,cst72r133,cst72r134,cst72r135,cst72r136,cst72r137,cst72r138,cst72r142,cst72r114,cst72r144,cst72r145],[5,5,9,20,5,6,-5,1,7,192,6,40,18]⟩]
private theorem cst72k10:FQ.allOk 12 cst72c10=true:=by decide +kernel
@[reducible] private noncomputable def cst72c11:List FQ.C:=[⟨[cst72r42,cst72r62,cst72r63,cst72r64,cst72r65,cst72r77,cst72r146,cst72r147,cst72r66,cst72r148,cst72r67,cst72r68,cst72r81,cst72r149],[7,-2,1,5,3,2,6,-3,3,3,2,3,16,10]⟩]
private theorem cst72k11:FQ.allOk 13 cst72c11=true:=by decide +kernel
@[reducible] private noncomputable def cst72c12:List FQ.C:=[⟨[cst72r42,cst72r107,cst72r150,cst72r151,cst72r133,cst72r152,cst72r153,cst72r154,cst72r155,cst72r156,cst72r157,cst72r113,cst72r158,cst72r52],[528,463,169,184,318,122,200,60,422,1,1,522,264,636]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r161,cst72r128,cst72r129,cst72r162,cst72r67,cst72r163,cst72r164,cst72r120,cst72r165,cst72r166,cst72r167],[528,293,-64,105,376,586,686,340,106,1,1,64,778,264,1600]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r64,cst72r65,cst72r77,cst72r168,cst72r169,cst72r66,cst72r170,cst72r158,cst72r67,cst72r68,cst72r171,cst72r172],[7,-2,1,5,3,2,6,-3,3,192,3,8,3,16,10]⟩,⟨[cst72r82,cst72r83,cst72r173,cst72r174,cst72r85,cst72r175,cst72r176,cst72r177,cst72r178,cst72r167,cst72r87,cst72r68,cst72r179,cst72r180,cst72r88],[-2,1,3,5,3,2,6,-3,3,192,8,15,10,16,7]⟩]
private theorem cst72k12:FQ.allOk 14 cst72c12=true:=by decide +kernel
@[reducible] private noncomputable def cst72c13:List FQ.C:=[⟨[cst72r42,cst72r62,cst72r181,cst72r182,cst72r183,cst72r154,cst72r184,cst72r185,cst72r186,cst72r120,cst72r187,cst72r188,cst72r67,cst72r189,cst72r190,cst72r99],[1433,-169,691,1198,691,351,100,293,586,1,1,1,169,3928,322,564]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r161,cst72r152,cst72r191,cst72r184,cst72r192,cst72r66,cst72r186,cst72r193,cst72r194,cst72r120,cst72r189,cst72r195,cst72r196],[422,188,-169,691,374,317,474,106,23,212,1,1,169,936,-52,1198]⟩,⟨[cst72r42,cst72r107,cst72r150,cst72r151,cst72r197,cst72r198,cst72r68,cst72r184,cst72r199,cst72r200,cst72r201,cst72r202,cst72r113,cst72r203,cst72r204],[528,463,169,25,122,200,60,422,4458,1,1,159,522,264,4458]⟩,⟨[cst72r42,cst72r62,cst72r205,cst72r206,cst72r207,cst72r208,cst72r209,cst72r210,cst72r211,cst72r212,cst72r67,cst72r129,cst72r158,cst72r203,cst72r52,cst72r213],[1584,-4,318,564,503,1067,962,4,1266,3,4,1582,792,3,973,32]⟩,⟨[cst72r42,cst72r62,cst72r214,cst72r215,cst72r216,cst72r209,cst72r217,cst72r211,cst72r218,cst72r219,cst72r67,cst72r110,cst72r220,cst72r203,cst72r213,cst72r54],[3059,-478,3826,1719,1736,1108,3078,5486,13,13,478,8698,3805,3432,3824,14562]⟩,⟨[cst72r42,cst72r62,cst72r214,cst72r215,cst72r216,cst72r209,cst72r217,cst72r211,cst72r218,cst72r219,cst72r67,cst72r110,cst72r220,cst72r213,cst72r203,cst72r54],[3059,-478,3826,1719,1736,1108,3078,5486,13,13,478,8698,3805,3824,3432,14562]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r65,cst72r223,cst72r224,cst72r225,cst72r178,cst72r226,cst72r67,cst72r227,cst72r228,cst72r170],[7,-2,1,3,5,15,3,2,6,-3,3,192,8,16,10,30]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r65,cst72r223,cst72r224,cst72r225,cst72r178,cst72r67,cst72r229,cst72r170,cst72r230,cst72r231],[7,-2,1,3,5,15,3,2,6,-3,3,8,192,30,16,10]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r223,cst72r224,cst72r225,cst72r178,cst72r67,cst72r232,cst72r233,cst72r234,cst72r229,cst72r235],[4,-2,1,3,5,15,2,6,-3,3,8,30,3,10,192,16]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r223,cst72r224,cst72r225,cst72r178,cst72r226,cst72r67,cst72r236,cst72r237,cst72r238,cst72r233],[4,-2,1,3,5,15,2,6,-3,3,192,8,16,10,30,3]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r65,cst72r223,cst72r224,cst72r225,cst72r178,cst72r226,cst72r67,cst72r239,cst72r240,cst72r241],[7,-2,1,3,5,15,3,2,6,-3,3,192,8,16,10,30]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r244,cst72r245,cst72r224,cst72r246,cst72r226,cst72r67,cst72r247,cst72r213,cst72r142,cst72r227,cst72r69,cst72r248],[4,-2,5,3,1,2,6,3,192,8,10,3,19,16,8,3]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r249,cst72r250,cst72r251,cst72r246,cst72r167,cst72r203,cst72r67,cst72r74,cst72r61,cst72r252,cst72r253,cst72r254,cst72r255],[4,-2,5,1,2,6,3,192,3,8,4,3,10,16,2,3]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r223,cst72r224,cst72r178,cst72r226,cst72r67,cst72r256,cst72r233,cst72r238,cst72r257,cst72r258],[4,-2,1,3,5,15,2,6,3,192,8,16,3,30,3,10]⟩]
private theorem cst72k13:FQ.allOk 15 cst72c13=true:=by decide +kernel
@[reducible] private noncomputable def cst72c14:List FQ.C:=[⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r161,cst72r259,cst72r154,cst72r260,cst72r211,cst72r67,cst72r261,cst72r262,cst72r263,cst72r165,cst72r264,cst72r265,cst72r266],[528,235,-122,47,550,322,304,-122,300,106,3904,1,1,1010,264,7808,976]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r267,cst72r268,cst72r269,cst72r155,cst72r66,cst72r270,cst72r271,cst72r120,cst72r165,cst72r264,cst72r272,cst72r273,cst72r274],[25344,20080,2944,11056,5088,22112,6687,33599,11232,48,48,3743,13280,6016,76800,213984,6656]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r267,cst72r268,cst72r269,cst72r155,cst72r66,cst72r270,cst72r271,cst72r120,cst72r165,cst72r264,cst72r272,cst72r273,cst72r275],[25344,20080,2944,11056,5088,22112,6687,33599,11232,48,48,3743,13280,6016,76800,213984,-6656]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r161,cst72r152,cst72r276,cst72r269,cst72r155,cst72r66,cst72r67,cst72r277,cst72r193,cst72r278,cst72r74,cst72r196,cst72r279,cst72r280],[528,188,-169,691,481,105,-169,517,130,106,5408,1,1,760,1198,-264,10816]⟩,⟨[cst72r42,cst72r107,cst72r150,cst72r151,cst72r281,cst72r197,cst72r198,cst72r68,cst72r184,cst72r192,cst72r186,cst72r282,cst72r283,cst72r284,cst72r285,cst72r286],[1308,331,91,340,834,122,200,60,422,132,264,4458,1,1,78,4458]⟩,⟨[cst72r42,cst72r62,cst72r287,cst72r152,cst72r288,cst72r289,cst72r155,cst72r66,cst72r277,cst72r290,cst72r291,cst72r292,cst72r293,cst72r280,cst72r294,cst72r295,cst72r296],[1726,-169,1198,481,105,-169,517,130,9866,1,1,691,294,15274,760,1946,264]⟩,⟨[cst72r42,cst72r62,cst72r287,cst72r152,cst72r288,cst72r289,cst72r155,cst72r66,cst72r277,cst72r290,cst72r291,cst72r292,cst72r293,cst72r280,cst72r294,cst72r295,cst72r297],[1726,-169,1198,481,105,-169,517,130,9866,1,1,691,294,15274,760,1946,-264]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r287,cst72r128,cst72r299,cst72r168,cst72r211,cst72r178,cst72r300,cst72r301,cst72r67,cst72r114,cst72r293,cst72r158,cst72r165,cst72r264],[38624,2944,11056,13280,8800,6656,6687,26943,3008,48,48,3743,23552,25168,213984,60240,12672]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r304,cst72r25,cst72r162,cst72r115,cst72r305,cst72r306,cst72r142,cst72r307,cst72r308,cst72r68,cst72r309,cst72r310,cst72r311],[1067,714,-742,1676,-284,-578,1700,1357,5,11145,2057,5,458,1590,-1320,8000,1573]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r312,cst72r313,cst72r113,cst72r25,cst72r314,cst72r315,cst72r316,cst72r317,cst72r318,cst72r319,cst72r178,cst72r165,cst72r320],[1584,276,184,691,1020,-300,484,-976,553,3,6687,3,-792,4800,2913,3765,1758]⟩,⟨[cst72r42,cst72r62,cst72r321,cst72r25,cst72r3,cst72r322,cst72r178,cst72r120,cst72r323,cst72r324,cst72r52,cst72r325,cst72r326,cst72r238,cst72r327,cst72r328,cst72r329],[2239,1044,773,271,-1572,199,680,798,2,4458,29194,2,-528,3200,2396,2355,973]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r77,cst72r25,cst72r330,cst72r331,cst72r332,cst72r233,cst72r54,cst72r333,cst72r334,cst72r142,cst72r335,cst72r336,cst72r81],[1584,184,691,-1273,782,184,300,-1758,3,830,3765,3,3516,1635,2546,966,6256]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r287,cst72r128,cst72r337,cst72r168,cst72r178,cst72r261,cst72r338,cst72r170,cst72r301,cst72r67,cst72r68,cst72r339,cst72r340,cst72r341],[841,184,691,830,1382,376,1088,1772,6687,3,41503,3,904,954,-792,7808,1573]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r342,cst72r287,cst72r128,cst72r299,cst72r343,cst72r185,cst72r186,cst72r338,cst72r344,cst72r67,cst72r345,cst72r226,cst72r346,cst72r347],[787,-52,117,340,670,174,200,60,106,212,1,1,52,136,4458,52,305]⟩,⟨[cst72r42,cst72r124,cst72r348,cst72r349,cst72r197,cst72r198,cst72r350,cst72r351,cst72r292,cst72r352,cst72r264,cst72r353,cst72r354,cst72r93,cst72r355,cst72r356],[5745,3327,792,4662,1830,3000,108,15,1176,15,792,806,6768,66870,792,5347]⟩,⟨[cst72r42,cst72r107,cst72r150,cst72r357,cst72r281,cst72r152,cst72r153,cst72r358,cst72r359,cst72r360,cst72r361,cst72r264,cst72r354,cst72r170,cst72r362,cst72r363],[2119,265,1305,1255,734,610,1000,36,5,5,795,264,136,22290,264,991]⟩,⟨[cst72r42,cst72r124,cst72r125,cst72r349,cst72r364,cst72r365,cst72r366,cst72r246,cst72r367,cst72r368,cst72r369,cst72r292,cst72r370,cst72r115,cst72r371,cst72r372],[587,169,25,522,122,200,504,468,2229,1,18357,159,1,504,264,463]⟩]
private theorem cst72k14:FQ.allOk 16 cst72c14=true:=by decide +kernel
@[reducible] private noncomputable def cst72c15:List FQ.C:=[⟨[cst72r42,cst72r107,cst72r159,cst72r373,cst72r161,cst72r374,cst72r268,cst72r375,cst72r114,cst72r211,cst72r376,cst72r377,cst72r67,cst72r378,cst72r379,cst72r120,cst72r380,cst72r381],[1660,56,-235,66,757,1198,256,501,95,290,66,264,106,1,1,301,2408,-66]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r382,cst72r182,cst72r268,cst72r375,cst72r211,cst72r383,cst72r162,cst72r376,cst72r377,cst72r378,cst72r384,cst72r120,cst72r380,cst72r385],[1634,925,-266,757,198,566,768,1064,870,318,154,198,792,3,3,464,3712,198]⟩,⟨[cst72r42,cst72r62,cst72r205,cst72r206,cst72r207,cst72r208,cst72r209,cst72r210,cst72r251,cst72r327,cst72r386,cst72r387,cst72r67,cst72r129,cst72r388,cst72r203,cst72r52,cst72r213],[25344,-64,5088,9024,8048,17072,5792,9664,6687,26943,48,48,6751,25312,12672,213984,25168,512]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r389,cst72r390,cst72r391,cst72r209,cst72r392,cst72r393,cst72r327,cst72r394,cst72r395,cst72r120,cst72r110,cst72r388,cst72r203,cst72r73,cst72r170],[25344,9024,2944,5088,11056,11056,8800,6656,6687,26943,48,48,3743,13280,12672,213984,13136,23552]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r389,cst72r396,cst72r397,cst72r398,cst72r269,cst72r155,cst72r399,cst72r400,cst72r401,cst72r158,cst72r129,cst72r388,cst72r148,cst72r402,cst72r403],[105600,200,64200,21200,37400,33600,71000,64200,148600,623382,321,200,513600,105200,52800,2677782,121,64400]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r404,cst72r209,cst72r405,cst72r154,cst72r393,cst72r327,cst72r406,cst72r407,cst72r120,cst72r115,cst72r165,cst72r388,cst72r203,cst72r369],[25344,9904,2944,11056,15264,8800,6656,12256,6687,26943,48,48,3743,23552,13280,12672,213984,30528]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r408,cst72r409,cst72r393,cst72r327,cst72r111,cst72r178,cst72r410,cst72r411,cst72r165,cst72r264,cst72r203,cst72r388,cst72r61,cst72r93],[528,394,322,100,464,322,322,744,391,784,10304,1,798,264,20608,1,928,2576]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r161,cst72r404,cst72r209,cst72r260,cst72r211,cst72r66,cst72r412,cst72r413,cst72r120,cst72r203,cst72r165,cst72r414,cst72r158,cst72r369],[8448,1296,-1024,1680,6016,5088,9376,2229,13205,352,16,16,3253,25600,12448,-4224,71328,10176]⟩,⟨[cst72r82,cst72r415,cst72r416,cst72r417,cst72r418,cst72r209,cst72r419,cst72r176,cst72r327,cst72r328,cst72r420,cst72r421,cst72r87,cst72r115,cst72r129,cst72r422,cst72r203,cst72r142],[-64,5088,9024,8048,17072,25120,3008,6687,39615,176,48,48,6751,100864,25312,-12672,213984,25344]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r423,cst72r74,cst72r211,cst72r376,cst72r32,cst72r424,cst72r425,cst72r202,cst72r154,cst72r308,cst72r426,cst72r254,cst72r427],[1056,184,-488,1244,1013,1288,160,632,1056,308,4,4,88,43,1544,-1056,3904,4224]⟩,⟨[cst72r42,cst72r62,cst72r181,cst72r182,cst72r428,cst72r183,cst72r154,cst72r168,cst72r211,cst72r429,cst72r430,cst72r431,cst72r432,cst72r433,cst72r434,cst72r435,cst72r266,cst72r99],[1432,-331,691,1198,322,209,513,-331,91,162,132,264,10592,1,1,21184,2648,564]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r161,cst72r152,cst72r276,cst72r154,cst72r269,cst72r155,cst72r436,cst72r437,cst72r438,cst72r439,cst72r440,cst72r402,cst72r266,cst72r441,cst72r442],[422,188,-169,691,57,317,294,-169,305,106,212,5408,1,1,10816,936,1198,-52]⟩,⟨[cst72r42,cst72r62,cst72r214,cst72r443,cst72r268,cst72r154,cst72r289,cst72r155,cst72r277,cst72r444,cst72r445,cst72r292,cst72r293,cst72r285,cst72r280,cst72r272,cst72r295,cst72r446],[3165,-320,1946,1946,2930,246,-320,3110,32530,5,5,984,49,525,42770,8000,5990,1320]⟩,⟨[cst72r42,cst72r62,cst72r214,cst72r443,cst72r268,cst72r154,cst72r289,cst72r155,cst72r277,cst72r444,cst72r445,cst72r292,cst72r293,cst72r285,cst72r280,cst72r272,cst72r295,cst72r447],[3165,-320,1946,1946,2930,246,-320,3110,32530,5,5,984,49,525,42770,8000,5990,-1320]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r287,cst72r209,cst72r448,cst72r251,cst72r327,cst72r66,cst72r449,cst72r450,cst72r67,cst72r115,cst72r203,cst72r165,cst72r451,cst72r369],[38624,2944,11056,-25168,13280,22112,6016,6687,39615,3184,48,48,3743,124928,213984,60240,-12672,50336]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r182,cst72r452,cst72r260,cst72r211,cst72r453,cst72r66,cst72r431,cst72r454,cst72r455,cst72r456,cst72r106,cst72r233,cst72r264,cst72r369],[6855,1946,1566,3594,966,1566,2832,396,2952,792,36738,3,3,613,2073,86850,12528]⟩,⟨[cst72r82,cst72r457,cst72r458,cst72r459,cst72r3,cst72r1,cst72r460,cst72r328,cst72r461,cst72r367,cst72r462,cst72r388,cst72r463,cst72r310,cst72r178,cst72r464,cst72r233,cst72r138],[522,1432,1198,-100,622,-786,586,1772,1,2229,1,3547,-264,1600,971,1831,2864,691]⟩,⟨[cst72r82,cst72r457,cst72r458,cst72r459,cst72r3,cst72r1,cst72r460,cst72r328,cst72r461,cst72r367,cst72r462,cst72r463,cst72r310,cst72r178,cst72r110,cst72r233,cst72r138,cst72r464],[1566,749,47,-300,1866,-2358,1758,1769,3,6687,3,-792,4800,2913,3547,1498,2073,1946]⟩,⟨[cst72r42,cst72r62,cst72r205,cst72r206,cst72r207,cst72r208,cst72r289,cst72r25,cst72r3,cst72r465,cst72r277,cst72r466,cst72r467,cst72r310,cst72r162,cst72r129,cst72r52,cst72r468],[1584,-4,318,564,503,1067,-300,296,-788,3,6687,3,-792,4800,2913,1582,365,1758]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r209,cst72r154,cst72r168,cst72r25,cst72r261,cst72r469,cst72r470,cst72r233,cst72r79,cst72r471,cst72r472,cst72r473,cst72r474,cst72r54],[340,-64,293,-399,586,59,-686,622,21952,1,1,26,188,798,-264,39446,1600,1067]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r209,cst72r448,cst72r251,cst72r25,cst72r66,cst72r475,cst72r476,cst72r450,cst72r233,cst72r471,cst72r451,cst72r477,cst72r238,cst72r54],[1584,184,691,-1573,1382,376,-2058,2242,199,65856,3,3,830,3146,-792,118338,7808,3765]⟩,⟨[cst72r82,cst72r83,cst72r84,cst72r209,cst72r478,cst72r176,cst72r3,cst72r66,cst72r475,cst72r479,cst72r480,cst72r285,cst72r52,cst72r422,cst72r335,cst72r477,cst72r238,cst72r54],[184,691,-1573,1382,376,-2058,2242,199,65856,3,3,830,1584,-792,3146,118338,7808,3765]⟩,⟨[cst72r82,cst72r83,cst72r84,cst72r85,cst72r481,cst72r176,cst72r482,cst72r66,cst72r483,cst72r167,cst72r203,cst72r87,cst72r68,cst72r88,cst72r80,cst72r484,cst72r485,cst72r81],[-2,1,5,3,1,5,-3,3,1,160,3,7,3,7,10,2,-1,8]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r287,cst72r209,cst72r448,cst72r251,cst72r25,cst72r66,cst72r475,cst72r476,cst72r450,cst72r471,cst72r451,cst72r477,cst72r238,cst72r54],[2414,184,691,-1573,830,1382,376,-2058,2242,199,65856,3,3,3146,-792,118338,7808,3765]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r287,cst72r209,cst72r448,cst72r251,cst72r25,cst72r66,cst72r475,cst72r476,cst72r450,cst72r451,cst72r477,cst72r238,cst72r486,cst72r165],[2414,184,691,-1573,830,1382,376,-2058,2242,199,65856,3,3,-792,118338,7808,3146,3765]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r114,cst72r488,cst72r489,cst72r431,cst72r32,cst72r490,cst72r491,cst72r154,cst72r308,cst72r492,cst72r493],[1480,672,-952,2564,1969,1928,1600,480,-2164,580,1160,8,8,8,195,952,-952,35664]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r494,cst72r495,cst72r162,cst72r475,cst72r496,cst72r167,cst72r497,cst72r154,cst72r308,cst72r498,cst72r499],[2134,1428,-1484,3352,2351,5016,844,-568,-3146,1712,22290,10,4114,10,795,916,-2640,9248]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r423,cst72r500,cst72r494,cst72r495,cst72r475,cst72r501,cst72r167,cst72r502,cst72r154,cst72r308,cst72r503,cst72r171,cst72r69],[2134,1428,-1484,3352,2351,3220,264,2072,-3146,22290,10,88594,10,795,3556,2640,11872,1976]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r423,cst72r500,cst72r494,cst72r495,cst72r178,cst72r475,cst72r501,cst72r167,cst72r502,cst72r154,cst72r308,cst72r503,cst72r504],[2134,1428,-1484,3352,2351,3220,264,2072,-3146,1976,22290,10,88594,10,795,3556,2640,11872]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r505,cst72r506,cst72r494,cst72r113,cst72r475,cst72r507,cst72r508,cst72r54,cst72r509,cst72r510,cst72r477,cst72r171,cst72r142,cst72r511],[253,90,-122,322,-341,322,-422,300,13504,1,1,980,275,264,22550,976,117,682]⟩,⟨[cst72r42,cst72r62,cst72r287,cst72r512,cst72r289,cst72r25,cst72r147,cst72r513,cst72r514,cst72r515,cst72r516,cst72r517,cst72r148,cst72r518,cst72r473,cst72r519,cst72r441],[13373,4698,10782,2898,-6180,10878,-2161,1676,10256,197760,9,9,2161,2376,355398,37584,17514]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r520,cst72r289,cst72r25,cst72r521,cst72r246,cst72r277,cst72r522,cst72r523,cst72r524,cst72r525,cst72r526,cst72r371,cst72r527,cst72r519,cst72r196],[26400,26100,-21610,16100,-48740,74840,6910,7970,1559680,211,50,161,43220,97300,13200,2178722,208800,59900]⟩]
private theorem cst72k15:FQ.allOk 17 cst72c15=true:=by decide +kernel
@[reducible] private noncomputable def cst72c16:List FQ.C:=[⟨[cst72r42,cst72r62,cst72r242,cst72r528,cst72r529,cst72r289,cst72r25,cst72r521,cst72r246,cst72r277,cst72r530,cst72r531,cst72r525,cst72r526,cst72r532,cst72r527,cst72r519,cst72r327],[2640,2610,-2161,1610,1000,-4874,7484,691,4017,155968,5,5,4322,9730,1320,311936,20880,5990]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r533,cst72r534,cst72r209,cst72r535,cst72r536,cst72r537,cst72r538,cst72r226,cst72r539,cst72r308,cst72r236,cst72r66,cst72r540,cst72r541,cst72r542],[1067,714,-742,1573,1676,868,742,1036,-1573,1856,33152,5,1778,5936,6498,5,4839,1320]⟩,⟨[cst72r82,cst72r83,cst72r84,cst72r209,cst72r543,cst72r176,cst72r3,cst72r66,cst72r475,cst72r479,cst72r480,cst72r544,cst72r471,cst72r52,cst72r545,cst72r510,cst72r477,cst72r56],[184,691,-1573,550,416,-1266,1450,199,40512,3,3,1472,3146,1584,3765,792,67650,830]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r547,cst72r168,cst72r25,cst72r548,cst72r549,cst72r66,cst72r261,cst72r550,cst72r551,cst72r552,cst72r553,cst72r510,cst72r473,cst72r295],[2591,4698,2161,2898,-6180,10878,-2161,1676,10256,197760,9,9,37584,8870,2376,355398,10782]⟩,⟨[cst72r42,cst72r124,cst72r348,cst72r349,cst72r197,cst72r198,cst72r554,cst72r555,cst72r556,cst72r514,cst72r158,cst72r557,cst72r93,cst72r558,cst72r148,cst72r559,cst72r560],[1565,1044,1163,616,488,800,2,-1163,159,1554,53,4,64,4,2,1056,17832]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r528,cst72r289,cst72r25,cst72r277,cst72r522,cst72r523,cst72r561,cst72r477,cst72r562,cst72r563,cst72r233,cst72r564,cst72r565,cst72r527],[528,522,-294,586,-686,1208,21952,1,1,691,1198,1946,588,1218,-264,6288,39446]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r566,cst72r251,cst72r25,cst72r475,cst72r567,cst72r568,cst72r233,cst72r54,cst72r569,cst72r335,cst72r142,cst72r570,cst72r571,cst72r477],[158400,18400,69100,-157300,175800,-205800,224200,6585600,1367,300,83000,376500,1067,314600,193500,-79200,780800,7077114]⟩,⟨[cst72r42,cst72r62,cst72r572,cst72r573,cst72r25,cst72r574,cst72r575,cst72r576,cst72r577,cst72r578,cst72r561,cst72r579,cst72r562,cst72r580,cst72r233,cst72r581,cst72r582],[16896,16704,8437,-2229,18933,9408,-10315,71328,32,32,22112,38336,62272,20630,27754,1867,118696]⟩,⟨[cst72r82,cst72r83,cst72r84,cst72r85,cst72r481,cst72r176,cst72r66,cst72r583,cst72r167,cst72r388,cst72r87,cst72r68,cst72r80,cst72r88,cst72r584,cst72r585,cst72r81,cst72r586],[-2,1,5,3,1,5,3,1,160,3,7,3,10,7,2,-1,8,3]⟩,⟨[cst72r82,cst72r457,cst72r458,cst72r587,cst72r588,cst72r328,cst72r589,cst72r264,cst72r87,cst72r74,cst72r590,cst72r142,cst72r591,cst72r89,cst72r592,cst72r253,cst72r254,cst72r593],[-4,5,6,2,2,1,2,1,4,8,10,14,4,5,-2,16,4,1]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r594,cst72r595,cst72r249,cst72r273,cst72r596,cst72r246,cst72r583,cst72r67,cst72r247,cst72r584,cst72r369,cst72r597,cst72r254,cst72r310,cst72r598],[7,-2,5,3,3,1,2,4,13,6,2,10,12,19,-6,8,32,3]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r599,cst72r600,cst72r25,cst72r601,cst72r561,cst72r115,cst72r80,cst72r602,cst72r233,cst72r61,cst72r603,cst72r254,cst72r319,cst72r604],[925,1610,500,1460,1646,2930,1610,5,3670,69,2920,5,3990,8020,-1320,3292,23440,1715]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r342,cst72r287,cst72r128,cst72r605,cst72r168,cst72r178,cst72r430,cst72r431,cst72r432,cst72r606,cst72r170,cst72r607,cst72r67,cst72r608,cst72r341],[847,-52,117,340,730,374,200,136,140,106,212,2229,1,6581,1,188,-52,305]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r287,cst72r209,cst72r448,cst72r251,cst72r25,cst72r66,cst72r475,cst72r476,cst72r450,cst72r451,cst72r486,cst72r477,cst72r238,cst72r165],[2414,184,691,-1573,830,1382,376,-2058,2242,199,65856,3,3,-792,3146,118338,7808,3765]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r342,cst72r128,cst72r299,cst72r74,cst72r168,cst72r430,cst72r431,cst72r432,cst72r606,cst72r170,cst72r607,cst72r67,cst72r608,cst72r99,cst72r341],[117,-52,117,340,174,200,60,136,106,212,2229,1,6581,1,188,-52,730,305]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r342,cst72r128,cst72r605,cst72r168,cst72r178,cst72r430,cst72r431,cst72r454,cst72r606,cst72r607,cst72r67,cst72r608,cst72r493,cst72r99,cst72r341],[117,-52,117,340,374,200,136,140,106,212,4352,1,1,188,-52,13162,730,305]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r494,cst72r609,cst72r162,cst72r475,cst72r496,cst72r497,cst72r154,cst72r308,cst72r498,cst72r499,cst72r610],[32252,11696,-15704,41260,31327,67496,7512,-8916,8228,28496,285312,128,128,4005,6788,-33792,144704,35332]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r342,cst72r287,cst72r128,cst72r299,cst72r168,cst72r343,cst72r430,cst72r431,cst72r432,cst72r606,cst72r170,cst72r607,cst72r67,cst72r611,cst72r341],[787,-52,117,340,670,174,200,136,60,106,212,2229,1,6581,1,188,52,305]⟩,⟨[cst72r42,cst72r124,cst72r349,cst72r364,cst72r365,cst72r47,cst72r366,cst72r612,cst72r613,cst72r614,cst72r615,cst72r369,cst72r292,cst72r616,cst72r115,cst72r617,cst72r25],[587,169,522,122,200,60,240,132,264,2229,1,9909,184,1,240,331,1439]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r342,cst72r128,cst72r299,cst72r74,cst72r168,cst72r430,cst72r431,cst72r432,cst72r606,cst72r170,cst72r607,cst72r67,cst72r99,cst72r341,cst72r611],[117,-52,117,340,174,200,60,136,106,212,2229,1,6581,1,188,730,305,52]⟩,⟨[cst72r42,cst72r107,cst72r150,cst72r357,cst72r281,cst72r152,cst72r153,cst72r618,cst72r358,cst72r619,cst72r620,cst72r170,cst72r621,cst72r361,cst72r158,cst72r622,cst72r623],[2119,265,1305,1255,734,610,1000,136,36,11145,5,15497,5,795,400,991,264]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r624,cst72r625,cst72r437,cst72r32,cst72r496,cst72r626,cst72r154,cst72r308,cst72r560,cst72r627,cst72r628],[1480,1152,-952,2564,1969,1928,1600,480,580,1160,8,8,8,195,952,35664,952,2164]⟩,⟨[cst72r42,cst72r107,cst72r150,cst72r357,cst72r281,cst72r152,cst72r153,cst72r618,cst72r66,cst72r619,cst72r620,cst72r170,cst72r621,cst72r361,cst72r158,cst72r510,cst72r629],[431,53,261,251,154,122,200,80,468,2229,1,4789,1,159,80,264,251]⟩]
private theorem cst72k16:FQ.allOk 17 cst72c16=true:=by decide +kernel
@[reducible] private noncomputable def cst72c17:List FQ.C:=[⟨[cst72r42,cst72r62,cst72r242,cst72r630,cst72r289,cst72r155,cst72r561,cst72r399,cst72r631,cst72r632,cst72r158,cst72r295,cst72r633,cst72r148,cst72r69,cst72r634,cst72r233,cst72r54],[1056,400,385,973,400,1244,1382,3884,2,2,3200,2396,528,16684,1946,644,2038,770]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r635,cst72r636,cst72r637,cst72r638,cst72r224,cst72r196,cst72r639,cst72r640,cst72r67,cst72r148,cst72r110,cst72r633,cst72r264,cst72r254,cst72r233,cst72r73],[25344,2944,-12872,11056,12296,8800,6656,6687,26943,48,48,3743,23552,13280,12672,213984,46704,2432,25744]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r533,cst72r641,cst72r637,cst72r642,cst72r114,cst72r327,cst72r643,cst72r644,cst72r645,cst72r646,cst72r74,cst72r67,cst72r99,cst72r647,cst72r648,cst72r560],[1426,-344,1477,757,757,954,1000,81,1478,238,976,5,5,219,1320,82,-976,1320,4380]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r635,cst72r636,cst72r637,cst72r638,cst72r47,cst72r224,cst72r196,cst72r639,cst72r640,cst72r67,cst72r110,cst72r649,cst72r264,cst72r254,cst72r73,cst72r650],[25344,-12672,-12872,11056,12296,2912,9600,3456,6687,39615,48,48,19359,13280,-12672,213984,46704,25744,15616]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r651,cst72r652,cst72r653,cst72r224,cst72r196,cst72r246,cst72r654,cst72r655,cst72r656,cst72r115,cst72r184,cst72r657,cst72r264,cst72r69,cst72r73,cst72r658],[2640,946,-1597,3074,127,1266,946,4376,2635,7982,5,5,18128,5482,-1320,38254,6402,3194,1664]⟩,⟨[cst72r42,cst72r62,cst72r659,cst72r660,cst72r661,cst72r637,cst72r642,cst72r114,cst72r327,cst72r561,cst72r203,cst72r644,cst72r662,cst72r120,cst72r663,cst72r664,cst72r129,cst72r665,cst72r167],[866,190,190,427,617,434,210,167,654,291,422,190,338,18,2,2,688,-190,1520]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r398,cst72r666,cst72r260,cst72r211,cst72r453,cst72r514,cst72r431,cst72r454,cst72r667,cst72r668,cst72r74,cst72r233,cst72r264,cst72r669,cst72r142],[1087,240,522,613,322,522,944,132,371,264,12246,1,1,4176,691,28950,1198,1226]⟩,⟨[cst72r82,cst72r83,cst72r85,cst72r670,cst72r3,cst72r1,cst72r162,cst72r671,cst72r672,cst72r673,cst72r674,cst72r675,cst72r676,cst72r677,cst72r474,cst72r66,cst72r165,cst72r88,cst72r75],[-926,985,517,-1372,446,398,1852,1172,1172,9376,2,4458,2,-528,21952,39446,937,2061,1573]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r678,cst72r679,cst72r269,cst72r680,cst72r113,cst72r681,cst72r682,cst72r683,cst72r684,cst72r685,cst72r686,cst72r687,cst72r474,cst72r162,cst72r165,cst72r129],[1266,564,184,691,691,-1740,1924,-976,318,1440,11520,3,6687,3,-792,27840,48993,830,3209]⟩,⟨[cst72r42,cst72r62,cst72r214,cst72r688,cst72r3,cst72r162,cst72r689,cst72r120,cst72r690,cst72r691,cst72r692,cst72r67,cst72r52,cst72r693,cst72r694,cst72r474,cst72r66,cst72r441,cst72r54],[235,-169,691,-100,-95,340,586,1,1,2229,1,69,1006,293,-264,1600,971,1198,1382]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r695,cst72r573,cst72r25,cst72r3,cst72r538,cst72r672,cst72r696,cst72r697,cst72r698,cst72r699,cst72r700,cst72r701,cst72r178,cst72r99,cst72r702,cst72r142],[11,184,691,954,-300,484,-976,1020,1758,3,6687,3,879,-792,4800,2913,830,694,1908]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r703,cst72r704,cst72r168,cst72r25,cst72r3,cst72r705,cst72r261,cst72r706,cst72r707,cst72r474,cst72r538,cst72r99,cst72r142,cst72r369,cst72r708],[2112,-173,503,-424,1255,1255,-400,227,-883,4,8916,4,-1056,6400,3884,2780,319,848,2344]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r160,cst72r182,cst72r680,cst72r113,cst72r66,cst72r709,cst72r710,cst72r67,cst72r277,cst72r711,cst72r712,cst72r713,cst72r714,cst72r715,cst72r474],[1385,226,184,691,830,184,-976,720,300,1758,318,2400,3,6687,3,1029,-792,6687]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r114,cst72r494,cst72r495,cst72r716,cst72r377,cst72r717,cst72r718,cst72r167,cst72r719,cst72r308,cst72r720,cst72r213],[171,58,-106,314,251,120,254,168,28,-251,106,212,2229,1,3125,1,134,-52,432]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r721,cst72r722,cst72r723,cst72r178,cst72r560,cst72r724,cst72r67,cst72r725,cst72r233,cst72r726,cst72r256,cst72r238,cst72r258],[1546,-850,686,1367,1754,5580,586,2048,-1367,722,65536,1,2898,1,839,-264,4688,11160,3508]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r287,cst72r566,cst72r154,cst72r251,cst72r25,cst72r643,cst72r377,cst72r717,cst72r727,cst72r728,cst72r165,cst72r729,cst72r562,cst72r162,cst72r730],[3761,368,1382,-2079,1660,1382,2803,-1982,2350,1067,2134,63424,6,6,7530,550,100100,1456,4158]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r209,cst72r535,cst72r536,cst72r732,cst72r538,cst72r733,cst72r734,cst72r226,cst72r735,cst72r308,cst72r736,cst72r167,cst72r737],[1067,714,-742,1676,1573,1590,2508,422,-284,-1573,856,11145,5,2057,5,458,-1320,4624,3180]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r528,cst72r289,cst72r25,cst72r147,cst72r515,cst72r738,cst72r739,cst72r148,cst72r579,cst72r233,cst72r740,cst72r447,cst72r563,cst72r565,cst72r741],[78016,33408,-43317,37504,-4458,37866,-19723,142656,64,64,19723,76672,53451,63947,-16896,86634,402432,124544]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r566,cst72r251,cst72r25,cst72r377,cst72r717,cst72r727,cst72r728,cst72r233,cst72r142,cst72r477,cst72r729,cst72r81,cst72r335,cst72r562,cst72r54],[1584,184,691,-1573,691,-991,1175,1067,31712,3,3,830,1935,1067,275,728,3146,50050,3765]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r566,cst72r251,cst72r25,cst72r583,cst72r717,cst72r727,cst72r742,cst72r233,cst72r142,cst72r743,cst72r744,cst72r81,cst72r335,cst72r562,cst72r54],[1584,184,691,-1573,691,-991,1175,-1067,31712,3,3,830,1935,2134,275,728,3146,50050,3765]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r128,cst72r337,cst72r168,cst72r25,cst72r430,cst72r178,cst72r683,cst72r432,cst72r606,cst72r745,cst72r233,cst72r746,cst72r747,cst72r579,cst72r571,cst72r54],[11,184,691,1382,376,-2058,2242,1573,1772,3146,65856,3,3,830,6292,-792,118338,7808,3765]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r635,cst72r637,cst72r748,cst72r224,cst72r25,cst72r246,cst72r733,cst72r749,cst72r640,cst72r649,cst72r579,cst72r319,cst72r162,cst72r750,cst72r110,cst72r751],[1584,184,-1573,691,1382,376,-2058,2242,199,65856,3,3,-792,118338,7808,1382,3146,830,3074]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r533,cst72r534,cst72r209,cst72r535,cst72r536,cst72r537,cst72r538,cst72r733,cst72r734,cst72r226,cst72r735,cst72r308,cst72r736,cst72r319,cst72r66,cst72r541],[1067,714,-742,1573,1676,2508,422,-284,-1573,856,11145,5,2057,5,458,-1320,4624,6498,4839]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r209,cst72r535,cst72r536,cst72r732,cst72r538,cst72r733,cst72r734,cst72r226,cst72r735,cst72r308,cst72r736,cst72r319,cst72r752],[1067,714,-742,1676,1573,1590,2508,422,-284,-1573,856,11145,5,2057,5,458,-1320,4624,3180]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r528,cst72r289,cst72r25,cst72r147,cst72r246,cst72r515,cst72r738,cst72r739,cst72r148,cst72r741,cst72r753,cst72r754,cst72r755,cst72r756,cst72r579],[78016,33408,-51765,20608,-4458,37866,-11275,45003,142656,64,64,11275,124544,55499,16896,267264,103530,76672]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r536,cst72r732,cst72r162,cst72r733,cst72r490,cst72r226,cst72r759,cst72r308,cst72r760,cst72r180,cst72r369],[1067,714,-742,1676,1573,1590,1610,132,1036,-1573,988,11145,5,44297,5,1778,1320,5936,3180]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r566,cst72r251,cst72r761,cst72r66,cst72r762,cst72r763,cst72r167,cst72r764,cst72r203,cst72r67,cst72r765,cst72r766,cst72r171,cst72r52,cst72r165],[253,-122,322,-66,322,128,-275,158,2229,1,6325,1,275,250,132,264,976,90,980]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r533,cst72r534,cst72r757,cst72r758,cst72r536,cst72r537,cst72r162,cst72r733,cst72r490,cst72r226,cst72r759,cst72r308,cst72r767,cst72r66,cst72r541,cst72r760],[1067,714,-742,1573,1676,1610,132,1036,-1573,988,11145,5,44297,5,1778,5936,6498,4839,1320]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r768,cst72r533,cst72r209,cst72r168,cst72r25,cst72r769,cst72r770,cst72r376,cst72r619,cst72r771,cst72r772,cst72r61,cst72r773,cst72r477,cst72r774,cst72r99],[2269,1800,1449,752,2483,2898,-2316,4116,-2483,871,6070,74112,9,9,6470,2376,108102,14400,4986]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r731,cst72r775,cst72r776,cst72r224,cst72r225,cst72r162,cst72r733,cst72r777,cst72r226,cst72r778,cst72r67,cst72r767,cst72r752,cst72r52,cst72r760],[714,-742,1676,1573,1590,1610,132,1036,-1573,988,11145,5,44297,5,1778,5936,3180,1067,1320]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r779,cst72r637,cst72r780,cst72r536,cst72r732,cst72r178,cst72r733,cst72r781,cst72r226,cst72r782,cst72r308,cst72r236,cst72r783,cst72r784],[277,58,-106,314,251,-106,16,306,80,-251,150,2229,1,4789,1,186,848,212,264]⟩,⟨[cst72r42,cst72r62,cst72r659,cst72r785,cst72r775,cst72r776,cst72r224,cst72r225,cst72r162,cst72r733,cst72r777,cst72r226,cst72r786,cst72r67,cst72r787,cst72r788,cst72r369,cst72r789,cst72r760],[714,-742,1573,1676,1610,132,1036,-1573,988,11145,5,44297,5,1778,5936,6498,1067,4839,1320]⟩]
private theorem cst72k17:FQ.allOk 18 cst72c17=true:=by decide +kernel
@[reducible] private noncomputable def cst72c18:List FQ.C:=[⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r536,cst72r732,cst72r162,cst72r733,cst72r490,cst72r226,cst72r759,cst72r308,cst72r787,cst72r790,cst72r760],[1067,714,-742,1676,1573,1590,1610,132,1036,-1573,988,11145,5,44297,5,1778,5936,3180,1320]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r536,cst72r732,cst72r162,cst72r733,cst72r490,cst72r226,cst72r759,cst72r308,cst72r791,cst72r792,cst72r760],[1067,714,-742,1676,1573,1590,1610,132,1036,-1573,988,11145,5,44297,5,1778,5936,3180,1320]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r536,cst72r732,cst72r162,cst72r733,cst72r490,cst72r226,cst72r759,cst72r308,cst72r793,cst72r552,cst72r760],[1067,714,-742,1676,1573,1590,1610,132,1036,-1573,988,11145,5,44297,5,1778,5936,3180,1320]⟩,⟨[cst72r42,cst72r62,cst72r659,cst72r660,cst72r209,cst72r794,cst72r224,cst72r25,cst72r225,cst72r795,cst72r538,cst72r733,cst72r796,cst72r797,cst72r798,cst72r799,cst72r579,cst72r129,cst72r800],[11752,10594,12536,6709,13418,1394,-13696,24290,-12536,4839,33038,438272,46,46,84752,12144,671476,28272,38490]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r536,cst72r732,cst72r162,cst72r733,cst72r490,cst72r226,cst72r759,cst72r308,cst72r760,cst72r801,cst72r802],[1067,714,-742,1676,1573,1590,1610,132,1036,-1573,988,11145,5,44297,5,1778,1320,5936,3180]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r173,cst72r803,cst72r209,cst72r804,cst72r224,cst72r25,cst72r225,cst72r795,cst72r538,cst72r733,cst72r796,cst72r805,cst72r799,cst72r99,cst72r806,cst72r807],[181610,45498,177699,158039,65855,139194,108102,-53496,98994,-223894,44297,361826,1711872,768,768,202752,209268,131710,363984]⟩,⟨[cst72r42,cst72r87,cst72r808,cst72r809,cst72r810,cst72r811,cst72r812,cst72r813,cst72r814,cst72r815,cst72r162,cst72r733,cst72r816,cst72r226,cst72r817,cst72r32,cst72r760,cst72r818,cst72r765],[253,90,66,-122,322,275,318,322,128,-275,224,2229,1,6325,1,250,264,976,636]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r173,cst72r803,cst72r819,cst72r637,cst72r642,cst72r224,cst72r25,cst72r225,cst72r820,cst72r162,cst72r733,cst72r821,cst72r822,cst72r760,cst72r99,cst72r823],[350745,46694,327437,293032,65855,65855,210662,222106,-93618,140312,-358887,61056,534413,2995776,1344,1344,354816,300364,373552]⟩,⟨[cst72r42,cst72r62,cst72r824,cst72r215,cst72r605,cst72r146,cst72r25,cst72r825,cst72r330,cst72r826,cst72r437,cst72r827,cst72r606,cst72r560,cst72r828,cst72r829,cst72r830,cst72r54,cst72r162],[471,28,2762,769,1538,472,28,518,304,879,1758,6687,3,6687,3,234,966,7062,7504]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r374,cst72r573,cst72r538,cst72r331,cst72r697,cst72r831,cst72r369,cst72r832,cst72r68,cst72r67,cst72r833,cst72r334,cst72r834,cst72r701,cst72r835],[4834,1044,973,2396,3740,680,-1172,4458,2,124138,2,997,2696,3352,2344,644,3200,1970]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r594,cst72r249,cst72r836,cst72r224,cst72r246,cst72r226,cst72r837,cst72r633,cst72r67,cst72r74,cst72r602,cst72r252,cst72r838,cst72r253,cst72r254,cst72r839],[2385,-850,1754,839,686,586,2048,722,65536,1,1367,2898,798,1,3508,-264,4688,1372,1367]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r840,cst72r243,cst72r841,cst72r842,cst72r583,cst72r843,cst72r67,cst72r844,cst72r563,cst72r213,cst72r743,cst72r52,cst72r845,cst72r227,cst72r69,cst72r846],[1949,-154,-1470,747,691,1382,882,-2048,5,154,5,2940,462,4096,2534,728,7056,5640,691]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r635,cst72r637,cst72r748,cst72r224,cst72r25,cst72r246,cst72r733,cst72r749,cst72r640,cst72r847,cst72r110,cst72r69,cst72r649,cst72r254,cst72r319,cst72r579],[1584,184,-1573,691,1382,376,-2058,2242,199,65856,3,3,3146,830,3074,-792,1382,7808,118338]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r533,cst72r534,cst72r209,cst72r535,cst72r536,cst72r538,cst72r733,cst72r734,cst72r226,cst72r735,cst72r308,cst72r73,cst72r736,cst72r61,cst72r319,cst72r848],[1067,714,-742,1573,1676,2508,422,-284,856,11145,5,2057,5,458,4839,-1320,6498,4624,1573]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r635,cst72r637,cst72r748,cst72r224,cst72r25,cst72r246,cst72r733,cst72r749,cst72r640,cst72r751,cst72r649,cst72r162,cst72r750,cst72r579,cst72r319,cst72r110],[1584,184,-1573,691,1382,376,-2058,2242,199,65856,3,3,3074,-792,1382,3146,118338,7808,830]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r533,cst72r534,cst72r209,cst72r535,cst72r536,cst72r538,cst72r733,cst72r734,cst72r226,cst72r735,cst72r308,cst72r541,cst72r736,cst72r66,cst72r848,cst72r319],[1067,714,-742,1573,1676,2508,422,-284,856,11145,5,2057,5,458,4839,-1320,6498,1573,4624]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r840,cst72r849,cst72r652,cst72r250,cst72r47,cst72r25,cst72r850,cst72r430,cst72r431,cst72r851,cst72r852,cst72r853,cst72r253,cst72r178,cst72r750,cst72r493],[1535,184,-394,3074,830,691,1382,756,184,300,879,1758,3,3,966,6256,7530,788,13374]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r114,cst72r494,cst72r716,cst72r377,cst72r717,cst72r718,cst72r167,cst72r719,cst72r308,cst72r720,cst72r610,cst72r213],[171,58,-106,314,251,120,254,168,28,106,212,2229,1,3125,1,134,-52,251,432]⟩,⟨[cst72r42,cst72r87,cst72r808,cst72r809,cst72r810,cst72r811,cst72r812,cst72r209,cst72r854,cst72r814,cst72r538,cst72r733,cst72r855,cst72r856,cst72r32,cst72r319,cst72r857,cst72r752,cst72r858],[42207,25772,2057,-27670,63947,59169,61056,97130,15382,-13374,34516,427968,192,192,14296,184144,-50688,122112,59169]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r209,cst72r535,cst72r536,cst72r538,cst72r733,cst72r734,cst72r226,cst72r735,cst72r308,cst72r737,cst72r736,cst72r859,cst72r167],[1067,714,-742,1676,1573,1590,2508,422,-284,856,11145,5,2057,5,458,3180,-1320,1573,4624]⟩,⟨[cst72r42,cst72r87,cst72r808,cst72r809,cst72r810,cst72r811,cst72r812,cst72r209,cst72r854,cst72r115,cst72r860,cst72r431,cst72r855,cst72r861,cst72r32,cst72r862,cst72r752,cst72r493,cst72r863],[370,168,2,-238,641,541,201,482,400,120,145,290,2,2,238,-238,402,8916,541]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r494,cst72r624,cst72r716,cst72r377,cst72r717,cst72r718,cst72r167,cst72r719,cst72r308,cst72r864,cst72r865,cst72r610],[171,118,-106,314,251,228,200,28,60,79,158,2229,1,3125,1,134,27,106,251]⟩,⟨[cst72r42,cst72r124,cst72r125,cst72r364,cst72r365,cst72r47,cst72r366,cst72r612,cst72r613,cst72r614,cst72r615,cst72r369,cst72r616,cst72r115,cst72r866,cst72r3,cst72r867,cst72r868],[325,845,920,610,1000,248,1408,530,1060,11145,5,56201,5,1460,52,2610,1785,52]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r114,cst72r494,cst72r716,cst72r377,cst72r717,cst72r718,cst72r167,cst72r719,cst72r308,cst72r864,cst72r869,cst72r865],[171,58,-106,314,251,228,200,60,28,79,158,2229,1,3125,1,134,27,251,106]⟩]
private theorem cst72k18:FQ.allOk 18 cst72c18=true:=by decide +kernel
@[reducible] private noncomputable def cst72c19:List FQ.C:=[⟨[cst72r42,cst72r107,cst72r159,cst72r373,cst72r161,cst72r259,cst72r191,cst72r154,cst72r260,cst72r211,cst72r453,cst72r870,cst72r871,cst72r872,cst72r873,cst72r874,cst72r875,cst72r266,cst72r876,cst72r877],[409,162,-182,13,704,309,86,351,-195,201,106,13,264,6240,1,1,12480,1560,1198,-13]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r373,cst72r161,cst72r259,cst72r154,cst72r260,cst72r211,cst72r453,cst72r870,cst72r871,cst72r872,cst72r873,cst72r874,cst72r233,cst72r875,cst72r266,cst72r876,cst72r878],[4111,1974,-1036,31,5734,2867,2643,-1067,2669,1126,31,2376,34144,9,9,516,68288,8536,10782,31]⟩,⟨[cst72r42,cst72r124,cst72r348,cst72r349,cst72r197,cst72r198,cst72r554,cst72r155,cst72r158,cst72r514,cst72r870,cst72r685,cst72r879,cst72r880,cst72r881,cst72r37,cst72r435,cst72r25,cst72r882],[590,261,264,154,122,200,-264,-106,1056,204,264,12906,1,1,199,172,21354,107,-264]⟩,⟨[cst72r42,cst72r107,cst72r159,cst72r373,cst72r161,cst72r128,cst72r883,cst72r260,cst72r211,cst72r178,cst72r376,cst72r377,cst72r884,cst72r885,cst72r106,cst72r233,cst72r886,cst72r887,cst72r876,cst72r888],[213387,86002,46107,12672,79173,75387,1893,33435,122043,90486,12672,50688,240,240,58553,99339,368856,1069920,287520,-12672]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r889,cst72r890,cst72r211,cst72r376,cst72r891,cst72r892,cst72r633,cst72r308,cst72r70,cst72r233,cst72r203,cst72r69,cst72r165,cst72r893,cst72r894,cst72r895],[14064,1760,-4576,14816,14816,6687,12991,13312,48,48,13312,24575,4336,2032,213984,41728,48960,-13312,12672,53248]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r128,cst72r896,cst72r74,cst72r890,cst72r211,cst72r376,cst72r897,cst72r898,cst72r633,cst72r308,cst72r70,cst72r203,cst72r254,cst72r165,cst72r899,cst72r895],[12672,3616,-5504,15280,352,15104,1216,6687,14271,12672,48,48,12672,24863,4048,213984,44032,47568,-12672,50688]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r651,cst72r630,cst72r900,cst72r251,cst72r327,cst72r643,cst72r377,cst72r901,cst72r902,cst72r67,cst72r114,cst72r285,cst72r388,cst72r876,cst72r69,cst72r73,cst72r650],[37456,2240,-13912,14720,12312,7360,6687,26943,6336,12672,48,48,4447,17920,18448,213984,57504,54064,27824,8096]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r651,cst72r630,cst72r900,cst72r251,cst72r327,cst72r643,cst72r377,cst72r901,cst72r902,cst72r67,cst72r114,cst72r285,cst72r388,cst72r876,cst72r69,cst72r73,cst72r903],[7088,2096,-3288,10304,56,1104,2229,8981,2112,4224,16,16,133,16768,752,71328,19168,20720,6576,4048]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r904,cst72r25,cst72r162,cst72r689,cst72r148,cst72r327,cst72r716,cst72r377,cst72r905,cst72r906,cst72r427,cst72r907,cst72r308,cst72r908,cst72r909],[171,58,-106,314,251,28,254,340,251,123,-1600,106,212,2229,1,2229,1,106,251,-52]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r904,cst72r25,cst72r162,cst72r115,cst72r211,cst72r158,cst72r870,cst72r871,cst72r154,cst72r905,cst72r910,cst72r427,cst72r911,cst72r308,cst72r912],[2134,1428,-1484,3352,2351,2072,6630,6546,74,-16000,9944,3146,2640,795,22290,10,22290,10,4630,-3146]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r287,cst72r154,cst72r904,cst72r25,cst72r3,cst72r913,cst72r914,cst72r261,cst72r915,cst72r916,cst72r917,cst72r918,cst72r493,cst72r919,cst72r920,cst72r921,cst72r376],[841,184,691,830,368,1088,184,-340,1388,1122,11104,3,318,636,6687,6687,3,1255,-156,17408]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r289,cst72r25,cst72r3,cst72r66,cst72r922,cst72r923,cst72r924,cst72r925,cst72r926,cst72r927,cst72r928,cst72r701,cst72r162,cst72r165,cst72r369,cst72r233],[1584,184,691,-1573,-2058,2242,-976,1205,1758,1758,14064,3,6687,3,-792,32928,59169,3765,3146,830]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r374,cst72r47,cst72r573,cst72r25,cst72r3,cst72r929,cst72r672,cst72r673,cst72r930,cst72r614,cst72r931,cst72r700,cst72r474,cst72r178,cst72r876,cst72r73,cst72r285],[2417,522,-985,1198,59,-686,1208,-786,586,586,4688,1,2229,1,-264,10976,19723,1946,1970,691]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r635,cst72r168,cst72r25,cst72r3,cst72r246,cst72r932,cst72r654,cst72r933,cst72r872,cst72r934,cst72r69,cst72r935,cst72r701,cst72r538,cst72r110,cst72r73,cst72r254],[1584,184,-1573,691,-2058,2242,-976,2963,1758,14064,3,6687,3,3074,-792,32928,59169,830,3146,1382]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r114,cst72r936,cst72r488,cst72r376,cst72r377,cst72r905,cst72r937,cst72r427,cst72r938,cst72r154,cst72r308,cst72r939,cst72r940],[10670,7140,-7420,16760,11755,13520,10000,1844,1784,-14574,1156,4624,111450,50,111450,50,3975,8576,-1156,8576]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r768,cst72r533,cst72r776,cst72r114,cst72r251,cst72r941,cst72r942,cst72r643,cst72r377,cst72r717,cst72r943,cst72r167,cst72r944,cst72r67,cst72r945,cst72r538,cst72r66],[481,-156,1383,2111,694,2766,608,888,458,-694,1465,2930,11145,5,39561,5,1044,1610,14128,5610]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r721,cst72r722,cst72r343,cst72r723,cst72r946,cst72r947,cst72r560,cst72r948,cst72r67,cst72r949,cst72r256,cst72r238,cst72r258,cst72r69],[1146,-650,586,1067,1254,4080,586,1448,539,-1067,2229,1,48565,1,2098,-264,3088,8160,2508,961]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r721,cst72r722,cst72r723,cst72r946,cst72r947,cst72r560,cst72r948,cst72r67,cst72r950,cst72r949,cst72r256,cst72r238,cst72r258,cst72r369],[128200,-87200,121900,158400,106700,415500,175800,111000,-158400,1870131,839,5422131,300,198200,539,-79200,64000,831000,213400,35100]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r951,cst72r224,cst72r225,cst72r952,cst72r953,cst72r954,cst72r955,cst72r226,cst72r956,cst72r67,cst72r52,cst72r957,cst72r538,cst72r258,cst72r369],[58,-106,314,251,30,314,88,-251,136,272,2229,1,5045,1,194,141,8,912,60,258]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r273,cst72r596,cst72r722,cst72r25,cst72r958,cst72r946,cst72r959,cst72r960,cst72r155,cst72r233,cst72r961,cst72r562,cst72r226,cst72r962,cst72r751],[6958,-884,-4839,3074,5401,10802,332,-6886,6002,-3074,220352,19,19,1158,2285,-5016,356002,33056,9678,16950]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r374,cst72r573,cst72r963,cst72r331,cst72r697,cst72r964,cst72r369,cst72r965,cst72r115,cst72r67,cst72r334,cst72r833,cst72r834,cst72r563,cst72r701,cst72r966],[2417,522,-340,1198,1190,-645,-586,2229,1,40309,1,645,668,1172,1336,322,680,1600,1946]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r967,cst72r595,cst72r968,cst72r273,cst72r969,cst72r970,cst72r971,cst72r514,cst72r946,cst72r972,cst72r973,cst72r308,cst72r974,cst72r975,cst72r310,cst72r254,cst72r369],[42207,25772,-27670,-2057,59169,63947,97130,15382,-13374,-59169,32459,427968,192,192,14296,-50688,4114,184144,246232,178001]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r487,cst72r114,cst72r494,cst72r495,cst72r870,cst72r953,cst72r976,cst72r937,cst72r167,cst72r977,cst72r154,cst72r308,cst72r978,cst72r979],[10670,7140,-7420,16760,11755,13520,10000,1844,1784,-14574,1156,4624,111450,50,168538,50,3975,10360,-1156,7420]⟩,⟨[cst72r42,cst72r124,cst72r348,cst72r349,cst72r197,cst72r198,cst72r554,cst72r980,cst72r555,cst72r556,cst72r870,cst72r953,cst72r981,cst72r982,cst72r32,cst72r148,cst72r983,cst72r984,cst72r81],[52964,46980,52335,11584,21960,36000,-7824,16136,-44156,7420,9504,38016,180,180,1325,1680,-9504,802440,250368]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r423,cst72r500,cst72r494,cst72r985,cst72r495,cst72r870,cst72r953,cst72r986,cst72r987,cst72r154,cst72r308,cst72r988,cst72r984,cst72r989,cst72r237],[2134,4204,-1484,3352,2351,3220,264,1544,2776,-2618,528,2112,10,10,795,3556,-528,44580,49408,11872]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r173,cst72r268,cst72r990,cst72r114,cst72r251,cst72r25,cst72r991,cst72r992,cst72r870,cst72r953,cst72r976,cst72r993,cst72r994,cst72r99,cst72r995,cst72r984,cst72r996],[8105,530,8870,10375,4800,6470,2372,-2228,910,-8527,1590,1848,7392,71296,35,35,6450,-1848,13438,4240]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r967,cst72r595,cst72r968,cst72r997,cst72r970,cst72r971,cst72r514,cst72r946,cst72r998,cst72r560,cst72r999,cst72r308,cst72r369,cst72r1000,cst72r1001,cst72r1002,cst72r254],[253,90,-122,-66,275,322,322,128,-275,158,2229,1,6325,1,250,717,264,976,132,1194]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r836,cst72r224,cst72r25,cst72r1003,cst72r1004,cst72r246,cst72r733,cst72r851,cst72r1005,cst72r178,cst72r1006,cst72r1007,cst72r1008,cst72r579,cst72r1009,cst72r669],[6940,26100,13418,19460,16100,-25388,51488,-19460,10802,35214,812416,211,50,38920,161,26836,13200,684194,208800,59900]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r599,cst72r273,cst72r224,cst72r25,cst72r1010,cst72r1011,cst72r66,cst72r733,cst72r1012,cst72r1013,cst72r1014,cst72r1015,cst72r81,cst72r1016,cst72r579,cst72r99],[5885,5000,4025,752,7315,8050,-5932,10932,-7315,2503,17446,189824,25,25,1504,40000,14630,6600,268198,13850]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r653,cst72r224,cst72r25,cst72r1003,cst72r246,cst72r733,cst72r851,cst72r226,cst72r1005,cst72r266,cst72r544,cst72r847,cst72r1017,cst72r1008,cst72r669],[6095,2610,-2979,1946,1610,1782,828,-1946,4581,11145,5,68169,5,3892,20880,5958,5401,1320,5990]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r273,cst72r1018,cst72r722,cst72r25,cst72r958,cst72r246,cst72r946,cst72r959,cst72r960,cst72r1019,cst72r266,cst72r1020,cst72r1008,cst72r562,cst72r155],[6958,-884,-4839,3074,5401,1434,4684,-1870,986,-3074,2285,59840,19,19,7072,16950,9678,5016,34978,1158]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r599,cst72r1021,cst72r273,cst72r1022,cst72r722,cst72r25,cst72r1023,cst72r66,cst72r946,cst72r1024,cst72r1025,cst72r1019,cst72r504,cst72r1026,cst72r1016,cst72r99],[67551,-10774,17489,-44297,33825,38010,12650,49174,-13374,2600,-33825,24011,427968,192,192,86192,143670,88594,50688,8020]⟩]
private theorem cst72k19:FQ.allOk 19 cst72c19=true:=by decide +kernel
@[reducible] private noncomputable def cst72c20:List FQ.C:=[⟨[cst72r82,cst72r457,cst72r458,cst72r595,cst72r1027,cst72r1028,cst72r3,cst72r1029,cst72r1030,cst72r328,cst72r946,cst72r1031,cst72r1032,cst72r171,cst72r1033,cst72r1034,cst72r511,cst72r1035,cst72r110],[100224,177699,43447,144823,61824,-13374,113598,-144823,55499,357005,427968,192,192,289646,801792,355398,350483,50688,186569]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r599,cst72r1021,cst72r273,cst72r1022,cst72r722,cst72r25,cst72r1023,cst72r66,cst72r946,cst72r1024,cst72r1025,cst72r1036,cst72r171,cst72r1037,cst72r1016,cst72r99],[67551,-10774,17489,-44297,33825,38010,12650,49174,-13374,2600,-33825,24011,427968,192,192,86192,143670,88594,50688,8020]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r653,cst72r224,cst72r25,cst72r1003,cst72r1004,cst72r246,cst72r733,cst72r851,cst72r1005,cst72r1038,cst72r1039,cst72r1040,cst72r1008,cst72r579,cst72r669],[3470,13050,6709,9730,8050,-12694,25744,-9730,5401,33707,406208,25,25,19460,104400,13418,6600,700966,29950]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r599,cst72r1021,cst72r273,cst72r1022,cst72r722,cst72r25,cst72r1023,cst72r66,cst72r946,cst72r1024,cst72r1025,cst72r1041,cst72r1042,cst72r1043,cst72r1016,cst72r99],[67551,-10774,17489,-44297,33825,38010,12650,49174,-13374,2600,-33825,24011,427968,192,192,86192,143670,88594,50688,8020]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r287,cst72r128,cst72r299,cst72r146,cst72r330,cst72r178,cst72r256,cst72r431,cst72r1044,cst72r1045,cst72r493,cst72r1046,cst72r561,cst72r1047,cst72r1048,cst72r165],[748,66,228,286,56,200,100,390,6,66,264,2229,1,2229,1,73,66,-66,1262]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r173,cst72r268,cst72r990,cst72r936,cst72r850,cst72r162,cst72r376,cst72r377,cst72r905,cst72r993,cst72r427,cst72r1049,cst72r561,cst72r1050,cst72r99,cst72r341],[388,198,684,198,168,600,1298,172,18,198,792,6687,3,6687,3,219,-198,858,998]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r173,cst72r268,cst72r990,cst72r114,cst72r936,cst72r376,cst72r377,cst72r905,cst72r993,cst72r427,cst72r1049,cst72r561,cst72r67,cst72r1050,cst72r1051,cst72r99,cst72r1052],[6130,-530,6790,7070,3580,5000,286,1846,1214,4856,55725,25,55725,25,3975,1744,-1214,1744,2790,5856]⟩,⟨[cst72r82,cst72r1053,cst72r1054,cst72r1055,cst72r1056,cst72r1057,cst72r1058,cst72r483,cst72r954,cst72r1059,cst72r226,cst72r1060,cst72r87,cst72r61,cst72r369,cst72r1061,cst72r1062,cst72r253,cst72r233,cst72r1063],[-884,3074,5401,5401,3686,4342,4839,-5733,42351,19,160303,19,4570,1158,11300,11466,717,12808,16950,3074]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r842,cst72r722,cst72r1064,cst72r1065,cst72r560,cst72r1066,cst72r67,cst72r1067,cst72r563,cst72r170,cst72r1068,cst72r726,cst72r227,cst72r69,cst72r1069],[6958,-884,-4839,3074,5401,3501,747,9181,-7633,23904,19,1631,19,9678,8023,15266,2617,28008,16950,3074]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r65,cst72r721,cst72r722,cst72r178,cst72r946,cst72r947,cst72r560,cst72r948,cst72r67,cst72r949,cst72r227,cst72r228,cst72r170,cst72r1070],[1685,-650,586,1067,1254,4080,539,586,1448,422,2229,1,48565,1,2098,-264,3088,2508,8160,1067]⟩,⟨[cst72r42,cst72r62,cst72r824,cst72r374,cst72r1071,cst72r215,cst72r776,cst72r114,cst72r251,cst72r643,cst72r377,cst72r717,cst72r943,cst72r167,cst72r1072,cst72r67,cst72r945,cst72r514,cst72r1073,cst72r538],[939,-156,728,458,694,1383,2766,1066,888,1465,2930,11145,5,39561,5,1044,1610,5610,694,14128]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r222,cst72r721,cst72r722,cst72r343,cst72r946,cst72r947,cst72r560,cst72r948,cst72r67,cst72r256,cst72r69,cst72r949,cst72r238,cst72r1070,cst72r258],[1146,-650,586,1067,1254,4080,586,1448,539,2229,1,48565,1,2098,3088,961,-264,8160,1067,2508]⟩,⟨[cst72r42,cst72r62,cst72r63,cst72r173,cst72r221,cst72r951,cst72r224,cst72r952,cst72r953,cst72r954,cst72r955,cst72r226,cst72r956,cst72r67,cst72r538,cst72r369,cst72r52,cst72r957,cst72r257,cst72r258],[58,-106,314,251,30,314,88,136,272,2229,1,5045,1,194,912,258,141,8,251,60]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r273,cst72r596,cst72r722,cst72r25,cst72r946,cst72r959,cst72r960,cst72r751,cst72r233,cst72r961,cst72r562,cst72r155,cst72r1069,cst72r226,cst72r962],[6958,-884,-4839,3074,5401,10802,332,-6886,6002,220352,19,19,16950,2285,-5016,356002,1158,3074,33056,9678]⟩,⟨[cst72r42,cst72r124,cst72r349,cst72r364,cst72r365,cst72r47,cst72r366,cst72r1074,cst72r376,cst72r377,cst72r1075,cst72r1076,cst72r369,cst72r292,cst72r1077,cst72r1047,cst72r115,cst72r1078,cst72r25],[3930,1109,1554,610,1000,36,205,2051,264,1056,11145,5,17705,392,5,264,469,-264,6403]⟩,⟨[cst72r42,cst72r124,cst72r348,cst72r197,cst72r198,cst72r68,cst72r554,cst72r376,cst72r377,cst72r388,cst72r1079,cst72r981,cst72r93,cst72r292,cst72r1080,cst72r148,cst72r1081,cst72r3,cst72r1082],[1781,3327,792,1830,3000,108,5156,792,3168,806,33435,15,198427,1176,15,5948,-792,4662,5347]⟩,⟨[cst72r42,cst72r107,cst72r150,cst72r357,cst72r152,cst72r153,cst72r154,cst72r618,cst72r870,cst72r953,cst72r1083,cst72r1084,cst72r170,cst72r1085,cst72r361,cst72r158,cst72r1086,cst72r113,cst72r629],[1385,265,1305,1255,610,1000,36,136,264,1056,11145,5,15497,5,795,400,-264,770,991]⟩]
private theorem cst72k20:FQ.allOk 19 cst72c20=true:=by decide +kernel
@[reducible] private noncomputable def cst72c21:List FQ.C:=[⟨[cst72r42,cst72r124,cst72r348,cst72r1087,cst72r1088,cst72r268,cst72r1089,cst72r1090,cst72r327,cst72r1091,cst72r264,cst72r514,cst72r1092,cst72r976,cst72r1093,cst72r1094,cst72r3,cst72r1095,cst72r1096,cst72r1097],[277,261,198,53,53,122,200,-251,-80,159,1004,138,251,12490,1,1,154,13,20522,-251]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r904,cst72r25,cst72r162,cst72r689,cst72r148,cst72r327,cst72r716,cst72r644,cst72r662,cst72r1098,cst72r1099,cst72r984,cst72r1100,cst72r308,cst72r908,cst72r1101],[171,58,-106,314,251,80,319,353,238,71,-1600,106,13,264,2229,1,2229,1,119,238,-13]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r904,cst72r25,cst72r162,cst72r689,cst72r148,cst72r327,cst72r716,cst72r644,cst72r662,cst72r1098,cst72r1099,cst72r984,cst72r1100,cst72r308,cst72r908,cst72r1102],[171,58,-106,314,251,80,319,353,238,71,-1600,106,13,264,2229,1,2229,1,119,238,13]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r842,cst72r722,cst72r25,cst72r958,cst72r1103,cst72r1104,cst72r1105,cst72r1106,cst72r560,cst72r1107,cst72r155,cst72r52,cst72r1108,cst72r256,cst72r962,cst72r751],[8183,-1768,-3945,6148,10802,10802,-2306,538,-6148,5733,11466,84702,38,10910,38,2316,12629,1434,25616,7890,33900]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r64,cst72r77,cst72r168,cst72r25,cst72r169,cst72r377,cst72r946,cst72r1083,cst72r1109,cst72r1110,cst72r158,cst72r233,cst72r142,cst72r1111,cst72r1112,cst72r81,cst72r335,cst72r54],[32821,3278,15065,-31939,30130,-4458,7736,-971,37504,37504,142656,64,64,971,16412,40309,75008,20608,138640,63878,79349]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r547,cst72r168,cst72r1113,cst72r548,cst72r203,cst72r953,cst72r1114,cst72r1115,cst72r1116,cst72r68,cst72r67,cst72r1117,cst72r895,cst72r499,cst72r335,cst72r1118,cst72r1119],[2438,1044,973,644,7460,2396,-6334,4364,4892,22348,2,2,997,2052,4364,8916,238720,8352,44696,3352]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r268,cst72r758,cst72r494,cst72r495,cst72r870,cst72r1120,cst72r976,cst72r937,cst72r1121,cst72r154,cst72r308,cst72r1122,cst72r1123,cst72r1124,cst72r984,cst72r254],[2134,1428,-1484,3352,2351,3220,3484,-568,-506,2640,10560,18176,10,10,795,3556,11872,21120,-2640,8228,2556]⟩,⟨[cst72r42,cst72r131,cst72r281,cst72r108,cst72r152,cst72r153,cst72r154,cst72r618,cst72r1125,cst72r1126,cst72r644,cst72r1104,cst72r1127,cst72r1128,cst72r1129,cst72r67,cst72r158,cst72r1130,cst72r37,cst72r1131],[34550,20295,13860,23490,10980,18000,8068,-3912,-22078,3710,4752,19008,125184,90,90,6535,840,-4752,46980,150852]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r64,cst72r1132,cst72r251,cst72r25,cst72r1133,cst72r1134,cst72r1135,cst72r644,cst72r1104,cst72r1136,cst72r1137,cst72r1138,cst72r1139,cst72r61,cst72r1140,cst72r1141,cst72r1142],[415,5220,4865,4435,3220,-4438,9130,11980,-4337,2355,528,2112,142016,10,10,8870,22073,-528,239452,41760]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r173,cst72r287,cst72r268,cst72r990,cst72r251,cst72r25,cst72r991,cst72r992,cst72r162,cst72r870,cst72r1120,cst72r976,cst72r993,cst72r1143,cst72r1123,cst72r1144,cst72r1145,cst72r1146],[2911,106,1774,2075,1290,960,1294,-1924,182,-227,318,1004,1848,7392,61568,7,7,14784,-1848,91930,848]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r374,cst72r635,cst72r637,cst72r638,cst72r47,cst72r224,cst72r25,cst72r953,cst72r1114,cst72r1147,cst72r1106,cst72r1148,cst72r81,cst72r1149,cst72r1118,cst72r1150,cst72r1141,cst72r1151],[2414,184,-1573,830,691,550,416,1385,-1266,1450,792,792,40512,3,3,1382,3146,1584,3074,67650,1472]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r533,cst72r534,cst72r757,cst72r758,cst72r114,cst72r536,cst72r537,cst72r953,cst72r1114,cst72r1152,cst72r1153,cst72r308,cst72r1154,cst72r1155,cst72r1118,cst72r1156,cst72r895,cst72r229],[1067,714,-742,1573,1676,1610,132,1652,1036,-1573,1320,1320,5,5,1778,5936,6498,2640,4839,22290,33152]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r114,cst72r536,cst72r732,cst72r644,cst72r1104,cst72r1152,cst72r1157,cst72r308,cst72r1154,cst72r737,cst72r1158,cst72r895,cst72r229],[1067,714,-742,1676,1573,1590,1610,132,1388,772,-1309,264,1056,5,5,1778,5936,3180,-264,22290,24704]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r768,cst72r533,cst72r209,cst72r168,cst72r25,cst72r769,cst72r770,cst72r376,cst72r870,cst72r953,cst72r1083,cst72r1159,cst72r1160,cst72r1161,cst72r1162,cst72r99,cst72r1163,cst72r1145],[11345,9000,7245,3760,12415,14490,-13956,20580,-10039,4355,8966,2376,9504,446592,45,45,72000,32350,24930,-2376,692574]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r114,cst72r536,cst72r732,cst72r644,cst72r1104,cst72r1152,cst72r1157,cst72r308,cst72r1164,cst72r790,cst72r1158,cst72r895,cst72r229],[1067,714,-742,1676,1573,1590,1610,132,1388,772,-1309,264,1056,5,5,1778,5936,3180,-264,22290,24704]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r64,cst72r1132,cst72r251,cst72r25,cst72r1134,cst72r1135,cst72r66,cst72r870,cst72r953,cst72r976,cst72r1109,cst72r1165,cst72r1166,cst72r1167,cst72r1168,cst72r1169,cst72r1145],[415,5220,4865,4435,3220,-4438,9130,-4337,2355,10093,528,2112,142016,10,10,41760,11980,8870,-528,239452]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r114,cst72r536,cst72r732,cst72r644,cst72r1104,cst72r1152,cst72r1157,cst72r308,cst72r1170,cst72r1171,cst72r1158,cst72r895,cst72r229],[1067,714,-742,1676,1573,1590,1610,132,1388,772,-1309,264,1056,5,5,1778,5936,3180,-264,22290,24704]⟩,⟨[cst72r42,cst72r62,cst72r659,cst72r660,cst72r209,cst72r794,cst72r224,cst72r25,cst72r225,cst72r795,cst72r538,cst72r644,cst72r1104,cst72r1147,cst72r1172,cst72r1173,cst72r1174,cst72r129,cst72r1175,cst72r1176,cst72r1141],[58760,52970,62680,33545,67090,6970,-80624,121450,-50536,24195,55894,12144,48576,2579968,230,230,423760,141360,192450,-12144,4134596]⟩,⟨[cst72r82,cst72r83,cst72r533,cst72r1177,cst72r209,cst72r1178,cst72r3,cst72r1179,cst72r1180,cst72r376,cst72r870,cst72r953,cst72r1083,cst72r1181,cst72r1182,cst72r1183,cst72r1184,cst72r56,cst72r52,cst72r1185,cst72r1145],[9000,3485,12415,3760,14490,-13956,20580,-10039,4355,8966,2376,9504,446592,45,45,32350,72000,24930,11345,-2376,692574]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r731,cst72r757,cst72r758,cst72r114,cst72r536,cst72r732,cst72r644,cst72r1104,cst72r1152,cst72r1157,cst72r308,cst72r1186,cst72r1158,cst72r895,cst72r229,cst72r1187],[1067,714,-742,1676,1573,1590,1610,132,1388,772,-1309,264,1056,5,5,1778,3180,-264,22290,24704,5936]⟩,⟨[cst72r42,cst72r124,cst72r348,cst72r1188,cst72r349,cst72r152,cst72r153,cst72r154,cst72r618,cst72r1189,cst72r1190,cst72r644,cst72r1104,cst72r1127,cst72r1128,cst72r1191,cst72r158,cst72r1192,cst72r52,cst72r1131],[17275,11745,13415,1325,6930,5490,9000,4034,-1956,-11039,1855,2376,9504,62592,45,45,420,-2376,2650,75426]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r635,cst72r250,cst72r251,cst72r25,cst72r377,cst72r946,cst72r976,cst72r1193,cst72r1194,cst72r561,cst72r61,cst72r1111,cst72r69,cst72r563,cst72r1195,cst72r254,cst72r238,cst72r741],[1584,1474,-928,46,92,-300,1774,1758,1758,9600,3,3,1935,3410,3516,5654,1856,966,92,4064,5826]⟩,⟨[cst72r82,cst72r457,cst72r458,cst72r587,cst72r1196,cst72r176,cst72r328,cst72r583,cst72r717,cst72r1197,cst72r167,cst72r1198,cst72r1095,cst72r87,cst72r590,cst72r142,cst72r1199,cst72r1200,cst72r253,cst72r254,cst72r1201],[-902,1513,481,973,1946,2874,247,-1172,4458,2,96426,2,1537,3776,3026,1977,2344,644,12368,1946,1537]⟩,⟨[cst72r82,cst72r457,cst72r458,cst72r587,cst72r588,cst72r1056,cst72r3,cst72r1202,cst72r1065,cst72r953,cst72r1147,cst72r1203,cst72r1204,cst72r590,cst72r61,cst72r1205,cst72r69,cst72r1206,cst72r253,cst72r254,cst72r966],[184,362,351,691,691,-991,1175,1935,2803,3870,31712,3,3,724,479,5606,3074,275,728,1382,50050]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r374,cst72r635,cst72r637,cst72r47,cst72r251,cst72r25,cst72r377,cst72r946,cst72r976,cst72r1207,cst72r1208,cst72r847,cst72r1209,cst72r129,cst72r729,cst72r254,cst72r1131,cst72r741],[2414,184,-1573,830,691,1382,553,-1682,1866,376,376,53824,3,3,3146,752,3074,-416,1382,4800,94274]⟩,⟨[cst72r42,cst72r62,cst72r287,cst72r533,cst72r1210,cst72r209,cst72r794,cst72r224,cst72r25,cst72r538,cst72r1211,cst72r1212,cst72r954,cst72r1213,cst72r1214,cst72r1215,cst72r1216,cst72r61,cst72r319,cst72r1217,cst72r741],[3277,-884,1158,3074,5401,10802,332,-6886,6002,7124,4839,9678,220352,19,19,19356,-5016,16950,33056,3074,356002]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r273,cst72r1018,cst72r722,cst72r25,cst72r1103,cst72r1104,cst72r1105,cst72r1218,cst72r1219,cst72r751,cst72r52,cst72r1220,cst72r966,cst72r155,cst72r1069,cst72r962],[4892,-884,-2773,3074,5401,3202,3800,-2754,1870,2066,4132,88128,19,19,16950,3913,-884,91554,1158,3074,5546]⟩]
private theorem cst72k21:FQ.allOk 20 cst72c21=true:=by decide +kernel
@[reducible] private noncomputable def cst72c22:List FQ.C:=[⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r313,cst72r25,cst72r170,cst72r256,cst72r1221,cst72r203,cst72r733,cst72r1222,cst72r1047,cst72r1223,cst72r1224,cst72r154,cst72r1075,cst72r369,cst72r1225,cst72r308,cst72r1226],[2134,1428,-1484,3352,2351,2072,4630,1000,5546,1000,74,8000,10,9944,3146,2640,795,22290,88594,10,6702,3146]⟩,⟨[cst72r7,cst72r1227,cst72r1053,cst72r1228,cst72r209,cst72r1229,cst72r327,cst72r1230,cst72r1231,cst72r1232,cst72r264,cst72r1104,cst72r1233,cst72r1234,cst72r1235,cst72r1236,cst72r1237,cst72r233,cst72r1238,cst72r1239,cst72r1240],[15637,2310,2706,3915,1830,3000,20794,15995,-23500,4969,20794,24754,107930,15,15,20794,66870,13242,31274,215860,23519]⟩,⟨[cst72r42,cst72r1241,cst72r1242,cst72r152,cst72r153,cst72r618,cst72r1243,cst72r1244,cst72r1126,cst72r644,cst72r1245,cst72r1127,cst72r1128,cst72r1246,cst72r308,cst72r158,cst72r61,cst72r1247,cst72r9,cst72r1248,cst72r1141],[10345,8118,11745,5490,9000,-11460,6930,-1535,1855,11880,47520,366720,45,45,5297,420,12400,-11880,39726,95040,532830]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r533,cst72r534,cst72r757,cst72r536,cst72r537,cst72r1249,cst72r644,cst72r1245,cst72r1147,cst72r1152,cst72r1250,cst72r74,cst72r308,cst72r93,cst72r1122,cst72r1251,cst72r61,cst72r1248,cst72r1141],[3245,1350,-1830,1974,4830,4830,-1380,-715,110,3960,15840,44160,15,15,2701,4410,820,14640,-3960,13608,31680,21450]⟩,⟨[cst72r42,cst72r62,cst72r287,cst72r533,cst72r1210,cst72r209,cst72r168,cst72r25,cst72r769,cst72r770,cst72r376,cst72r870,cst72r1120,cst72r1083,cst72r1159,cst72r1252,cst72r74,cst72r1253,cst72r1254,cst72r61,cst72r1123,cst72r1145],[36275,9000,24930,11718,7245,14490,-23460,20580,-535,4355,18470,11880,47520,750720,45,45,697,72000,-11880,37926,95040,1300830]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r374,cst72r595,cst72r635,cst72r273,cst72r1255,cst72r1256,cst72r246,cst72r870,cst72r1120,cst72r1207,cst72r1257,cst72r115,cst72r67,cst72r1258,cst72r1259,cst72r254,cst72r1260,cst72r1123,cst72r881],[5575,3000,11730,8310,3906,2415,4830,-6695,2755,15280,3960,15840,15,15,6749,960,-3960,24000,12642,23460,31680,66870]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r273,cst72r1018,cst72r47,cst72r722,cst72r25,cst72r1064,cst72r958,cst72r1104,cst72r1233,cst72r1261,cst72r1262,cst72r1263,cst72r1264,cst72r1239,cst72r69,cst72r1265,cst72r1223],[6958,-884,-4839,3074,5401,1434,4684,6589,-1870,986,1158,-3074,5016,5016,59840,19,19,7072,10032,16950,9678,34978]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r840,cst72r652,cst72r637,cst72r638,cst72r47,cst72r224,cst72r25,cst72r1266,cst72r1267,cst72r1092,cst72r917,cst72r1268,cst72r1269,cst72r1270,cst72r1151,cst72r1271,cst72r69,cst72r1265,cst72r1223],[7920,920,-7865,15370,3455,2750,2080,1983,-7122,7250,4150,792,792,3168,227904,15,15,7360,-792,37650,15730,388938]⟩,⟨[cst72r42,cst72r43,cst72r1272,cst72r1273,cst72r1274,cst72r209,cst72r1275,cst72r1276,cst72r295,cst72r389,cst72r1277,cst72r1092,cst72r917,cst72r1268,cst72r1278,cst72r1279,cst72r1280,cst72r285,cst72r1281,cst72r1223,cst72r1282],[2180,-1855,2210,460,1305,610,1000,-1454,1190,770,-196,264,1056,46528,5,5,-264,7950,3710,70766,1121]⟩,⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r779,cst72r222,cst72r1283,cst72r74,cst72r970,cst72r1284,cst72r1092,cst72r917,cst72r1285,cst72r1286,cst72r308,cst72r1287,cst72r1237,cst72r1288,cst72r170,cst72r230,cst72r1289],[1265,450,-610,1610,1375,-330,600,1610,1586,376,-1111,264,1056,5,5,1250,-264,22290,12032,1200,4880,660]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r653,cst72r224,cst72r25,cst72r1290,cst72r1003,cst72r1004,cst72r1104,cst72r1233,cst72r1268,cst72r1291,cst72r1292,cst72r1150,cst72r1293,cst72r233,cst72r1239,cst72r1294,cst72r1223],[3470,13050,6709,9730,8050,-12694,25744,29950,-9730,5401,6600,6600,406208,25,25,19460,104400,50457,13200,13418,700966]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r64,cst72r849,cst72r1295,cst72r273,cst72r1022,cst72r154,cst72r722,cst72r1296,cst72r1104,cst72r1233,cst72r1261,cst72r1297,cst72r1298,cst72r67,cst72r1299,cst72r1300,cst72r1239,cst72r1301,cst72r1237],[2851,-534,1537,-1633,164,2355,442,2134,3181,-302,-1537,2112,2112,9664,8,8,232,4272,4710,4224,3266,16336]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r64,cst72r849,cst72r1295,cst72r273,cst72r1022,cst72r722,cst72r1296,cst72r1092,cst72r917,cst72r1261,cst72r1297,cst72r1302,cst72r67,cst72r1299,cst72r1300,cst72r1303,cst72r142,cst72r1304,cst72r1223],[14255,-2670,7685,-8165,820,11775,2210,10670,-3622,-5573,2112,8448,115904,40,40,1160,21360,23550,16330,13793,-2112,53488]⟩,⟨[cst72r42,cst72r62,cst72r298,cst72r533,cst72r1210,cst72r209,cst72r168,cst72r25,cst72r769,cst72r770,cst72r203,cst72r953,cst72r1114,cst72r1127,cst72r1305,cst72r1306,cst72r1307,cst72r1308,cst72r99,cst72r1118,cst72r1163,cst72r1141],[2269,1800,697,2483,752,2898,-998,4116,-3801,871,1318,3694,8966,31936,9,9,6470,14400,4986,17932,1318,23750]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r273,cst72r1018,cst72r722,cst72r25,cst72r958,cst72r1309,cst72r1092,cst72r917,cst72r1261,cst72r1262,cst72r1310,cst72r1311,cst72r1312,cst72r155,cst72r1313,cst72r1314,cst72r1223],[162260,63610,-55894,122860,109135,129490,44390,-145548,180646,-94348,33719,28512,114048,4657536,540,540,463990,508880,210380,111788,-28512,6907752]⟩]
private theorem cst72k22:FQ.allOk 21 cst72c22=true:=by decide +kernel
@[reducible] private noncomputable def cst72c23:List FQ.C:=[⟨[cst72r42,cst72r87,cst72r302,cst72r303,cst72r173,cst72r779,cst72r222,cst72r1283,cst72r74,cst72r970,cst72r1284,cst72r1092,cst72r1315,cst72r1261,cst72r1285,cst72r1316,cst72r308,cst72r1317,cst72r1318,cst72r1319,cst72r1320,cst72r170,cst72r1223],[253,90,-122,322,275,-66,120,322,106,-136,-11,264,1056,4352,1,1,250,976,132,2112,-264,240,4246]⟩,⟨[cst72r42,cst72r62,cst72r546,cst72r64,cst72r849,cst72r1295,cst72r273,cst72r1022,cst72r154,cst72r722,cst72r1296,cst72r1092,cst72r1315,cst72r1261,cst72r1297,cst72r1321,cst72r67,cst72r1299,cst72r1300,cst72r1303,cst72r1319,cst72r1322,cst72r1223],[2851,-534,1537,-1633,164,2355,442,2134,1069,-2414,575,2112,8448,77248,8,8,232,4272,4710,3266,16896,-2112,118832]⟩,⟨[cst72r42,cst72r62,cst72r242,cst72r243,cst72r841,cst72r273,cst72r1018,cst72r47,cst72r722,cst72r25,cst72r958,cst72r1092,cst72r1315,cst72r1261,cst72r1262,cst72r1323,cst72r1324,cst72r1325,cst72r155,cst72r1326,cst72r1319,cst72r1327,cst72r1223],[6958,-884,-4839,3074,5401,1434,4684,2731,-6886,986,1942,5016,20064,220352,19,19,7072,16950,1158,9678,40128,-5016,356002]⟩]
private theorem cst72k23:FQ.allOk 22 cst72c23=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i b v k r e w g a z u n D c d χ : ℤ}

private theorem costCaseA (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl:-(k-r+w)≤D ∨ k-r+w≤D) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sm0:=mid.small g0
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a6 : -i ≤ k := ki
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a14 : 2*c ≤ k+i := by clear * - ck;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e ≤ r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a21 : 3*c-2*(c/2) ≤ k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a24 : 3*c+c-2*(c/2)-e ≤ r := by clear * - er cr en eu;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : g = 0 := g0
 have a32 : w ≤ r+i := wi
 have a34 : v = 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn iv ii;omega
 have a36 : -(k-r+w) ≤ D ∨ k-r+w ≤ D := by clear * - zl;omega
 have a37 : 0 ≤ k+w+i := by clear * - zero ki ii;omega
 have a38 : 0 ≤ xx := by clear * - xn;omega
 have a39 : 2*xx ≤ r+i := xu
 have a41 : y0 ≤ 1 := yu
 have a43 : -xx-1 ≤ χ := xl
 have a48 : 0 ≤ χ ∨ 2 ≤ r+i := by clear * - xe xl xu;omega
 have a49 : 0 ≤ χ ∨ 1 ≤ xx := by clear * - xe xl;omega
 have a50 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a51 : 2*(((g-z)/32)/2) ≤ ((g-z)/32) := by clear * - gd;omega
 have a52 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a53 : 4458*(((g-z)/32)/2)-4458*((g-z)/32)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay gd zd g0;omega
 have a54 : 0 ≤ d+200*(e+u-8*((e+u)/8)) := by clear * - pay gd zd g0 zn;omega
 have a55 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 have y1 : ((e+u)/8) ≤ -1 ∨ 0 ≤ ((e+u)/8) := by clear * - cn;omega
 rcases y1 with b1x0y0|b1x1y0
 ·rcases a50 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exact False.elim (FQ.f17 cst72k15 0 a0 a10 a11 a13 a14 a2 a25 a29 a3 a31 a41 a43 a5 a54 a55 a8 b1x0y0 b2x0y0)
  ·rcases a15 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f15 cst72k13 0 a0 a11 a14 a2 a29 a3 a31 a39 a43 a5 a54 a55 a8 b1x0y0 b2x1y0 b3x0y0)
   ·exact False.elim (FQ.f15 cst72k13 1 a0 a10 a11 a14 a25 a29 a31 a39 a4 a43 a54 a55 a8 b1x0y0 b2x1y0 b3x1y0)
  ·exact False.elim (FQ.f17 cst72k15 1 a0 a10 a11 a12 a13 a2 a25 a29 a31 a37 a4 a41 a43 a54 a55 a8 b1x0y0 b2x2y1)
 ·rcases a34 with b2x0y0|⟨b2x1y0,b2x1y1⟩
  ·rcases a48 with b3x0y0|b3x1y0
   ·have y4 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f16 cst72k14 0 a0 a10 a11 a12 a14 a27 a3 a30 a31 a5 a52 a54 a55 b2x0y0 b3x0y0 b4x0y0 b5x0y0)
     ·have y6 : (((g-z)/32)/2) ≤ -2 ∨ -1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·exact False.elim (FQ.f15 cst72k13 2 a0 a10 a12 a14 a25 a27 a3 a31 a52 a53 a55 a6 b2x0y0 b3x0y0 b6x0y0)
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exact False.elim (FQ.f16 cst72k14 1 a0 a10 a11 a12 a17 a25 a30 a31 a4 a53 a55 a8 b2x0y0 b3x0y0 b5x1y0 b6x1y0 b7x0y1)
       ·exact False.elim (FQ.f16 cst72k14 2 a0 a10 a11 a12 a17 a25 a30 a31 a4 a53 a55 a8 b2x0y0 b3x0y0 b5x1y0 b6x1y0 b7x1y0)
       ·exact False.elim (FQ.f20 cst72k21 0 a0 a12 a13 a20 a23 a25 a27 a30 a31 a32 a38 a4 a41 a52 a53 a55 b2x0y0 b3x0y0 b4x0y0 b7x2y0)
    ·have y5 : d ≤ -1 ∨ 0 ≤ d := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·rcases a36 with b7x0y0|b7x1y0
       ·have y8 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f18 cst72k17 0 a0 a11 a16 a24 a30 a31 a32 a51 a53 a55 b1x1y0 b2x0y0 b3x0y0 b4x1y0 b6x0y0 b7x0y0 b8x0y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k17 1 a0 a11 a16 a22 a24 a25 a27 a30 a31 a53 a55 a8 b1x1y0 b2x0y0 b3x0y0 b4x1y0 b6x0y0 b8x0y0 b9x1y0)
        ·have y9 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f17 cst72k15 2 a0 a11 a17 a21 a22 a23 a25 a27 a30 a31 a53 a55 a8 b2x0y0 b3x0y0 b4x1y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f17 cst72k15 3 a0 a10 a11 a17 a22 a23 a25 a27 a30 a31 a53 a55 a8 b2x0y0 b3x0y0 b4x1y0 b8x1y0 b9x1y0)
       ·exact False.elim (FQ.f17 cst72k15 4 a0 a10 a11 a17 a21 a22 a23 a30 a31 a51 a53 a55 b1x1y0 b2x0y0 b3x0y0 b4x1y0 b5x0y0 b7x1y0)
      ·exact False.elim (FQ.f17 cst72k15 5 a0 a10 a11 a12 a23 a25 a27 a3 a30 a31 a53 a55 a8 b1x1y0 b2x0y0 b3x0y0 b4x1y0 b6x1y0)
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·rcases a36 with b7x0y0|b7x1y0
       ·have y8 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f12 cst72k10 0 a0 a10 a22 a24 a31 a32 a55 b2x0y0 b3x0y0 b5x1y0 b6x0y0 b7x0y0 b8x0y0)
        ·have y9 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f15 cst72k13 3 a0 a11 a17 a21 a22 a23 a25 a27 a31 a55 a8 b2x0y0 b3x0y0 b5x1y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f17 cst72k15 6 a0 a10 a11 a12 a19 a26 a30 a31 a32 a4 a51 a55 b2x0y0 b3x0y0 b4x1y0 b5x1y0 b6x0y0 b9x1y0)
       ·exact False.elim (FQ.f12 cst72k10 1 a0 a14 a21 a23 a3 a31 a37 a55 b2x0y0 b3x0y0 b5x1y0 b6x0y0 b7x1y0)
      ·exact False.elim (FQ.f12 cst72k10 2 a0 a12 a14 a21 a23 a25 a3 a31 a55 b2x0y0 b3x0y0 b5x1y0 b6x1y0)
   ·rcases a50 with ⟨b4x0y0,b4x0y1⟩|⟨b4x1y0,b4x1y1⟩|⟨b4x2y0,b4x2y1⟩
    ·rcases a49 with b5x0y0|b5x1y0
     ·have y6 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f15 cst72k13 4 a0 a11 a21 a22 a24 a25 a27 a31 a54 a55 a8 b2x0y0 b3x1y0 b5x0y0 b6x0y0 b7x0y0)
       ·exact False.elim (FQ.f14 cst72k12 0 a0 a10 a12 a14 a18 a25 a27 a3 a31 a54 a55 b2x0y0 b5x0y0 b7x1y0)
      ·exact False.elim (FQ.f14 cst72k12 1 a0 a10 a11 a12 a14 a25 a31 a4 a5 a54 a55 a8 b2x0y0 b4x0y1 b6x1y0)
     ·exact False.elim (FQ.f18 cst72k17 2 a0 a11 a12 a20 a23 a25 a27 a3 a31 a39 a41 a54 a55 a7 a8 b2x0y0 b4x0y0 b4x0y1 b5x1y0)
    ·have y5 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f16 cst72k14 3 a0 a10 a11 a14 a25 a27 a30 a31 a4 a5 a52 a54 a55 b1x1y0 b2x0y0 b4x1y0 b5x0y0)
     ·have y6 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f4 cst72k3 0 a16 a4 b3x1y0 b6x0y0 b8x0y0)
        ·rcases a36 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f18 cst72k17 3 a0 a11 a16 a22 a24 a25 a27 a3 a30 a31 a53 a55 a8 b2x0y0 b4x1y0 b5x1y0 b7x0y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k17 4 a0 a11 a16 a21 a22 a26 a30 a31 a4 a51 a53 a55 b1x1y0 b2x0y0 b4x1y0 b5x1y0 b7x0y0 b8x1y0 b9x1y0)
       ·exact False.elim (FQ.f17 cst72k15 7 a0 a10 a11 a12 a14 a23 a25 a30 a31 a4 a53 a55 a8 b1x1y0 b2x0y0 b4x1y0 b5x1y0 b7x1y0)
      ·exact False.elim (FQ.f17 cst72k15 8 a11 a17 a21 a22 a23 a25 a26 a30 a31 a4 a53 a55 a8 b1x1y0 b2x0y0 b4x1y0 b5x1y0 b6x1y0)
    ·have y5 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·rcases a49 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f15 cst72k13 5 a0 a11 a21 a22 a24 a25 a27 a31 a54 a55 a8 b2x0y0 b3x1y0 b5x0y0 b6x0y0 b7x0y0)
       ·exact False.elim (FQ.f14 cst72k12 0 a0 a10 a12 a14 a18 a25 a27 a3 a31 a54 a55 b2x0y0 b6x0y0 b7x1y0)
      ·exact False.elim (FQ.f17 cst72k15 9 a0 a1 a11 a12 a13 a27 a3 a31 a41 a5 a54 a55 a6 a7 a8 b4x2y0 b5x0y0 b6x1y0)
     ·exact False.elim (FQ.f18 cst72k17 5 a0 a11 a20 a22 a23 a25 a27 a3 a31 a32 a38 a41 a43 a5 a54 a55 b2x0y0 b4x2y0 b5x1y0)
  ·have y3 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·have y4 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·rcases a15 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f17 cst72k15 10 a0 a11 a14 a2 a27 a29 a3 a30 a31 a37 a39 a43 a52 a54 a55 b3x0y0 b4x0y0 b5x0y0)
     ·rcases a50 with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·exact False.elim (FQ.f19 cst72k19 0 a0 a10 a11 a13 a14 a27 a29 a3 a30 a31 a39 a41 a43 a52 a54 a55 b3x0y0 b4x0y0 b5x1y0 b6x0y0)
      ·exact False.elim (FQ.f17 cst72k15 11 a0 a10 a11 a14 a25 a27 a3 a30 a31 a39 a43 a52 a54 a55 b3x0y0 b4x0y0 b5x1y0 b6x1y0)
      ·exact False.elim (FQ.f19 cst72k19 1 a0 a10 a11 a13 a14 a27 a3 a30 a31 a39 a41 a43 a52 a54 a55 b2x1y1 b3x0y0 b4x0y0 b5x1y0 b6x2y1)
    ·have y5 : (((g-z)/32)/2) ≤ -2 ∨ -1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f16 cst72k14 4 a0 a10 a12 a14 a2 a25 a27 a3 a31 a39 a43 a52 a53 a55 b2x1y1 b5x0y0)
     ·rcases a15 with b6x0y0|b6x1y0
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exact False.elim (FQ.f16 cst72k14 5 a0 a11 a2 a25 a27 a30 a31 a4 a52 a53 a55 a6 b2x1y0 b3x0y0 b4x1y0 b6x0y0 b7x0y1)
       ·exact False.elim (FQ.f16 cst72k14 6 a0 a11 a2 a25 a27 a30 a31 a4 a52 a53 a55 a6 b2x1y0 b3x0y0 b4x1y0 b6x0y0 b7x1y0)
       ·exact False.elim (FQ.f19 cst72k19 2 a0 a12 a13 a2 a25 a27 a30 a31 a38 a4 a41 a52 a53 a55 b2x1y0 b2x1y1 b3x0y0 b6x0y0 b7x2y0)
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exact False.elim (FQ.f17 cst72k15 12 a0 a11 a21 a23 a25 a3 a30 a31 a52 a53 a55 a6 b2x1y0 b2x1y1 b3x0y0 b4x1y0 b6x1y0 b7x0y1)
       ·exact False.elim (FQ.f17 cst72k15 13 a0 a11 a21 a23 a25 a3 a30 a31 a52 a53 a55 a6 b2x1y0 b2x1y1 b3x0y0 b4x1y0 b6x1y0 b7x1y0)
       ·exact False.elim (FQ.f19 cst72k19 3 a0 a10 a11 a13 a14 a25 a27 a30 a31 a4 a41 a43 a53 a55 b2x1y0 b2x1y1 b4x1y0 b5x1y0 b6x1y0 b7x2y0)
   ·have y4 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·rcases a15 with b5x0y0|b5x1y0
     ·rcases a50 with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·rcases a49 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f16 cst72k14 7 a0 a11 a12 a2 a25 a27 a30 a31 a4 a53 a55 a8 b1x1y0 b2x1y0 b3x1y0 b5x0y0 b7x0y0)
       ·exact False.elim (FQ.f19 cst72k19 4 a0 a1 a11 a12 a27 a30 a31 a41 a53 a55 a7 a8 b2x1y0 b2x1y1 b3x1y0 b4x0y0 b5x0y0 b6x0y0 b6x0y1 b7x1y0)
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f3 cst72k2 0 a16 a4 b2x1y0 b7x0y0)
       ·exact False.elim (FQ.f17 cst72k15 14 a0 a11 a12 a16 a2 a25 a26 a30 a31 a4 a53 a55 a8 b1x1y0 b3x1y0 b5x0y0 b6x1y0 b7x1y0)
      ·rcases a49 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f16 cst72k14 7 a0 a11 a12 a2 a25 a27 a30 a31 a4 a53 a55 a8 b1x1y0 b2x1y0 b3x1y0 b5x0y0 b7x0y0)
       ·exact False.elim (FQ.f19 cst72k19 5 a0 a1 a11 a12 a25 a27 a3 a30 a31 a41 a53 a55 a7 a8 b2x1y0 b3x1y0 b4x0y0 b5x0y0 b6x2y0 b7x1y0)
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f3 cst72k2 0 a16 a4 b2x1y0 b7x0y0)
       ·rcases a36 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f19 cst72k19 6 a0 a11 a16 a21 a24 a27 a30 a31 a39 a43 a53 a55 a8 b1x1y0 b2x1y1 b3x1y0 b5x1y0 b6x0y0 b7x1y0 b8x0y0)
        ·exact False.elim (FQ.f19 cst72k19 7 a0 a11 a16 a21 a24 a27 a30 a31 a39 a43 a53 a55 a8 b1x1y0 b2x1y1 b3x1y0 b5x1y0 b6x0y0 b7x1y0 b8x1y0)
      ·exact False.elim (FQ.f18 cst72k17 6 a0 a10 a11 a23 a26 a30 a31 a39 a4 a43 a51 a53 a55 b1x1y0 b2x1y1 b3x1y0 b5x1y0 b6x1y0)
    ·exact False.elim (FQ.f17 cst72k15 15 a0 a10 a11 a2 a26 a30 a31 a39 a4 a43 a51 a53 a55 b2x1y0 b2x1y1 b3x1y0 b4x1y0)

private theorem costCaseT (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 obtain ⟨nr,pt⟩:=near un np gp
 have ndi:=nd un np gp
 have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n := by
  by_cases h:2*g+3*c≤r+i
  ·right;clear * - h np;omega
  by_cases hp:a+2*g≤w+r
  ·left;clear * - hp np;omega
  exact (strong gp (by omega) (by omega)).2.2

 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e ≤ r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a21 : 3*c-2*(c/2) ≤ k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a35 : u = 0 := un
 have a37 : g-D ≤ r+i := lg
 have a38 : 2*v ≤ r := by clear * - vr vn iv ii rn;omega
 have a39 : 1 ≤ n := by clear * - np;omega
 have a40 : e = 0 ∨ 1 ≤ e := by clear * - en;omega
 have a41 : n+e ≤ 8*((n+e)/8)+1 := by clear * - nr;omega
 have a42 : 8*((n+e)/8) ≤ n+e := by clear * - nr;omega
 have a43 : n-1 ≤ D := by clear * - ndi;omega
 have a47 : 0 ≤ D := by clear * - np ndi;omega
 have a49 : 8*((n+e)/8)-2*e ≤ D := by clear * - nr ndi en eu;omega
 have a50 : a+2*g-w-r ≤ n ∨ 2*g+3*c-r-i ≤ 2*n := ch
 have a52 : 4*c+2*g-w-r ≤ D+1 ∨ 2 ≤ r+i-3*c ∨ g ≤ D := by clear * - ch ndi ca gd;omega
 have a53 : ((e+u)/8) = 0 := by clear * - tw un en eu;omega
 have a58 : 2*(((n+e)/8)/2) ≤ ((n+e)/8) := by clear * - nr;omega
 have a59 : ((n+e)/8) ≤ 2*(((n+e)/8)/2)+1 := by clear * - nr;omega
 have a60 : 2229*(2*(((g-z)/32)/2)+2*((-((g-z)/32))+((g-z)/32)))+1600*(((n+e)/8)/2)-200*e ≤ d := by clear * - pt zz;omega
 have a61 : 0 ≤ xx := by clear * - xn;omega
 have a62 : 2*xx ≤ r+i := xu
 have a64 : y0 ≤ 1 := yu
 have a66 : -xx-1 ≤ χ := xl
 have a73 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a75 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a76 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a78 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a79 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 rcases a50 with b1x0y0|b1x1y0
 ·rcases a73 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exact False.elim (FQ.f20 cst72k21 1 a0 a1 a11 a12 a13 a31 a35 a4 a43 a47 a53 a62 a64 a66 a75 a76 a78 a79 a8 b1x0y0 b2x0y0)
  ·exact False.elim (FQ.f19 cst72k19 8 a0 a1 a11 a12 a13 a31 a35 a4 a43 a47 a53 a62 a66 a75 a76 a78 a79 a8 b1x0y0 b2x1y0)
  ·exact False.elim (FQ.f20 cst72k21 2 a0 a1 a11 a12 a13 a31 a35 a4 a43 a47 a53 a62 a64 a66 a75 a76 a78 a79 a8 b1x0y0 b2x2y1)
 ·rcases a73 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exact False.elim (FQ.f19 cst72k19 9 a0 a1 a11 a12 a13 a31 a35 a4 a47 a53 a61 a64 a66 a7 a75 a76 a78 a79 a8 b2x0y0)
  ·have y3 : (((n+e)/8)/2) ≤ 1 ∨ 2 ≤ (((n+e)/8)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f19 cst72k19 10 a0 a11 a12 a2 a3 a31 a32 a35 a41 a43 a59 a60 a62 a66 a75 a78 a79 b1x1y0 b2x1y0 b3x0y0)
   ·have y4 : ((g-z)/32) ≤ 1 ∨ 2 ≤ ((g-z)/32) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·rcases a15 with b5x0y0|b5x1y0
     ·rcases a52 with b6x0y0|b6x1y0|b6x2y0
      ·exact False.elim (FQ.f16 cst72k14 8 a0 a1 a11 a12 a30 a35 a4 a47 a60 a75 a78 a79 a8 a9 b2x1y0 b3x1y0 b6x0y0)
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : w ≤ 1 ∨ 2 ≤ w := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f17 cst72k15 16 a11 a16 a2 a30 a32 a35 a37 a4 a60 a75 a79 a9 b2x1y0 b3x1y0 b4x0y0 b6x1y0 b7x0y0 b8x0y0)
        ·exact False.elim (FQ.f10 cst72k8 0 a1 a11 a12 a16 a2 a35 a4 a8 a9 b7x0y0 b8x1y0)
       ·have y8 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f19 cst72k19 11 a0 a11 a12 a16 a30 a32 a35 a4 a42 a43 a58 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x0y0 b7x1y0 b8x0y0)
        ·have y9 : w ≤ 0 ∨ 1 ≤ w := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f19 cst72k19 12 a0 a11 a16 a2 a3 a30 a32 a35 a42 a43 a58 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x0y0 b7x1y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k17 7 a11 a12 a2 a30 a32 a35 a4 a42 a43 a58 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x0y0 b8x1y0 b9x1y0)
      ·exact False.elim (FQ.f16 cst72k14 9 a0 a1 a11 a12 a17 a30 a32 a35 a38 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x0y0 b6x2y0)
     ·rcases a40 with b6x0y0|b6x1y0
      ·exact False.elim (FQ.f18 cst72k17 8 a0 a10 a11 a22 a23 a30 a32 a35 a37 a49 a58 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x1y0 b6x0y0)
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : w ≤ 1 ∨ 2 ≤ w := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·rcases a52 with b9x0y0|b9x1y0|b9x2y0
         ·exact False.elim (FQ.f16 cst72k14 10 a0 a11 a30 a32 a35 a37 a4 a5 a60 a75 a78 a79 b2x1y0 b3x1y0 b5x1y0 b8x0y0 b9x0y0)
         ·exact False.elim (FQ.f17 cst72k15 17 a11 a16 a2 a30 a32 a35 a37 a4 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x1y0 b7x0y0 b8x0y0 b9x1y0)
         ·exact False.elim (FQ.f17 cst72k15 18 a0 a11 a17 a21 a22 a23 a30 a32 a35 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x1y0 b6x1y0 b9x2y0)
        ·exact False.elim (FQ.f10 cst72k8 0 a1 a11 a12 a16 a2 a35 a4 a8 a9 b7x0y0 b8x1y0)
       ·rcases a52 with b8x0y0|b8x1y0|b8x2y0
        ·exact False.elim (FQ.f16 cst72k14 8 a0 a1 a11 a12 a30 a35 a4 a47 a60 a75 a78 a79 a8 a9 b2x1y0 b3x1y0 b8x0y0)
        ·have y9 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·exact False.elim (FQ.f19 cst72k19 13 a0 a11 a16 a22 a30 a32 a35 a4 a49 a58 a60 a75 a79 b10x0y0 b2x1y0 b3x1y0 b4x0y0 b5x1y0 b7x1y0 b9x0y0)
          ·exact False.elim (FQ.f18 cst72k17 9 a0 a11 a21 a30 a35 a4 a43 a5 a60 a75 a79 a8 b10x1y0 b1x1y0 b2x1y0 b3x1y0 b4x0y0 b5x1y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k17 10 a0 a11 a12 a18 a30 a32 a35 a4 a43 a60 a75 a79 b1x1y0 b2x1y0 b3x1y0 b4x0y0 b5x1y0 b8x1y0 b9x1y0)
        ·exact False.elim (FQ.f18 cst72k17 11 a0 a11 a12 a16 a21 a23 a30 a32 a35 a60 a75 a79 b2x1y0 b3x1y0 b4x0y0 b5x1y0 b6x1y0 b7x1y0 b8x2y0)
    ·exact False.elim (FQ.f18 cst72k17 12 a0 a10 a11 a12 a2 a32 a35 a4 a41 a43 a5 a59 a60 a75 a79 b1x1y0 b2x1y0 b4x1y0)
  ·exact False.elim (FQ.f21 cst72k22 0 a0 a1 a11 a12 a13 a30 a35 a39 a4 a41 a47 a59 a60 a61 a64 a66 a7 a75 a78 a79 a8 b2x2y1)

private theorem costCaseL (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (wm:w=2*g+a-r) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a28 : 8*((e+u)/8) ≤ e+u := by clear * - tw;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i ≤ e := ni
 have a34 : v ≤ e := by clear * - ve vn iv ii en;omega
 have a35 : w = 2*g+a-r := wm
 have a36 : 5*w ≤ 4*g+4*r-2*e+5*i+2 := wp
 have a38 : 2*xx ≤ r+i := xu
 have a39 : 0 ≤ y0 := yn
 have a40 : y0 ≤ 1 := yu
 have a41 : χ = 2*(χ/2) := by clear * - xe;omega
 have a42 : -xx-1 ≤ χ := xl
 have a44 : 2*(xx/2) ≤ xx := by clear * - xn;omega
 have a45 : xx ≤ 2*(xx/2)+1 := by clear * - xn;omega
 have a46 : xx ≤ 0 ∨ g ≤ xx ∨ xx = 2*(xx/2) ∨ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a50 : D+u ≤ χ+g ∨ w+1 ≤ 2*g+a-r ∨ 2*g+a-r+1 ≤ w ∨ 64 ≤ g ∨ -2*e ≤ χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a51 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a53 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a54 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a56 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a57 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 rcases a51 with ⟨b1x0y0,b1x0y1⟩|⟨b1x1y0,b1x1y1⟩|⟨b1x2y0,b1x2y1⟩
 ·exact False.elim (FQ.f19 cst72k19 14 a0 a1 a11 a12 a13 a25 a27 a3 a31 a35 a40 a42 a53 a54 a56 a57 a7 a8 b1x0y0 b1x0y1)
 ·have y2 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - cn;omega
  rcases y2 with b2x0y0|b2x1y0
  ·have y3 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f13 cst72k11 0 a1 a11 a12 a16 a2 a29 a31 a35 a4 a7 a8 a9 b2x0y0 b3x0y0)
   ·have y4 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·have y6 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·exact False.elim (FQ.f19 cst72k19 15 a0 a11 a12 a19 a20 a29 a3 a30 a34 a35 a38 a42 a53 a54 a56 a57 a8 b1x1y0 b5x0y0 b6x0y0)
      ·have y7 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f18 cst72k17 13 a0 a1 a11 a12 a13 a25 a27 a3 a30 a35 a38 a42 a53 a54 a56 a57 a8 b1x1y0 b7x0y0)
       ·have y8 : ((r-e)/2) ≤ 23 ∨ 24 ≤ ((r-e)/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f19 cst72k19 16 a1 a11 a12 a13 a16 a18 a27 a30 a33 a35 a53 a54 a56 a57 a8 b1x1y0 b5x0y0 b6x1y0 b8x0y0 b9x0y0)
         ·have y10 : d ≤ -139 ∨ -138 ≤ d := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·exact False.elim (FQ.f19 cst72k19 17 a1 a11 a12 a13 a16 a18 a27 a30 a35 a53 a54 a56 a57 a8 b10x0y0 b1x1y0 b5x0y0 b6x1y0 b8x0y0 b9x1y0)
          ·have y11 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·exact False.elim (FQ.f18 cst72k17 14 a1 a11 a12 a13 a16 a18 a27 a30 a35 a4 a56 a57 a8 b10x1y0 b11x0y0 b1x1y0 b5x0y0 b6x1y0 b8x0y0)
           ·exact False.elim (FQ.f19 cst72k19 18 a1 a11 a12 a13 a16 a27 a30 a35 a38 a42 a53 a54 a56 a57 a8 b11x1y0 b1x1y0 b5x0y0 b8x0y0 b9x1y0)
        ·have y9 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·rcases a15 with b10x0y0|b10x1y0
          ·exact False.elim (FQ.f18 cst72k17 15 a0 a11 a12 a16 a2 a27 a3 a30 a32 a38 a42 a53 a54 a57 b10x0y0 b1x1y0 b4x0y0 b5x0y0 b8x1y0)
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·exact False.elim (FQ.f19 cst72k19 19 a0 a11 a16 a20 a22 a25 a26 a30 a32 a35 a53 a54 a57 b10x1y0 b11x0y0 b1x1y0 b4x0y0 b7x1y0 b8x1y0 b9x0y0)
           ·exact False.elim (FQ.f20 cst72k21 3 a0 a11 a16 a20 a22 a27 a30 a32 a35 a38 a42 a53 a54 a56 a57 b10x1y0 b11x1y0 b1x1y0 b5x0y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k17 16 a0 a1 a11 a12 a13 a18 a25 a27 a30 a35 a4 a53 a54 a56 a57 a8 b1x1y0 b7x1y0 b9x1y0)
     ·have y6 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((r-e)/2) ≤ 18 ∨ 19 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : w ≤ 32 ∨ 33 ≤ w := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·exact False.elim (FQ.f18 cst72k17 17 a0 a11 a16 a26 a30 a32 a35 a53 a54 a57 a7 b10x0y0 b11x0y0 b12x0y0 b1x1y0 b3x1y0 b5x1y0 b9x0y0)
            ·have y13 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·exact False.elim (FQ.f11 cst72k9 0 a1 a11 a12 a16 a29 a33 a8 a9 b11x0y0 b12x1y0 b13x0y0 b2x0y0)
             ·exact False.elim (FQ.f17 cst72k15 19 a0 a11 a12 a16 a25 a3 a30 a32 a53 a54 a57 b10x0y0 b12x1y0 b13x1y0 b1x1y0 b4x0y0 b5x1y0 b9x0y0)
           ·have y12 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : (xx/2) ≤ 7 ∨ 8 ≤ (xx/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·exact False.elim (FQ.f20 cst72k21 4 a0 a11 a12 a16 a29 a30 a32 a35 a42 a45 a53 a54 a57 a7 b10x0y0 b11x1y0 b13x0y0 b1x1y0 b2x0y0 b3x1y0 b9x0y0)
             ·rcases a46 with b14x0y0|b14x1y0|b14x2y0|b14x3y0
              ·exact False.elim (FQ.f18 cst72k17 18 a0 a11 a12 a16 a27 a30 a32 a42 a53 a54 a57 b10x0y0 b11x1y0 b14x0y0 b1x1y0 b2x0y0 b3x1y0 b4x0y0 b9x0y0)
              ·exact False.elim (FQ.f8 cst72k6 0 a16 a30 a38 a4 a56 a8 b12x0y0 b14x1y0 b7x0y0)
              ·have y15 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·exact False.elim (FQ.f4 cst72k3 1 a41 a42 b14x2y0 b15x0y0 b16x0y0)
                ·exact False.elim (FQ.f18 cst72k17 19 a0 a11 a12 a16 a27 a30 a32 a41 a53 a54 a57 b10x0y0 b11x1y0 b16x1y0 b1x1y0 b2x0y0 b3x1y0 b4x0y0 b9x0y0)
               ·exact False.elim (FQ.f18 cst72k17 20 a0 a11 a12 a25 a26 a30 a32 a38 a4 a44 a53 a54 a57 b10x0y0 b15x1y0 b1x1y0 b4x0y0 b5x1y0 b9x0y0)
              ·have y15 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·exact False.elim (FQ.f7 cst72k5 0 a16 a38 a4 a41 a42 b12x0y0 b15x0y0 b16x0y0)
                ·exact False.elim (FQ.f4 cst72k3 2 a41 a44 b13x1y0 b14x3y0 b16x1y0)
               ·exact False.elim (FQ.f17 cst72k15 20 a0 a11 a12 a16 a25 a26 a30 a32 a4 a53 a54 a57 b10x0y0 b15x1y0 b1x1y0 b4x0y0 b5x1y0 b9x0y0)
            ·exact False.elim (FQ.f17 cst72k15 21 a11 a12 a16 a25 a26 a30 a32 a4 a53 a54 a57 b10x0y0 b12x1y0 b1x1y0 b3x1y0 b4x0y0 b5x1y0 b9x0y0)
          ·have y11 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·exact False.elim (FQ.f17 cst72k15 22 a11 a12 a16 a2 a27 a30 a35 a4 a41 a56 a7 a8 a9 b10x1y0 b11x0y0 b12x0y0 b1x1y0 b2x0y0)
            ·have y13 : w ≤ 31 ∨ 32 ≤ w := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·exact False.elim (FQ.f19 cst72k19 20 a0 a11 a16 a2 a30 a35 a41 a53 a54 a56 a57 a7 a8 b12x1y0 b13x0y0 b1x1y0 b3x1y0 b5x1y0 b9x0y0)
             ·exact False.elim (FQ.f11 cst72k9 1 a11 a12 a16 a2 a29 a8 a9 b10x1y0 b11x0y0 b13x1y0 b2x0y0)
           ·exact False.elim (FQ.f17 cst72k15 23 a0 a11 a12 a16 a2 a25 a26 a30 a32 a4 a53 a54 a57 b11x1y0 b1x1y0 b4x0y0 b5x1y0 b9x0y0)
         ·exact False.elim (FQ.f19 cst72k19 21 a0 a1 a11 a16 a20 a22 a25 a27 a30 a35 a4 a53 a54 a57 a8 b1x1y0 b3x1y0 b5x1y0 b8x0y0 b9x1y0)
        ·exact False.elim (FQ.f15 cst72k13 6 a1 a11 a12 a13 a16 a18 a2 a29 a30 a35 a4 a56 a8 b2x0y0 b7x0y0 b8x1y0)
       ·rcases a15 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f17 cst72k15 24 a0 a11 a12 a16 a2 a25 a26 a30 a32 a4 a53 a54 a57 b1x1y0 b4x0y0 b5x1y0 b7x1y0 b8x0y0)
        ·have y9 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f18 cst72k17 21 a0 a11 a16 a22 a25 a26 a30 a32 a4 a53 a54 a57 b1x1y0 b4x0y0 b5x1y0 b6x0y0 b7x1y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k17 22 a0 a1 a11 a20 a22 a25 a27 a30 a35 a4 a53 a54 a56 a57 a8 b1x1y0 b5x1y0 b6x0y0 b9x1y0)
      ·exact False.elim (FQ.f18 cst72k17 23 a0 a1 a11 a12 a13 a18 a25 a27 a30 a35 a4 a53 a54 a56 a57 a8 b1x1y0 b5x1y0 b6x1y0)
    ·exact False.elim (FQ.f17 cst72k15 25 a0 a1 a11 a12 a13 a25 a27 a3 a35 a38 a42 a5 a54 a57 a7 a8 b1x1y0 b4x1y0)
  ·exact False.elim (FQ.f17 cst72k15 26 a0 a1 a11 a12 a13 a25 a27 a30 a35 a4 a53 a54 a56 a57 a7 a8 b1x1y0 b2x1y0)
 ·rcases a50 with b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0
  ·exact False.elim (FQ.f19 cst72k19 22 a0 a1 a11 a12 a13 a25 a27 a3 a30 a35 a40 a42 a53 a54 a56 a57 a7 a8 b1x2y0 b2x0y0)
  ·exact False.elim (FQ.f4 cst72k3 3 a35 b2x1y0)
  ·exact False.elim (FQ.f4 cst72k3 4 a35 b2x2y0)
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f4 cst72k3 5 a30 a32 a53 b2x3y0 b3x0y0)
   ·have y4 : ((g-z)/32) ≤ 2 ∨ 3 ≤ ((g-z)/32) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·exact False.elim (FQ.f19 cst72k19 23 a0 a12 a13 a2 a25 a27 a30 a34 a35 a36 a40 a42 a54 a57 a7 a8 b1x2y0 b3x1y0 b4x0y0)
    ·have y5 : ((e+u)/8) ≤ 15 ∨ 16 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f19 cst72k19 24 a0 a1 a11 a12 a13 a27 a29 a30 a34 a35 a40 a42 a54 a57 a7 a8 b1x2y0 b3x1y0 b4x1y0 b5x0y0)
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((r-e)/2) ≤ 32 ∨ 33 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : w ≤ 128 ∨ 129 ≤ w := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f20 cst72k21 5 a0 a11 a13 a26 a30 a34 a35 a39 a42 a45 a54 a57 a7 a8 b1x2y0 b3x1y0 b4x1y0 b5x1y0 b8x0y0 b9x0y0)
         ·exact False.elim (FQ.f21 cst72k22 1 a16 a2 a20 a22 a25 a27 a32 a33 a35 a36 a39 a42 a45 a54 a57 b1x2y0 b3x1y0 b6x0y0 b7x0y0 b8x0y0 b9x1y0)
        ·have y9 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·exact False.elim (FQ.f21 cst72k22 2 a0 a20 a22 a25 a27 a30 a34 a35 a36 a40 a44 a53 a54 a57 a7 a8 b10x0y0 b1x2y0 b6x0y0 b8x1y0 b9x0y0)
          ·have y11 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·exact False.elim (FQ.f21 cst72k22 3 a0 a1 a11 a20 a22 a27 a30 a35 a36 a40 a44 a53 a54 a57 a7 a8 b10x1y0 b11x0y0 b1x2y0 b6x0y0 b8x1y0 b9x0y0)
           ·exact False.elim (FQ.f21 cst72k22 4 a0 a11 a2 a20 a22 a25 a30 a32 a35 a36 a4 a40 a44 a53 a54 a57 a7 b11x1y0 b1x2y0 b6x0y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f21 cst72k22 5 a0 a11 a16 a2 a20 a22 a25 a35 a36 a4 a40 a44 a54 a57 a7 a8 b1x2y0 b5x1y0 b6x0y0 b7x0y0 b8x1y0 b9x1y0)
       ·have y8 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·exact False.elim (FQ.f21 cst72k22 6 a0 a11 a16 a20 a22 a25 a27 a3 a30 a32 a34 a35 a42 a45 a53 a54 a57 b10x0y0 b11x0y0 b6x0y0 b7x1y0 b8x0y0)
           ·exact False.elim (FQ.f20 cst72k21 6 a0 a1 a11 a12 a13 a25 a29 a30 a35 a40 a44 a53 a54 a57 a7 a8 b10x0y0 b11x1y0 b1x2y0 b3x1y0 b9x0y0)
          ·exact False.elim (FQ.f21 cst72k22 7 a0 a11 a16 a19 a22 a25 a27 a3 a30 a32 a34 a35 a40 a42 a53 a54 a57 b10x1y0 b1x2y0 b6x0y0 b7x1y0 b8x0y0)
         ·exact False.elim (FQ.f21 cst72k22 8 a0 a16 a19 a20 a22 a25 a27 a30 a32 a34 a35 a40 a42 a53 a54 a57 b1x2y0 b6x0y0 b7x1y0 b8x0y0 b9x1y0)
        ·exact False.elim (FQ.f20 cst72k21 7 a0 a13 a2 a22 a25 a27 a3 a30 a35 a36 a40 a42 a53 a54 a57 a7 a8 b1x2y0 b6x0y0 b8x1y0)
      ·have y7 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : ((r-e)/2) ≤ 34 ∨ 35 ≤ ((r-e)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f15 cst72k13 7 a1 a11 a12 a13 a16 a18 a2 a29 a30 a35 a4 a8 b4x1y0 b6x1y0 b8x0y0 b9x0y0)
         ·exact False.elim (FQ.f21 cst72k22 9 a0 a1 a11 a12 a13 a16 a18 a27 a3 a30 a35 a40 a42 a54 a57 a8 b1x2y0 b3x1y0 b4x1y0 b6x1y0 b8x0y0 b9x1y0)
        ·have y9 : ((e+u)/8) ≤ 20 ∨ 21 ≤ ((e+u)/8) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : (c/2) ≤ 8 ∨ 9 ≤ (c/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : ((e+u)/8) ≤ 19 ∨ 20 ≤ ((e+u)/8) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : (c/2) ≤ 6 ∨ 7 ≤ (c/2) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : ((e+u)/8) ≤ 18 ∨ 19 ≤ ((e+u)/8) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : (c/2) ≤ 4 ∨ 5 ≤ (c/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : ((e+u)/8) ≤ 17 ∨ 18 ≤ ((e+u)/8) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : ((r-e)/2) ≤ 36 ∨ 37 ≤ ((r-e)/2) := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·exact False.elim (FQ.f20 cst72k21 8 a0 a11 a13 a16 a26 a30 a32 a34 a35 a36 a40 a42 a53 a54 a57 b17x0y0 b18x0y0 b1x2y0 b7x0y0 b8x1y0)
                  ·have y19 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·exact False.elim (FQ.f11 cst72k9 2 a30 a35 a39 a42 a45 b18x1y0 b19x0y0 b1x2y0 b4x1y0)
                   ·exact False.elim (FQ.f20 cst72k21 9 a0 a11 a12 a13 a2 a25 a27 a30 a32 a35 a36 a4 a40 a44 a53 a54 a57 b19x1y0 b1x2y0 b7x0y0 b8x1y0)
                 ·have y18 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : c ≤ 4 ∨ 5 ≤ c := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·exact False.elim (FQ.f20 cst72k21 10 a0 a11 a16 a2 a22 a25 a27 a3 a30 a32 a42 a45 a53 a54 a57 b16x0y0 b17x1y0 b18x0y0 b19x0y0 b7x0y0 b8x1y0)
                   ·exact False.elim (FQ.f20 cst72k21 11 a0 a1 a11 a20 a22 a27 a29 a3 a30 a35 a42 a45 a54 a57 a8 b15x0y0 b16x0y0 b18x0y0 b19x1y0 b3x1y0 b4x1y0)
                  ·exact False.elim (FQ.f22 cst72k23 0 a0 a1 a11 a12 a13 a16 a18 a27 a3 a30 a35 a40 a44 a53 a54 a57 a8 b15x0y0 b17x1y0 b18x1y0 b1x2y0 b6x1y0 b7x0y0)
                ·exact False.elim (FQ.f20 cst72k21 12 a0 a1 a11 a12 a13 a18 a27 a29 a3 a30 a35 a40 a42 a54 a57 a8 b15x0y0 b16x1y0 b1x2y0 b3x1y0 b4x1y0)
               ·have y16 : ((r-e)/2) ≤ 40 ∨ 41 ≤ ((r-e)/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : (c/2) ≤ 3 ∨ 4 ≤ (c/2) := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·rcases a15 with b18x0y0|b18x1y0
                  ·exact False.elim (FQ.f2 cst72k1 0 a18 b18x0y0 b6x1y0)
                  ·exact False.elim (FQ.f20 cst72k21 13 a0 a11 a12 a19 a20 a25 a30 a32 a35 a36 a4 a40 a42 a53 a54 a57 b15x1y0 b17x0y0 b18x1y0 b1x2y0 b7x0y0)
                 ·exact False.elim (FQ.f12 cst72k10 3 a1 a13 a16 a18 a2 a30 a35 a36 a4 a8 b16x0y0 b17x1y0 b4x1y0)
                ·have y17 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : ((r-e)/2) ≤ 41 ∨ 42 ≤ ((r-e)/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·exact False.elim (FQ.f21 cst72k22 10 a0 a11 a16 a20 a26 a30 a32 a34 a35 a36 a42 a45 a53 a54 a57 b14x0y0 b15x1y0 b17x0y0 b18x0y0 b19x0y0 b7x0y0)
                   ·exact False.elim (FQ.f21 cst72k22 11 a0 a11 a13 a16 a2 a22 a25 a27 a3 a30 a35 a42 a45 a53 a54 a57 a8 b13x0y0 b14x0y0 b18x0y0 b19x1y0 b3x1y0)
                  ·exact False.elim (FQ.f22 cst72k23 1 a0 a11 a13 a16 a2 a22 a25 a27 a3 a30 a35 a40 a44 a53 a54 a57 a8 b13x0y0 b14x0y0 b16x1y0 b18x1y0 b1x2y0 b7x0y0)
                 ·exact False.elim (FQ.f21 cst72k22 12 a0 a11 a13 a16 a2 a22 a25 a27 a30 a35 a40 a42 a53 a54 a57 a8 b13x0y0 b14x0y0 b16x1y0 b17x1y0 b1x2y0 b7x0y0)
              ·exact False.elim (FQ.f20 cst72k21 14 a0 a1 a11 a12 a13 a18 a27 a29 a3 a30 a35 a40 a42 a54 a57 a8 b13x0y0 b14x1y0 b1x2y0 b3x1y0 b4x1y0)
             ·rcases a15 with b14x0y0|b14x1y0
              ·exact False.elim (FQ.f2 cst72k1 0 a18 b14x0y0 b6x1y0)
              ·have y15 : ((r-e)/2) ≤ 44 ∨ 45 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·exact False.elim (FQ.f20 cst72k21 15 a0 a11 a13 a16 a26 a30 a32 a35 a36 a4 a40 a42 a53 a54 a57 b13x1y0 b14x1y0 b15x0y0 b1x2y0 b7x0y0)
               ·have y16 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·exact False.elim (FQ.f21 cst72k22 13 a0 a11 a12 a20 a22 a25 a30 a32 a35 a36 a39 a42 a45 a53 a54 a57 b12x0y0 b13x1y0 b14x1y0 b16x0y0 b1x2y0 b7x0y0)
                ·exact False.elim (FQ.f22 cst72k23 2 a0 a11 a16 a20 a22 a25 a27 a3 a30 a32 a35 a40 a44 a53 a54 a57 b11x0y0 b12x0y0 b14x1y0 b15x1y0 b16x1y0 b1x2y0 b7x0y0)
            ·exact False.elim (FQ.f20 cst72k21 16 a0 a1 a11 a12 a13 a18 a27 a29 a3 a30 a35 a40 a42 a54 a57 a8 b11x0y0 b12x1y0 b1x2y0 b3x1y0 b4x1y0)
           ·rcases a15 with b12x0y0|b12x1y0
            ·exact False.elim (FQ.f2 cst72k1 0 a18 b12x0y0 b6x1y0)
            ·have y13 : (c/2) ≤ 7 ∨ 8 ≤ (c/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·exact False.elim (FQ.f20 cst72k21 17 a0 a11 a20 a22 a25 a26 a30 a32 a35 a36 a4 a40 a42 a53 a54 a57 b11x1y0 b12x1y0 b13x0y0 b1x2y0 b7x0y0)
             ·have y14 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : ((r-e)/2) ≤ 49 ∨ 50 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·exact False.elim (FQ.f15 cst72k13 8 a1 a11 a12 a13 a16 a18 a29 a30 a35 a4 a8 b13x1y0 b14x0y0 b15x0y0 b4x1y0 b9x0y0)
               ·exact False.elim (FQ.f21 cst72k22 14 a0 a11 a16 a20 a22 a25 a27 a30 a32 a35 a36 a40 a42 a53 a54 a57 b10x0y0 b11x1y0 b12x1y0 b15x1y0 b1x2y0 b7x0y0)
              ·exact False.elim (FQ.f20 cst72k21 18 a11 a12 a20 a22 a25 a30 a32 a35 a36 a4 a40 a42 a53 a54 a57 b10x0y0 b11x1y0 b12x1y0 b14x1y0 b1x2y0 b7x0y0)
          ·exact False.elim (FQ.f20 cst72k21 19 a0 a1 a11 a12 a13 a18 a27 a29 a3 a30 a35 a40 a42 a54 a57 a8 b10x1y0 b1x2y0 b3x1y0 b4x1y0 b9x0y0)
         ·rcases a15 with b10x0y0|b10x1y0
          ·exact False.elim (FQ.f2 cst72k1 0 a18 b10x0y0 b6x1y0)
          ·exact False.elim (FQ.f19 cst72k19 25 a0 a11 a12 a13 a25 a27 a3 a30 a32 a35 a36 a40 a42 a53 a54 a57 b10x1y0 b1x2y0 b3x1y0 b9x1y0)
       ·exact False.elim (FQ.f20 cst72k21 20 a0 a12 a13 a18 a2 a25 a27 a3 a30 a35 a36 a40 a42 a53 a54 a57 a8 b1x2y0 b6x1y0 b7x1y0)
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·have y4 : ((e+u)/8) ≤ 5 ∨ 6 ≤ ((e+u)/8) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f17 cst72k15 27 a0 a1 a11 a12 a13 a27 a29 a30 a35 a53 a54 a56 a57 a7 a8 b2x4y0 b4x0y0 b5x0y0)
     ·have y6 : ((e+u)/8) ≤ 4 ∨ 5 ≤ ((e+u)/8) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·exact False.elim (FQ.f17 cst72k15 28 a0 a1 a11 a12 a13 a27 a29 a30 a35 a4 a53 a54 a56 a57 a7 a8 b2x4y0 b6x0y0)
      ·have y7 : ((r-e)/2) ≤ 10 ∨ 11 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f14 cst72k12 2 a1 a11 a12 a16 a2 a29 a30 a35 a4 a56 a7 a8 a9 b4x0y0 b7x0y0)
       ·have y8 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : w ≤ 41 ∨ 42 ≤ w := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·exact False.elim (FQ.f18 cst72k17 24 a0 a11 a16 a26 a30 a32 a35 a4 a53 a54 a57 a7 b10x0y0 b11x0y0 b2x4y0 b6x1y0 b7x1y0 b8x0y0)
           ·exact False.elim (FQ.f17 cst72k15 29 a0 a1 a11 a12 a16 a27 a30 a32 a53 a54 a57 b10x0y0 b11x1y0 b2x4y0 b3x0y0 b4x0y0 b5x1y0 b7x1y0)
          ·exact False.elim (FQ.f19 cst72k19 26 a0 a1 a11 a16 a20 a22 a27 a30 a35 a4 a53 a54 a56 a57 a8 b10x1y0 b2x4y0 b4x0y0 b7x1y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k17 25 a0 a1 a11 a12 a13 a18 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b2x4y0 b4x0y0 b9x1y0)
        ·rcases a15 with b9x0y0|b9x1y0
         ·have y10 : ((r-e)/2) ≤ 11 ∨ 12 ≤ ((r-e)/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·exact False.elim (FQ.f14 cst72k12 3 a11 a12 a13 a16 a2 a29 a30 a35 a4 a56 a8 a9 b10x0y0 b4x0y0 b8x1y0)
          ·exact False.elim (FQ.f18 cst72k17 26 a0 a11 a12 a16 a27 a30 a35 a4 a53 a54 a56 a57 a7 a8 b10x1y0 b2x4y0 b4x0y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f1 cst72k0 0 b8x1y0 b9x1y0)
    ·rcases a15 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f17 cst72k15 30 a0 a11 a2 a26 a30 a32 a35 a36 a4 a53 a54 a57 a7 b2x4y0 b3x0y0 b4x1y0 b5x0y0)
     ·have y6 : ((e+u)/8) ≤ 11 ∨ 12 ≤ ((e+u)/8) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 11 ∨ 12 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : ((e+u)/8) ≤ 10 ∨ 11 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : (c/2) ≤ 9 ∨ 10 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((e+u)/8) ≤ 9 ∨ 10 ≤ ((e+u)/8) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : (c/2) ≤ 7 ∨ 8 ≤ (c/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : ((e+u)/8) ≤ 8 ∨ 9 ≤ ((e+u)/8) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : (c/2) ≤ 5 ∨ 6 ≤ (c/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : ((e+u)/8) ≤ 7 ∨ 8 ≤ ((e+u)/8) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : (c/2) ≤ 4 ∨ 5 ≤ (c/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : ((r-e)/2) ≤ 19 ∨ 20 ≤ ((r-e)/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : (c/2) ≤ 3 ∨ 4 ≤ (c/2) := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : ((e+u)/8) ≤ 6 ∨ 7 ≤ ((e+u)/8) := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·have y20 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·have y21 : d ≤ -125 ∨ -124 ≤ d := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·have y22 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·exact False.elim (FQ.f19 cst72k19 27 a0 a11 a16 a20 a27 a30 a32 a35 a36 a4 a53 a54 a57 b20x0y0 b21x0y0 b22x0y0 b2x4y0 b3x0y0 b4x1y0 b5x1y0)
                      ·have y23 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·exact False.elim (FQ.f17 cst72k15 31 a0 a11 a16 a27 a30 a32 a36 a4 a53 a54 a57 b21x0y0 b22x1y0 b23x0y0 b2x4y0 b3x0y0 b4x1y0 b5x1y0)
                       ·exact False.elim (FQ.f18 cst72k17 27 a0 a1 a11 a20 a22 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b18x0y0 b20x0y0 b23x1y0 b2x4y0)
                     ·have y22 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·have y23 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·exact False.elim (FQ.f18 cst72k17 28 a0 a11 a12 a19 a20 a25 a30 a32 a35 a36 a4 a53 a54 a57 b23x0y0 b2x4y0 b3x0y0 b4x1y0 b5x1y0)
                       ·exact False.elim (FQ.f12 cst72k10 4 a1 a13 a16 a18 a2 a30 a35 a36 a4 a56 a8 b22x0y0 b23x1y0)
                      ·have y23 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·exact False.elim (FQ.f17 cst72k16 0 a0 a11 a16 a26 a28 a30 a32 a36 a4 a53 a57 b21x1y0 b22x1y0 b23x0y0 b2x4y0 b3x0y0 b4x1y0 b5x1y0)
                       ·exact False.elim (FQ.f17 cst72k16 1 a0 a1 a11 a20 a22 a25 a27 a30 a35 a4 a56 a57 a8 b18x0y0 b20x0y0 b21x1y0 b23x1y0 b2x4y0)
                    ·have y21 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·exact False.elim (FQ.f15 cst72k13 9 a1 a11 a12 a13 a16 a18 a29 a30 a35 a4 a56 a8 b18x0y0 b19x0y0 b20x1y0 b21x0y0)
                     ·exact False.elim (FQ.f18 cst72k17 29 a1 a11 a12 a13 a18 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b18x0y0 b20x1y0 b21x1y0 b2x4y0)
                   ·exact False.elim (FQ.f18 cst72k17 30 a0 a1 a11 a12 a13 a16 a25 a27 a30 a35 a4 a53 a54 a56 a57 a8 b18x0y0 b19x1y0 b2x4y0)
                  ·have y19 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·exact False.elim (FQ.f19 cst72k19 28 a0 a11 a12 a16 a20 a25 a30 a32 a35 a36 a4 a53 a54 a57 b16x0y0 b18x1y0 b19x0y0 b2x4y0 b3x0y0 b5x1y0)
                   ·have y20 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·exact False.elim (FQ.f12 cst72k10 5 a1 a13 a16 a18 a2 a30 a35 a36 a4 a56 a8 b19x1y0 b20x0y0)
                    ·have y21 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·have y22 : w ≤ 53 ∨ 54 ≤ w := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·exact False.elim (FQ.f19 cst72k19 29 a0 a11 a16 a20 a26 a30 a32 a35 a4 a53 a54 a56 a57 b17x0y0 b18x1y0 b20x1y0 b22x0y0 b2x4y0 b5x1y0)
                      ·have y23 : ((r-e)/2) ≤ 17 ∨ 18 ≤ ((r-e)/2) := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·exact False.elim (FQ.f9 cst72k7 0 a16 a30 a32 a36 a4 a53 b21x0y0 b22x1y0 b23x0y0 b3x0y0)
                       ·exact False.elim (FQ.f19 cst72k19 30 a0 a11 a16 a20 a22 a25 a27 a30 a32 a35 a4 a53 a54 a57 b14x0y0 b17x0y0 b23x1y0 b2x4y0 b3x0y0 b5x1y0)
                     ·have y22 : c ≤ 6 ∨ 7 ≤ c := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·exact False.elim (FQ.f17 cst72k16 2 a11 a12 a16 a25 a27 a30 a32 a4 a53 a54 a57 b18x1y0 b20x1y0 b21x1y0 b22x0y0 b2x4y0 b3x0y0 b5x1y0)
                      ·exact False.elim (FQ.f18 cst72k17 31 a1 a11 a20 a22 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b14x0y0 b17x0y0 b21x1y0 b22x1y0 b2x4y0)
                 ·exact False.elim (FQ.f15 cst72k13 10 a1 a11 a12 a13 a16 a18 a2 a29 a30 a35 a4 a56 a8 b14x0y0 b16x0y0 b17x1y0)
                ·exact False.elim (FQ.f19 cst72k19 31 a0 a11 a12 a16 a20 a22 a25 a27 a30 a32 a35 a4 a53 a54 a57 b14x0y0 b15x0y0 b16x1y0 b2x4y0 b5x1y0)
               ·exact False.elim (FQ.f18 cst72k18 0 a0 a1 a11 a12 a13 a18 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b14x0y0 b15x1y0 b2x4y0)
              ·have y15 : ((r-e)/2) ≤ 22 ∨ 23 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : c ≤ 10 ∨ 11 ≤ c := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·exact False.elim (FQ.f17 cst72k16 3 a0 a11 a13 a26 a30 a32 a35 a36 a4 a53 a54 a57 b14x1y0 b16x0y0 b2x4y0 b3x0y0 b5x1y0)
                ·exact False.elim (FQ.f19 cst72k20 0 a11 a16 a2 a20 a26 a30 a32 a35 a36 a4 a53 a54 a57 b13x0y0 b14x1y0 b15x0y0 b16x1y0 b2x4y0 b5x1y0)
               ·exact False.elim (FQ.f19 cst72k20 1 a0 a11 a12 a16 a20 a22 a25 a27 a30 a32 a35 a4 a53 a54 a57 b12x0y0 b13x0y0 b15x1y0 b2x4y0 b5x1y0)
             ·exact False.elim (FQ.f18 cst72k18 1 a0 a1 a11 a12 a13 a18 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b12x0y0 b13x1y0 b2x4y0)
            ·have y13 : ((r-e)/2) ≤ 26 ∨ 27 ≤ ((r-e)/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·exact False.elim (FQ.f19 cst72k20 2 a0 a11 a16 a20 a26 a30 a32 a35 a36 a4 a53 a54 a57 b11x0y0 b12x1y0 b13x0y0 b2x4y0 b3x0y0 b5x1y0)
             ·exact False.elim (FQ.f19 cst72k20 3 a0 a11 a12 a16 a20 a22 a25 a27 a30 a32 a35 a4 a53 a54 a57 b10x0y0 b11x0y0 b13x1y0 b2x4y0 b5x1y0)
           ·exact False.elim (FQ.f18 cst72k18 2 a0 a1 a11 a12 a13 a18 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b10x0y0 b11x1y0 b2x4y0)
          ·exact False.elim (FQ.f18 cst72k18 3 a0 a11 a20 a22 a25 a26 a30 a32 a35 a36 a4 a53 a54 a57 b10x1y0 b2x4y0 b3x0y0 b5x1y0 b9x0y0)
         ·exact False.elim (FQ.f18 cst72k18 4 a0 a1 a11 a12 a13 a18 a27 a29 a30 a35 a4 a53 a54 a56 a57 a8 b2x4y0 b8x0y0 b9x1y0)
        ·exact False.elim (FQ.f18 cst72k18 5 a0 a11 a12 a13 a20 a25 a27 a30 a32 a35 a36 a4 a53 a54 a57 b2x4y0 b5x1y0 b7x0y0 b8x1y0)
       ·exact False.elim (FQ.f18 cst72k18 6 a0 a1 a10 a11 a12 a13 a18 a27 a30 a35 a4 a53 a54 a56 a57 a8 b2x4y0 b6x0y0 b7x1y0)
      ·exact False.elim (FQ.f18 cst72k18 7 a0 a11 a12 a13 a20 a23 a25 a27 a30 a32 a35 a36 a4 a53 a54 a57 b2x4y0 b5x1y0 b6x1y0)
   ·exact False.elim (FQ.f17 cst72k16 4 a0 a12 a13 a2 a25 a27 a30 a35 a36 a4 a5 a54 a56 a57 a8 b2x4y0 b3x1y0)

private theorem costCaseB (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r)
 (wi:w≤r+i) (wc:w≤2*r+i) (away:2*g+3*c≤r+i ∨ a+2*g≤w+r) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a6 : -i ≤ k := ki
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a14 : 2*c ≤ k+i := by clear * - ck;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i ≤ e := ni
 have a34 : v ≤ e := by clear * - ve vn iv ii en;omega
 have a35 : g ≤ r := gr
 have a36 : 2*g ≤ w+r ∨ 2*g-i ≤ r := far
 have a39 : 2*g+3*c ≤ r+i ∨ a+2*g ≤ w+r := away
 have a41 : 2*xx ≤ r+i := xu
 have a43 : y0 ≤ 1 := yu
 have a44 : χ = 2*(χ/2) := by clear * - xe;omega
 have a45 : -xx-1 ≤ χ := xl
 have a47 : 2*(xx/2) ≤ xx := by clear * - xn;omega
 have a48 : xx ≤ 2*(xx/2)+1 := by clear * - xn;omega
 have a49 : xx ≤ 0 ∨ g ≤ xx ∨ xx = 2*(xx/2) ∨ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a52 : D+u ≤ χ+g ∨ z+a+g-w-r-e-5 ≤ 5*χ := by clear * - tie xl yu;omega
 have a53 : D+u ≤ χ+g ∨ w+1 ≤ 2*g+a-r ∨ 2*g+a-r+1 ≤ w ∨ 64 ≤ g ∨ -2*e ≤ χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a54 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a55 : 2*(((g-z)/32)/2) ≤ ((g-z)/32) := by clear * - gd;omega
 have a56 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a57 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a59 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a60 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 have a61 : w ≤ r+i := wi
 rcases a36 with b1x0y0|b1x1y0
 ·rcases a54 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·rcases a15 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f19 cst72k20 4 a0 a11 a12 a2 a25 a27 a31 a35 a4 a43 a45 a56 a57 a59 a60 a61 a7 b2x0y0 b3x0y0)
   ·rcases a39 with b4x0y0|b4x1y0
    ·exact False.elim (FQ.f19 cst72k20 5 a0 a11 a12 a13 a25 a27 a31 a35 a4 a43 a45 a56 a57 a59 a60 a61 b2x0y0 b3x1y0 b4x0y0)
    ·exact False.elim (FQ.f19 cst72k20 6 a0 a11 a12 a13 a25 a27 a3 a31 a43 a45 a56 a57 a59 a60 a61 a8 b2x0y0 b2x0y1 b3x1y0 b4x1y0)
  ·have y3 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·have y4 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : ((r-e)/2) ≤ 18 ∨ 19 ≤ ((r-e)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f18 cst72k18 8 a0 a11 a19 a22 a29 a31 a32 a34 a35 a41 a45 a56 a57 a59 a60 b1x0y0 b2x1y0 b6x0y0 b7x0y0)
       ·rcases a39 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f7 cst72k5 1 a1 a16 a2 a31 a4 a9 b5x0y0 b8x0y0)
        ·have y9 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : d ≤ -3 ∨ -2 ≤ d := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : (xx/2) ≤ 7 ∨ 8 ≤ (xx/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·exact False.elim (FQ.f6 cst72k4 0 a16 a30 a35 a4 a59 a8 b16x0y0)
                ·exact False.elim (FQ.f20 cst72k21 21 a0 a11 a16 a22 a29 a30 a32 a45 a48 a56 a57 a60 a61 b12x0y0 b14x0y0 b15x0y0 b16x1y0 b2x1y0 b6x0y0 b7x1y0 b9x0y0)
               ·exact False.elim (FQ.f15 cst72k13 11 a1 a11 a16 a20 a22 a29 a30 a4 a59 a8 b10x0y0 b13x0y0 b15x1y0 b3x0y0 b6x0y0 b8x1y0)
              ·rcases a49 with b15x0y0|b15x1y0|b15x2y0|b15x3y0
               ·exact False.elim (FQ.f2 cst72k1 1 a47 b14x1y0 b15x0y0)
               ·exact False.elim (FQ.f8 cst72k6 1 a16 a30 a4 a41 a59 a8 b10x0y0 b13x0y0 b15x1y0)
               ·have y16 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : d ≤ -139 ∨ -138 ≤ d := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·exact False.elim (FQ.f15 cst72k13 12 a1 a11 a16 a22 a29 a30 a4 a59 a7 a8 a9 b13x0y0 b19x0y0 b3x0y0 b6x0y0 b8x1y0)
                   ·have y20 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·exact False.elim (FQ.f17 cst72k16 5 a0 a11 a16 a26 a30 a32 a56 a57 a60 a61 b12x0y0 b17x0y0 b19x1y0 b20x0y0 b2x1y0 b7x1y0 b9x0y0)
                    ·exact False.elim (FQ.f17 cst72k16 6 a0 a11 a12 a16 a27 a30 a32 a56 a57 a60 b12x0y0 b17x0y0 b18x0y0 b19x1y0 b20x1y0 b2x1y0 b7x1y0 b9x0y0)
                  ·have y19 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·exact False.elim (FQ.f4 cst72k3 1 a44 a45 b15x2y0 b16x0y0 b19x0y0)
                   ·have y20 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·exact False.elim (FQ.f17 cst72k16 7 a0 a11 a26 a30 a32 a35 a44 a56 a57 a60 a61 b12x0y0 b17x0y0 b19x1y0 b20x0y0 b2x1y0 b7x1y0)
                    ·have y21 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·exact False.elim (FQ.f6 cst72k4 0 a16 a30 a35 a4 a59 a8 b21x0y0)
                     ·exact False.elim (FQ.f16 cst72k14 11 a0 a11 a12 a16 a29 a32 a35 a44 a60 b12x0y0 b17x0y0 b18x1y0 b19x1y0 b20x1y0 b21x1y0 b2x1y0 b3x0y0)
                 ·exact False.elim (FQ.f15 cst72k13 11 a1 a11 a16 a20 a22 a29 a30 a4 a59 a8 b10x0y0 b13x0y0 b17x1y0 b3x0y0 b6x0y0 b8x1y0)
                ·exact False.elim (FQ.f6 cst72k4 1 a16 a4 a41 a47 b10x0y0 b13x0y0 b16x1y0)
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·exact False.elim (FQ.f7 cst72k5 2 a16 a4 a41 a44 a45 b10x0y0 b13x0y0 b16x0y0)
                ·exact False.elim (FQ.f4 cst72k3 2 a44 a47 b14x1y0 b15x3y0 b16x1y0)
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·exact False.elim (FQ.f11 cst72k9 3 a27 a30 a32 a44 a56 a57 b11x0y0 b14x0y0 b2x1y0 b7x1y0 b9x0y0)
              ·exact False.elim (FQ.f19 cst72k20 7 a11 a20 a22 a27 a30 a33 a35 a44 a56 a57 a59 a60 a8 b12x0y0 b13x1y0 b14x1y0 b2x1y0 b3x0y0 b6x0y0 b8x1y0)
            ·have y13 : (χ/2) ≤ -8 ∨ -7 ≤ (χ/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : w ≤ 31 ∨ 32 ≤ w := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·exact False.elim (FQ.f17 cst72k16 8 a11 a12 a16 a2 a27 a30 a4 a44 a59 a7 a8 a9 b10x0y0 b12x1y0 b15x0y0 b2x1y0 b3x0y0 b8x1y0)
               ·exact False.elim (FQ.f18 cst72k18 9 a0 a11 a13 a2 a30 a4 a44 a56 a57 a59 a60 a7 a8 b14x0y0 b15x1y0 b2x1y0 b7x1y0 b8x1y0)
              ·exact False.elim (FQ.f17 cst72k16 9 a11 a16 a2 a22 a27 a4 a44 a7 a8 a9 b10x0y0 b12x1y0 b13x0y0 b14x1y0 b2x1y0 b3x0y0 b6x0y0 b8x1y0)
             ·exact False.elim (FQ.f20 cst72k21 22 a11 a16 a2 a22 a29 a30 a4 a44 a56 a57 a59 a60 a7 a8 b10x0y0 b12x1y0 b13x1y0 b2x1y0 b3x0y0 b6x0y0 b8x1y0)
           ·have y12 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·exact False.elim (FQ.f18 cst72k18 10 a1 a11 a16 a2 a22 a27 a30 a4 a59 a60 a7 a8 a9 b11x1y0 b12x0y0 b2x1y0 b3x0y0 b6x0y0 b8x1y0)
            ·have y13 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·exact False.elim (FQ.f20 cst72k21 23 a11 a16 a2 a22 a27 a30 a32 a41 a44 a45 a56 a57 a60 b10x0y0 b13x0y0 b14x0y0 b15x0y0 b2x1y0 b3x0y0 b6x0y0 b9x0y0)
               ·exact False.elim (FQ.f17 cst72k16 10 a1 a11 a16 a2 a20 a22 a25 a26 a4 a44 a8 b10x0y0 b14x0y0 b15x1y0 b2x1y0 b6x0y0 b7x1y0 b8x1y0)
              ·have y15 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·exact False.elim (FQ.f17 cst72k16 11 a0 a11 a12 a16 a20 a26 a32 a60 a61 a7 b10x0y0 b11x1y0 b13x0y0 b15x0y0 b2x1y0 b6x0y0 b7x1y0 b8x1y0)
               ·exact False.elim (FQ.f18 cst72k18 11 a0 a11 a16 a19 a20 a22 a27 a44 a60 a8 b11x1y0 b12x1y0 b13x0y0 b14x1y0 b15x1y0 b2x1y0 b3x0y0 b6x0y0 b8x1y0)
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·exact False.elim (FQ.f17 cst72k16 8 a11 a12 a16 a2 a27 a30 a4 a44 a59 a7 a8 a9 b10x0y0 b13x1y0 b14x0y0 b2x1y0 b3x0y0 b8x1y0)
              ·exact False.elim (FQ.f19 cst72k20 8 a0 a11 a16 a20 a22 a27 a30 a34 a44 a59 a60 a8 b11x1y0 b12x1y0 b13x1y0 b14x1y0 b2x1y0 b3x0y0 b6x0y0 b8x1y0)
          ·have y11 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·rcases a15 with b12x0y0|b12x1y0
            ·exact False.elim (FQ.f20 cst72k21 24 a0 a11 a16 a2 a22 a25 a3 a30 a32 a45 a48 a56 a57 a60 b10x1y0 b11x0y0 b12x0y0 b2x1y0 b6x0y0 b7x1y0 b9x0y0)
            ·have y13 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·exact False.elim (FQ.f18 cst72k18 12 a0 a11 a16 a22 a25 a26 a30 a32 a4 a56 a57 a60 b10x1y0 b12x1y0 b13x0y0 b2x1y0 b6x0y0 b7x1y0 b9x0y0)
             ·exact False.elim (FQ.f18 cst72k18 13 a0 a1 a11 a20 a22 a25 a27 a30 a4 a56 a57 a59 a60 a8 b13x1y0 b2x1y0 b6x0y0 b7x1y0 b8x1y0)
           ·exact False.elim (FQ.f20 cst72k21 25 a0 a11 a2 a20 a22 a25 a26 a30 a32 a4 a41 a47 a56 a57 a60 b11x1y0 b2x1y0 b6x0y0 b7x1y0 b8x1y0 b9x0y0)
         ·exact False.elim (FQ.f7 cst72k5 3 a16 a30 a35 a4 a55 a8 b5x0y0 b9x1y0)
      ·rcases a39 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f10 cst72k8 1 a1 a16 a18 a2 a30 a4 a59 a8 b5x0y0 b6x1y0 b7x0y0)
       ·exact False.elim (FQ.f19 cst72k20 9 a1 a11 a12 a13 a16 a18 a2 a27 a30 a4 a56 a57 a59 a60 a8 b2x1y0 b3x0y0 b5x0y0 b6x1y0 b7x1y0)
     ·have y6 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·rcases a39 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f17 cst72k16 12 a0 a11 a12 a14 a2 a25 a29 a30 a4 a41 a45 a56 a57 a59 a60 a8 b2x1y0 b7x0y0)
       ·have y8 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f19 cst72k20 10 a0 a11 a19 a2 a20 a22 a29 a3 a30 a41 a45 a56 a57 a59 a60 a8 b2x1y0 b4x0y0 b7x1y0 b8x0y0)
        ·rcases a15 with b9x0y0|b9x1y0
         ·exact False.elim (FQ.f17 cst72k16 13 a0 a11 a12 a16 a2 a25 a26 a30 a32 a4 a56 a57 a60 b2x1y0 b5x1y0 b6x0y0 b8x1y0 b9x0y0)
         ·have y10 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·exact False.elim (FQ.f18 cst72k18 14 a0 a11 a16 a22 a25 a26 a30 a32 a4 a56 a57 a60 b10x0y0 b2x1y0 b4x0y0 b5x1y0 b6x0y0 b8x1y0 b9x1y0)
          ·exact False.elim (FQ.f18 cst72k18 15 a0 a1 a11 a20 a22 a25 a27 a30 a4 a56 a57 a59 a60 a8 b10x1y0 b2x1y0 b4x0y0 b7x1y0 b8x1y0)
      ·exact False.elim (FQ.f18 cst72k18 16 a0 a11 a16 a19 a2 a22 a29 a3 a32 a35 a41 a45 a57 a60 b2x1y0 b3x0y0 b4x0y0 b5x1y0 b6x1y0)
    ·have y5 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·rcases a15 with b6x0y0|b6x1y0
      ·exact False.elim (FQ.f2 cst72k1 2 a18 b4x1y0 b6x0y0)
      ·rcases a39 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f17 cst72k16 14 a0 a11 a12 a14 a25 a27 a3 a30 a41 a45 a56 a57 a59 a60 a8 b2x1y0 b6x1y0 b7x0y0)
       ·have y8 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·exact False.elim (FQ.f18 cst72k18 17 a0 a1 a11 a12 a13 a25 a27 a3 a30 a41 a45 a56 a57 a59 a60 a8 b2x1y0 b7x1y0 b8x0y0)
        ·have y9 : ((r-e)/2) ≤ 23 ∨ 24 ≤ ((r-e)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·exact False.elim (FQ.f19 cst72k20 11 a1 a11 a12 a13 a16 a18 a27 a30 a33 a56 a57 a59 a60 a8 b10x0y0 b11x0y0 b2x1y0 b4x1y0 b7x1y0 b9x0y0)
           ·have y12 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·exact False.elim (FQ.f15 cst72k13 13 a1 a11 a12 a13 a16 a18 a29 a30 a4 a59 a8 b10x0y0 b12x0y0 b4x1y0 b7x1y0 b9x0y0)
            ·exact False.elim (FQ.f19 cst72k20 12 a1 a11 a12 a13 a16 a27 a30 a41 a45 a56 a57 a59 a60 a8 b10x0y0 b11x1y0 b12x1y0 b2x1y0 b7x1y0 b9x0y0)
          ·exact False.elim (FQ.f18 cst72k18 18 a0 a1 a10 a11 a12 a13 a18 a25 a27 a30 a4 a56 a57 a60 a8 b10x1y0 b2x1y0 b4x1y0 b7x1y0)
         ·have y10 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·exact False.elim (FQ.f19 cst72k20 13 a0 a11 a16 a20 a22 a25 a26 a30 a32 a56 a57 a60 b10x0y0 b11x0y0 b2x1y0 b5x0y0 b6x1y0 b7x1y0 b8x1y0 b9x1y0)
           ·exact False.elim (FQ.f20 cst72k21 26 a0 a11 a16 a20 a22 a25 a27 a30 a32 a41 a45 a56 a57 a60 b10x0y0 b11x1y0 b2x1y0 b5x0y0 b6x1y0 b7x1y0 b9x1y0)
          ·exact False.elim (FQ.f18 cst72k18 19 a0 a1 a11 a12 a13 a18 a25 a27 a30 a4 a56 a57 a59 a60 a8 b10x1y0 b2x1y0 b7x1y0 b8x1y0)
     ·rcases a15 with b6x0y0|b6x1y0
      ·exact False.elim (FQ.f2 cst72k1 2 a18 b4x1y0 b6x0y0)
      ·rcases a39 with b7x0y0|b7x1y0
       ·exact False.elim (FQ.f17 cst72k16 15 a0 a11 a12 a14 a25 a29 a30 a4 a41 a45 a55 a57 a60 a8 b2x1y0 b5x1y0 b6x1y0 b7x0y0)
       ·exact False.elim (FQ.f18 cst72k18 20 a0 a1 a10 a11 a12 a13 a18 a25 a27 a3 a41 a45 a57 a60 a8 b2x1y0 b4x1y0 b5x1y0 b7x1y0)
   ·rcases a39 with b4x0y0|b4x1y0
    ·exact False.elim (FQ.f16 cst72k14 12 a0 a11 a12 a2 a25 a26 a30 a4 a56 a57 a59 a60 a8 a9 b2x1y0 b3x1y0 b4x0y0)
    ·exact False.elim (FQ.f17 cst72k16 16 a0 a1 a11 a12 a13 a25 a27 a30 a35 a4 a56 a57 a60 a7 a8 b2x1y0 b3x1y0 b4x1y0)
  ·rcases a15 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f19 cst72k20 14 a0 a12 a2 a25 a27 a3 a30 a35 a43 a45 a56 a57 a59 a6 a60 a7 a8 b2x2y0 b3x0y0)
   ·rcases a39 with b4x0y0|b4x1y0
    ·exact False.elim (FQ.f19 cst72k20 15 a0 a12 a13 a25 a27 a3 a30 a43 a45 a5 a56 a57 a59 a6 a60 a8 b2x2y0 b3x1y0 b4x0y0)
    ·exact False.elim (FQ.f19 cst72k20 16 a0 a10 a12 a13 a25 a27 a3 a30 a43 a45 a56 a57 a59 a60 a61 a8 b2x2y0 b3x1y0 b4x1y0)
 ·rcases a53 with b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0
  ·rcases a39 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f17 cst72k16 17 a0 a11 a12 a14 a2 a25 a27 a30 a34 a41 a45 a56 a57 a59 a60 a8 b2x0y0 b3x0y0)
   ·exact False.elim (FQ.f18 cst72k18 21 a0 a1 a11 a12 a13 a25 a27 a30 a34 a41 a45 a56 a57 a59 a60 a8 b1x1y0 b2x0y0 b3x1y0)
  ·rcases a15 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f17 cst72k16 18 a0 a12 a2 a25 a27 a3 a30 a41 a45 a56 a57 a59 a6 a60 a8 b1x1y0 b3x0y0)
   ·rcases a39 with b4x0y0|b4x1y0
    ·rcases a52 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f17 cst72k16 19 a0 a11 a12 a14 a25 a27 a3 a30 a41 a45 a56 a57 a59 a60 a8 b3x1y0 b4x0y0 b5x0y0)
     ·exact False.elim (FQ.f18 cst72k18 22 a0 a12 a14 a25 a27 a3 a30 a41 a45 a56 a57 a59 a60 a8 b2x1y0 b3x1y0 b4x0y0 b5x1y0)
    ·exact False.elim (FQ.f4 cst72k3 6 b2x1y0 b4x1y0)
  ·rcases a52 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f18 cst72k18 23 a0 a1 a11 a12 a13 a25 a27 a3 a30 a41 a45 a56 a57 a59 a60 a8 b1x1y0 b2x2y0 b3x0y0)
   ·exact False.elim (FQ.f17 cst72k16 20 a0 a10 a12 a13 a2 a25 a27 a30 a34 a56 a57 a59 a60 a61 a8 b2x2y0 b3x1y0)
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f4 cst72k3 5 a30 a32 a56 b2x3y0 b3x0y0)
   ·rcases a52 with b4x0y0|b4x1y0
    ·rcases a39 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f16 cst72k14 13 a0 a11 a12 a14 a2 a25 a27 a34 a41 a45 a57 a60 a8 b2x3y0 b3x1y0 b4x0y0 b5x0y0)
     ·exact False.elim (FQ.f17 cst72k16 21 a0 a1 a11 a12 a13 a25 a27 a34 a41 a45 a5 a57 a60 a7 a8 b3x1y0 b4x0y0 b5x1y0)
    ·rcases a39 with b5x0y0|b5x1y0
     ·exact False.elim (FQ.f16 cst72k14 14 a0 a12 a13 a2 a25 a27 a33 a57 a6 a60 a8 b1x1y0 b2x3y0 b3x1y0 b4x1y0 b5x0y0)
     ·exact False.elim (FQ.f16 cst72k14 15 a0 a10 a12 a13 a2 a25 a27 a34 a57 a60 a61 a8 b2x3y0 b3x1y0 b4x1y0 b5x1y0)
  ·rcases a39 with b3x0y0|b3x1y0
   ·exact False.elim (FQ.f16 cst72k14 16 a0 a12 a14 a2 a25 a27 a30 a4 a56 a57 a59 a6 a60 a8 b2x4y0 b3x0y0)
   ·exact False.elim (FQ.f17 cst72k16 22 a0 a10 a12 a13 a2 a25 a27 a30 a4 a56 a57 a59 a60 a61 a8 b2x4y0 b3x1y0)

theorem flatCost72 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact costCaseA ft tw nd no ca cn ck cw cr cv mid strong pay near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help:=costCaseT ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
   · by_cases wi:w≤r+i
     · exact costCaseB ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w≤4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np
 · exact help kn lg vr un np
 · exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp

end ProximityPrize.SubmissionBinaryLower.T60
