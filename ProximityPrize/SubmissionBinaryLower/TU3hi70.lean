import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TSpill73
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def tca510e658f6r0:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def tca510e658f6r1:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def tca510e658f6r2:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def tca510e658f6r3:FQ.R:=.ge (.v 0) (.k 1)
private noncomputable def tca510e658f6r4:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 9))
private noncomputable def tca510e658f6r5:FQ.R:=.lt (.v 0) (.k 9)
private noncomputable def tca510e658f6r6:FQ.R:=.ge (.v 0) (.k 5)
private noncomputable def tca510e658f6r7:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul (8) (.v 1))))
private noncomputable def tca510e658f6r8:FQ.R:=.ge (.v 0) (.k 9)
private noncomputable def tca510e658f6r9:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def tca510e658f6r10:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul (4) (.v 1)))
private noncomputable def tca510e658f6r11:FQ.R:=.ge (.v 1) (.k 1)
private noncomputable def tca510e658f6r12:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def tca510e658f6r13:FQ.R:=.ge (.v 1) (.k 2)
private noncomputable def tca510e658f6r14:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul (4) (.v 1))) (.k 1))
private noncomputable def tca510e658f6r15:FQ.R:=.le (.k 0) (.sub (.mul (4) (.v 1)) (.v 0))
private noncomputable def tca510e658f6r16:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul (8) (.v 1)))
private noncomputable def tca510e658f6r17:FQ.R:=.lt (.v 0) (.k 27)
private noncomputable def tca510e658f6r18:FQ.R:=.ge (.v 1) (.k 4)
private noncomputable def tca510e658f6r19:FQ.R:=.le (.k 0) (.sub (.mul (4) (.v 0)) (.v 1))
private noncomputable def tca510e658f6r20:FQ.R:=.lt (.v 0) (.k 2)
private noncomputable def tca510e658f6r21:FQ.R:=.ge (.v 1) (.k 5)
private noncomputable def tca510e658f6r22:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 1)) (.mul (2) (.v 2))))
private noncomputable def tca510e658f6r23:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def tca510e658f6r24:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def tca510e658f6r25:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def tca510e658f6r26:FQ.R:=.ge (.v 0) (.k 2)
private noncomputable def tca510e658f6r27:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def tca510e658f6r28:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def tca510e658f6r29:FQ.R:=.lt (.sub (.v 0) (.v 1)) (.k 0)
private noncomputable def tca510e658f6r30:FQ.R:=.ge (.v 2) (.k 0)
private noncomputable def tca510e658f6r31:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.sub (.v 0) (.v 1))) (.mul (4) (.v 2)))
private noncomputable def tca510e658f6r32:FQ.R:=.ge (.sub (.v 0) (.v 1)) (.k 0)
private noncomputable def tca510e658f6r33:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul (2) (.v 1)))
private noncomputable def tca510e658f6r34:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul (4) (.v 2))) (.k 2))
private noncomputable def tca510e658f6r35:FQ.R:=.ge (.v 2) (.k 1)
private noncomputable def tca510e658f6r36:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def tca510e658f6r37:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def tca510e658f6r38:FQ.R:=.ge (.v 0) (.k 12)
private noncomputable def tca510e658f6r39:FQ.R:=.lt (.v 2) (.k 6)
private noncomputable def tca510e658f6r40:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 8))
private noncomputable def tca510e658f6r41:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 3))
private noncomputable def tca510e658f6r42:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def tca510e658f6r43:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.mul (2) (.v 1))) (.v 2))
private noncomputable def tca510e658f6r44:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 3)) (.v 4))
private noncomputable def tca510e658f6r45:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 2)) (.v 1)) (.mul (4) (.v 4))) (.mul (3) (.v 3))) (.v 0))
private noncomputable def tca510e658f6r46:FQ.R:=.ge (.v 4) (.k 1)
private noncomputable def tca510e658f6r47:FQ.R:=.ge (.v 1) (.k 0)
private noncomputable def tca510e658f6r48:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4))
private noncomputable def tca510e658f6r49:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 3)) (.v 4)) (.k 1))
private noncomputable def tca510e658f6r50:FQ.R:=.lt (.sub (.v 0) (.v 1)) (.k 1)
private noncomputable def tca510e658f6r51:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul (2) (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def tca510e658f6r52:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 1)) (.v 2)) (.v 3)) (.v 4))
private noncomputable def tca510e658f6r53:FQ.R:=.le (.k 0) (.add (.v 2) (.v 4))
private noncomputable def tca510e658f6r54:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.sub (.v 0) (.v 1))) (.mul (4) (.v 5)))
private noncomputable def tca510e658f6r55:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def tca510e658f6r56:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def tca510e658f6r57:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul (2) (.v 5))) (.mul (2) (.v 4)))
private noncomputable def tca510e658f6r58:FQ.R:=.ge (.v 3) (.k 1)
private noncomputable def tca510e658f6r59:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def tca510e658f6r60:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (4) (.v 4)) (.mul (2) (.v 3))) (.v 0)) (.v 5))
private noncomputable def tca510e658f6r61:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 4))
private noncomputable def tca510e658f6r62:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def tca510e658f6r63:FQ.R:=.le (.k 0) (.add (.sub (.v 1) (.v 2)) (.v 3))
private noncomputable def tca510e658f6r64:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def tca510e658f6r65:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 1)) (.v 3)) (.mul (4) (.v 4))) (.mul (3) (.v 5))) (.v 0))
private noncomputable def tca510e658f6r66:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def tca510e658f6r67:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 4))
private noncomputable def tca510e658f6r68:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def tca510e658f6r69:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.sub (.v 3) (.v 4))) (.v 5)) (.v 0)) (.v 6))
private noncomputable def tca510e658f6r70:FQ.R:=.le (.k 0) (.add (.v 5) (.v 6))
private noncomputable def tca510e658f6r71:FQ.R:=.lt (.sub (.v 3) (.v 4)) (.k 0)
private noncomputable def tca510e658f6r72:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def tca510e658f6r73:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul (2) (.v 6))) (.mul (2) (.v 4)))
private noncomputable def tca510e658f6r74:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 6)) (.v 5))
private noncomputable def tca510e658f6r75:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul (8) (.v 4)))
private noncomputable def tca510e658f6r76:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 5)) (.v 3)) (.mul (2) (.v 6)))
private noncomputable def tca510e658f6r77:FQ.R:=.lt (.v 6) (.k 8)
private noncomputable def tca510e658f6r78:FQ.R:=.ge (.v 4) (.k 2)
private noncomputable def tca510e658f6r79:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul (8) (.v 2)))
private noncomputable def tca510e658f6r80:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 1))) (.v 0)) (.v 4))
private noncomputable def tca510e658f6r81:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.mul (4) (.v 6))) (.v 3))
private noncomputable def tca510e658f6r82:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def tca510e658f6r83:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 6))
private noncomputable def tca510e658f6r84:FQ.R:=.ge (.v 2) (.k 2)
private noncomputable def tca510e658f6r85:FQ.R:=.lt (.v 4) (.k 11)
private noncomputable def tca510e658f6r86:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 6))
private noncomputable def tca510e658f6r87:FQ.R:=.le (.k 0) (.add (.v 2) (.v 7))
private noncomputable def tca510e658f6r88:FQ.R:=.le (.k 0) (.add (.sub (.mul (4) (.v 7)) (.sub (.v 3) (.v 4))) (.k 2))
private noncomputable def tca510e658f6r89:FQ.R:=.lt (.v 7) (.k 0)
private noncomputable def tca510e658f6r90:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def tca510e658f6r91:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 3))
private noncomputable def tca510e658f6r92:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 0)) (.v 6))
private noncomputable def tca510e658f6r93:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 3))
private noncomputable def tca510e658f6r94:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (4) (.v 3))) (.mul (3) (.v 7))) (.v 4))
private noncomputable def tca510e658f6r95:FQ.R:=.lt (.v 5) (.k 3)
private noncomputable def tca510e658f6r96:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 3))))
private noncomputable def tca510e658f6r97:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 4) (.mul (2) (.v 5))) (.v 0)) (.v 1))
private noncomputable def tca510e658f6r98:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (2) (.v 1)) (.v 6)) (.mul (4) (.v 7))) (.v 4))
private noncomputable def tca510e658f6r99:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def tca510e658f6r100:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 9))
private noncomputable def tca510e658f6r101:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 6)) (.v 7))
private noncomputable def tca510e658f6r102:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def tca510e658f6r103:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def tca510e658f6r104:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def tca510e658f6r105:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul (2) (.v 6)))
private noncomputable def tca510e658f6r106:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 8))
private noncomputable def tca510e658f6r107:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def tca510e658f6r108:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul (2) (.v 7))) (.v 0)) (.v 4))
private noncomputable def tca510e658f6r109:FQ.R:=.ge (.v 3) (.k 5)
private noncomputable def tca510e658f6r110:FQ.R:=.lt (.v 6) (.k 2)
private noncomputable def tca510e658f6r111:FQ.R:=.lt (.v 4) (.k 8)
private noncomputable def tca510e658f6r112:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 1)) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def tca510e658f6r113:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def tca510e658f6r114:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 3))) (.mul (2) (.v 6))) (.mul (5) (.v 7))) (.k 2)) (.mul (5) (.v 4)))
private noncomputable def tca510e658f6r115:FQ.R:=.ge (.v 6) (.k 1)
private noncomputable def tca510e658f6r116:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def tca510e658f6r117:FQ.R:=.ge (.v 0) (.k 11)
private noncomputable def tca510e658f6r118:FQ.R:=.lt (.v 5) (.k 17)
private noncomputable def tca510e658f6r119:FQ.R:=.lt (.v 2) (.k 12)
private noncomputable def tca510e658f6r120:FQ.R:=.ge (.v 3) (.k 11)
private noncomputable def tca510e658f6r121:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul (2) (.v 3))) (.v 6)) (.v 0))
private noncomputable def tca510e658f6r122:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 0))) (.mul (2) (.v 1))) (.mul (5) (.v 7))) (.k 2)) (.mul (5) (.v 5)))
private noncomputable def tca510e658f6r123:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private noncomputable def tca510e658f6r124:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.sub (.v 1) (.v 2))) (.v 3)) (.v 4)) (.v 5))
private noncomputable def tca510e658f6r125:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.v 0)) (.mul (2) (.v 6))) (.mul (2) (.v 5)))
private noncomputable def tca510e658f6r126:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 7))
private noncomputable def tca510e658f6r127:FQ.R:=.le (.k 0) (.add (.v 3) (.v 8))
private noncomputable def tca510e658f6r128:FQ.R:=.lt (.sub (.v 1) (.v 2)) (.k 0)
private noncomputable def tca510e658f6r129:FQ.R:=.lt (.v 4) (.k 2)
private noncomputable def tca510e658f6r130:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul (2) (.v 5)))
private noncomputable def tca510e658f6r131:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 2)) (.v 4)) (.mul (4) (.v 7))) (.mul (3) (.v 8))) (.v 6))
private noncomputable def tca510e658f6r132:FQ.R:=.ge (.v 5) (.k 5)
private noncomputable def tca510e658f6r133:FQ.R:=.lt (.v 2) (.k 11)
private noncomputable def tca510e658f6r134:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def tca510e658f6r135:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.sub (.sub (.add (.sub (.sub (.sub (.add (.mul (2098) (.v 0)) (.mul (1902) (.v 1))) (.mul (4000) (.v 2))) (.mul (926) (.v 3))) (.mul (1123) (.v 4))) (.mul (6344) (.v 5))) (.mul (1384) (.v 6))) (.mul (4680) (.v 7))) (.mul (538) (.mul (2) (.v 8)))) (.mul (1560) (.v 9))))
private noncomputable def tca510e658f6r136:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def tca510e658f6r137:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def tca510e658f6r138:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def tca510e658f6r139:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul (2) (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r140:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def tca510e658f6r141:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def tca510e658f6r142:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r143:FQ.R:=.le (.k 0) (.add (.v 8) (.k 1))
private noncomputable def tca510e658f6r144:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul (2) (.v 5))) (.mul (2) (.v 3)))
private noncomputable def tca510e658f6r145:FQ.R:=.ge (.v 5) (.k 1)
private noncomputable def tca510e658f6r146:FQ.R:=.ge (.v 0) (.k 0)
private noncomputable def tca510e658f6r147:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 8))
private noncomputable def tca510e658f6r148:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def tca510e658f6r149:FQ.R:=.le (.k 0) (.add (.v 9) (.k 2))
private noncomputable def tca510e658f6r150:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 7))
private noncomputable def tca510e658f6r151:FQ.R:=.le (.k 0) (.add (.v 0) (.v 5))
private noncomputable def tca510e658f6r152:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 7))) (.mul (3) (.v 5))) (.v 6))
private noncomputable def tca510e658f6r153:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r154:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 5)) (.v 4)) (.mul (2) (.v 8)))
private noncomputable def tca510e658f6r155:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 3))
private noncomputable def tca510e658f6r156:FQ.R:=.lt (.v 4) (.k 9)
private noncomputable def tca510e658f6r157:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def tca510e658f6r158:FQ.R:=.ge (.v 8) (.k 4)
private noncomputable def tca510e658f6r159:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def tca510e658f6r160:FQ.R:=.lt (.v 8) (.k 3)
private noncomputable def tca510e658f6r161:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 3)) (.v 4)) (.v 5)) (.v 0)) (.v 6))
private noncomputable def tca510e658f6r162:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def tca510e658f6r163:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 8))
private noncomputable def tca510e658f6r164:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul (2) (.v 8))) (.v 9)) (.v 0))
private noncomputable def tca510e658f6r165:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def tca510e658f6r166:FQ.R:=.lt (.v 7) (.k 2)
private noncomputable def tca510e658f6r167:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 10)))
private noncomputable def tca510e658f6r168:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.v 3))
private noncomputable def tca510e658f6r169:FQ.R:=.ge (.v 10) (.k 0)
private noncomputable def tca510e658f6r170:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def tca510e658f6r171:FQ.R:=.ge (.v 10) (.k 2)
private noncomputable def tca510e658f6r172:FQ.R:=.le (.k 0) (.add (.v 0) (.v 3))
private noncomputable def tca510e658f6r173:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul (8) (.v 10)))
private noncomputable def tca510e658f6r174:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def tca510e658f6r175:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 1)) (.mul (2) (.v 4)))
private noncomputable def tca510e658f6r176:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (4) (.v 10)) (.mul (2) (.v 4))) (.v 1)) (.v 5))
private noncomputable def tca510e658f6r177:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 10)) (.k 2))
private noncomputable def tca510e658f6r178:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 10))
private noncomputable def tca510e658f6r179:FQ.R:=.lt (.v 8) (.k 2)
private noncomputable def tca510e658f6r180:FQ.R:=.ge (.v 8) (.k 2)
private noncomputable def tca510e658f6r181:FQ.R:=.lt (.v 10) (.k 3)
private noncomputable def tca510e658f6r182:FQ.R:=.ge (.v 4) (.k 9)
private noncomputable def tca510e658f6r183:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 10))))
private noncomputable def tca510e658f6r184:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def tca510e658f6r185:FQ.R:=.lt (.v 8) (.k 4)
private noncomputable def tca510e658f6r186:FQ.R:=.ge (.v 10) (.k 1)
private noncomputable def tca510e658f6r187:FQ.R:=.lt (.v 8) (.k 8)
private noncomputable def tca510e658f6r188:FQ.R:=.ge (.v 10) (.k 8)
private noncomputable def tca510e658f6r189:FQ.R:=.ge (.v 8) (.k 8)
private noncomputable def tca510e658f6r190:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def tca510e658f6r191:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 10)) (.v 1))
private noncomputable def tca510e658f6r192:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 7))) (.v 3))
private noncomputable def tca510e658f6r193:FQ.R:=.lt (.v 0) (.k 5)
private noncomputable def tca510e658f6r194:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 4)) (.v 5)) (.v 6)) (.v 1)) (.v 7))
private noncomputable def tca510e658f6r195:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 4)) (.mul (2) (.v 8)))
private noncomputable def tca510e658f6r196:FQ.R:=.le (.k 0) (.sub (.v 9) (.mul (8) (.v 10)))
private noncomputable def tca510e658f6r197:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 7) (.mul (2) (.v 9))) (.v 0)) (.v 1))
private noncomputable def tca510e658f6r198:FQ.R:=.lt (.v 8) (.k 5)
private noncomputable def tca510e658f6r199:FQ.R:=.lt (.v 3) (.k 6)
private noncomputable def tca510e658f6r200:FQ.R:=.ge (.v 6) (.k 10)
private noncomputable def tca510e658f6r201:FQ.R:=.ge (.v 1) (.k 11)
private noncomputable def tca510e658f6r202:FQ.R:=.lt (.v 3) (.k 23)
private noncomputable def tca510e658f6r203:FQ.R:=.ge (.v 3) (.k 23)
private noncomputable def tca510e658f6r204:FQ.R:=.lt (.v 1) (.k 12)
private noncomputable def tca510e658f6r205:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 1))) (.mul (2) (.v 2))) (.mul (5) (.v 5))) (.k 2)) (.mul (5) (.v 3)))
private noncomputable def tca510e658f6r206:FQ.R:=.ge (.v 4) (.k 27)
private noncomputable def tca510e658f6r207:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.sub (.v 10) (.v 11))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r208:FQ.R:=.le (.k 0) (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def tca510e658f6r209:FQ.R:=.le (.k 0) (.add (.v 9) (.k 1))
private noncomputable def tca510e658f6r210:FQ.R:=.lt (.sub (.v 10) (.v 11)) (.k 0)
private noncomputable def tca510e658f6r211:FQ.R:=.lt (.sub (.v 10) (.v 11)) (.neg (.k 1))
private noncomputable def tca510e658f6r212:FQ.R:=.ge (.v 7) (.k 1)
private noncomputable def tca510e658f6r213:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.k 1)) (.mul (2) (.v 3)))
private noncomputable def tca510e658f6r214:FQ.R:=.lt (.v 3) (.k 0)
private noncomputable def tca510e658f6r215:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul (2) (.v 0)) (.k 2)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def tca510e658f6r216:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul (2) (.sub (.v 10) (.v 11))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def tca510e658f6r217:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 2))
private noncomputable def tca510e658f6r218:FQ.R:=.ge (.sub (.v 10) (.v 11)) (.k 0)
private noncomputable def tca510e658f6r219:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 5)) (.v 3)) (.v 2))
private noncomputable def tca510e658f6r220:FQ.R:=.ge (.sub (.v 10) (.v 11)) (.k 1)
private noncomputable def tca510e658f6r221:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (8) (.v 11))))
private noncomputable def tca510e658f6r222:FQ.R:=.ge (.v 10) (.k 4)
private noncomputable def tca510e658f6r223:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def tca510e658f6r224:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.v 10)) (.mul (2) (.v 4))) (.v 3)) (.v 1))
private noncomputable def tca510e658f6r225:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 11)) (.k 2))
private noncomputable def tca510e658f6r226:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def tca510e658f6r227:FQ.R:=.ge (.v 11) (.k 3)
private noncomputable def tca510e658f6r228:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (4) (.v 11)) (.mul (2) (.v 4))) (.v 1)) (.v 5))
private noncomputable def tca510e658f6r229:FQ.R:=.lt (.v 11) (.k 8)
private noncomputable def tca510e658f6r230:FQ.R:=.ge (.v 10) (.k 3)
private noncomputable def tca510e658f6r231:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (8) (.v 10))))
private noncomputable def tca510e658f6r232:FQ.R:=.ge (.v 11) (.k 8)
private noncomputable def tca510e658f6r233:FQ.R:=.ge (.v 8) (.k 3)
private noncomputable def tca510e658f6r234:FQ.R:=.lt (.v 8) (.k 7)
private noncomputable def tca510e658f6r235:FQ.R:=.ge (.v 8) (.k 7)
private noncomputable def tca510e658f6r236:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 11))))
private noncomputable def tca510e658f6r237:FQ.R:=.lt (.v 11) (.k 3)
private noncomputable def tca510e658f6r238:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul (8) (.v 11)))
private noncomputable def tca510e658f6r239:FQ.R:=.ge (.v 11) (.k 2)
private noncomputable def tca510e658f6r240:FQ.R:=.lt (.v 0) (.k 10)
private noncomputable def tca510e658f6r241:FQ.R:=.lt (.v 0) (.k 11)
private noncomputable def tca510e658f6r242:FQ.R:=.ge (.v 10) (.k 6)
private noncomputable def tca510e658f6r243:FQ.R:=.ge (.v 8) (.k 0)
private noncomputable def tca510e658f6r244:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 11)) (.v 1))
private noncomputable def tca510e658f6r245:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def tca510e658f6r246:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.sub (.v 11) (.v 12))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r247:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 0) (.v 10)) (.mul (2) (.v 4))) (.mul (2) (.v 3)))
private noncomputable def tca510e658f6r248:FQ.R:=.lt (.sub (.v 11) (.v 12)) (.neg (.k 1))
private noncomputable def tca510e658f6r249:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul (2) (.sub (.v 11) (.v 12))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def tca510e658f6r250:FQ.R:=.ge (.sub (.v 11) (.v 12)) (.neg (.k 1))
private noncomputable def tca510e658f6r251:FQ.R:=.lt (.sub (.v 11) (.v 12)) (.k 0)
private noncomputable def tca510e658f6r252:FQ.R:=.le (.k 0) (.add (.sub (.mul (4) (.v 12)) (.sub (.v 10) (.v 11))) (.k 2))
private noncomputable def tca510e658f6r253:FQ.R:=.lt (.v 12) (.k 0)
private noncomputable def tca510e658f6r254:FQ.R:=.ge (.sub (.v 11) (.v 12)) (.k 0)
private noncomputable def tca510e658f6r255:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 10) (.v 11)) (.mul (4) (.v 12))) (.k 1))
private noncomputable def tca510e658f6r256:FQ.R:=.ge (.v 12) (.k 0)
private noncomputable def tca510e658f6r257:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (4) (.v 12)) (.mul (2) (.v 4))) (.v 1)) (.v 5))
private noncomputable def tca510e658f6r258:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 12)) (.k 2))
private noncomputable def tca510e658f6r259:FQ.R:=.ge (.v 12) (.k 8)
private noncomputable def tca510e658f6r260:FQ.R:=.ge (.v 0) (.k 3)
private noncomputable def tca510e658f6r261:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 7) (.mul (2) (.v 8))) (.v 0)) (.v 1))
private noncomputable def tca510e658f6r262:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 4)) (.mul (4) (.v 10)))
private noncomputable def tca510e658f6r263:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def tca510e658f6r264:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 11))
private noncomputable def tca510e658f6r265:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 6)) (.v 7)) (.mul (4) (.v 11))) (.mul (3) (.v 12))) (.v 9))
private noncomputable def tca510e658f6r266:FQ.R:=.le (.k 0) (.sub (.mul (4) (.v 11)) (.v 4))
private noncomputable def tca510e658f6r267:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 10))
private noncomputable def tca510e658f6r268:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 6)) (.v 7)) (.mul (4) (.v 10))) (.mul (3) (.v 12))) (.v 9))
private noncomputable def tca510e658f6r269:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 10)) (.v 11)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r270:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 10)) (.mul (2) (.v 12)))
private noncomputable def tca510e658f6r271:FQ.R:=.lt (.v 12) (.k 2)
private noncomputable def tca510e658f6r272:FQ.R:=.ge (.v 1) (.k 8)
private noncomputable def tca510e658f6r273:FQ.R:=.lt (.v 12) (.k 6)
private noncomputable def tca510e658f6r274:FQ.R:=.lt (.v 4) (.k 17)
private noncomputable def tca510e658f6r275:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul (2) (.v 11)) (.v 12)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def tca510e658f6r276:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def tca510e658f6r277:FQ.R:=.ge (.v 11) (.k 11)
private noncomputable def tca510e658f6r278:FQ.R:=.ge (.v 4) (.k 17)
private noncomputable def tca510e658f6r279:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 12)) (.v 1))
private noncomputable def tca510e658f6r280:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def tca510e658f6r281:FQ.R:=.lt (.v 10) (.k 6)
private noncomputable def tca510e658f6r282:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 11) (.v 12)) (.mul (4) (.v 13))) (.k 1))
private noncomputable def tca510e658f6r283:FQ.R:=.ge (.v 13) (.k 0)
private noncomputable def tca510e658f6r284:FQ.R:=.le (.k 0) (.add (.sub (.mul (4) (.v 13)) (.sub (.v 11) (.v 12))) (.k 2))
private noncomputable def tca510e658f6r285:FQ.R:=.lt (.v 13) (.k 0)
private noncomputable def tca510e658f6r286:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def tca510e658f6r287:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 11)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r288:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 11)) (.mul (2) (.v 13)))
private noncomputable def tca510e658f6r289:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def tca510e658f6r290:FQ.R:=.lt (.v 13) (.k 1)
private noncomputable def tca510e658f6r291:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 11)) (.mul (2) (.v 13)))
private noncomputable def tca510e658f6r292:FQ.R:=.ge (.v 13) (.k 1)
private noncomputable def tca510e658f6r293:FQ.R:=.ge (.v 13) (.k 2)
private noncomputable def tca510e658f6r294:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul (2) (.v 13)))
private noncomputable def tca510e658f6r295:FQ.R:=.ge (.v 13) (.k 3)
private noncomputable def tca510e658f6r296:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.mul (4) (.v 13))) (.k 2))
private noncomputable def tca510e658f6r297:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul (4) (.v 13)))
private noncomputable def tca510e658f6r298:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul (2) (.v 10)) (.v 11)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def tca510e658f6r299:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 10)) (.mul (2) (.v 12)))
private noncomputable def tca510e658f6r300:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (8) (.v 13))))
private noncomputable def tca510e658f6r301:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def tca510e658f6r302:FQ.R:=.ge (.v 12) (.k 5)
private noncomputable def tca510e658f6r303:FQ.R:=.lt (.v 13) (.k 3)
private noncomputable def tca510e658f6r304:FQ.R:=.ge (.v 13) (.k 5)
private noncomputable def tca510e658f6r305:FQ.R:=.lt (.v 11) (.k 11)
private noncomputable def tca510e658f6r306:FQ.R:=.ge (.v 13) (.k 6)
private noncomputable def tca510e658f6r307:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 13)) (.v 1))
private noncomputable def tca510e658f6r308:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private noncomputable def tca510e658f6r309:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.sub (.v 12) (.v 13))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r310:FQ.R:=.le (.k 0) (.add (.sub (.mul (4) (.v 14)) (.sub (.v 12) (.v 13))) (.k 2))
private noncomputable def tca510e658f6r311:FQ.R:=.lt (.v 14) (.k 0)
private noncomputable def tca510e658f6r312:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul (2) (.v 12)) (.v 13)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def tca510e658f6r313:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 12)) (.mul (2) (.v 14)))
private noncomputable def tca510e658f6r314:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul (2) (.v 14)))
private noncomputable def tca510e658f6r315:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def tca510e658f6r316:FQ.R:=.ge (.v 14) (.k 3)
private noncomputable def tca510e658f6r317:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul (4) (.v 14)))
private noncomputable def tca510e658f6r318:FQ.R:=.ge (.v 14) (.k 2)
private noncomputable def tca510e658f6r319:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (8) (.v 14))))
private noncomputable def tca510e658f6r320:FQ.R:=.lt (.v 14) (.k 2)
private noncomputable def tca510e658f6r321:FQ.R:=.le (.k 0) (.sub (.mul (4) (.v 14)) (.v 11))
private noncomputable def tca510e658f6r322:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 11)))
private noncomputable def tca510e658f6r323:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 12)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tca510e658f6r324:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 12)) (.mul (2) (.v 14)))
private noncomputable def tca510e658f6r325:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def tca510e658f6r326:FQ.R:=.lt (.v 14) (.k 5)
private noncomputable def tca510e658f6r327:FQ.R:=.ge (.v 11) (.k 6)
private noncomputable def tca510e658f6r328:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul (8) (.v 14)))
private noncomputable def tca510e658f6r329:FQ.R:=.lt (.v 13) (.k 8)
private noncomputable def tca510e658f6r330:FQ.R:=.lt (.v 8) (.k 0)
private noncomputable def tca510e658f6r331:FQ.R:=.lt (.v 14) (.k 4)
private noncomputable def tca510e658f6r332:FQ.R:=.ge (.v 13) (.k 8)
private noncomputable def tca510e658f6r333:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 14)) (.v 1))
private noncomputable def tca510e658f6r334:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private noncomputable def tca510e658f6r335:FQ.R:=.lt (.v 13) (.k 2)
private noncomputable def tca510e658f6r336:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul (8) (.v 13)))
private noncomputable def tca510e658f6r337:FQ.R:=.lt (.v 12) (.k 3)
private noncomputable def tca510e658f6r338:FQ.R:=.lt (.v 10) (.k 7)
private noncomputable def tca510e658f6r339:FQ.R:=.ge (.v 12) (.k 3)
private noncomputable def tca510e658f6r340:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 14)) (.v 1)))
private noncomputable def tca510e658f6r341:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def tca510e658f6r342:FQ.R:=.ge (.v 11) (.k 7)
private noncomputable def tca510e658f6r343:FQ.R:=.lt (.v 12) (.k 5)
private noncomputable def tca510e658f6r344:FQ.R:=.lt (.v 1) (.k 11)
private noncomputable def tca510e658f6r345:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul (2) (.v 12)))
private noncomputable def tca510e658f6r346:FQ.R:=.ge (.v 12) (.k 6)
private noncomputable def tca510e658f6r347:FQ.R:=.lt (.v 11) (.k 5)
private noncomputable def tca510e658f6r348:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 13)) (.v 1)))
private noncomputable def tca510e658f6r349:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def tca510e658f6r350:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.mul (4) (.v 14))) (.k 2))
private noncomputable def tca510e658f6r351:FQ.R:=.ge (.v 14) (.k 1)
private noncomputable def tca510e658f6r352:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul (4) (.v 14)))
private noncomputable def tca510e658f6r353:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 15)) (.v 1))
private noncomputable def tca510e658f6r354:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 1))
private noncomputable def tca510e658f6r355:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 15)) (.v 1)))
private noncomputable def tca510e658f6r356:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def tca510e658f6r357:FQ.R:=.lt (.v 14) (.k 3)
@[reducible] private noncomputable def tca510e658f6c0:List FQ.C:=[⟨[tca510e658f6r0,tca510e658f6r1],[1,1]⟩,⟨[tca510e658f6r2,tca510e658f6r3],[1,1]⟩,⟨[tca510e658f6r4,tca510e658f6r5],[1,1]⟩,⟨[tca510e658f6r2,tca510e658f6r6],[1,1]⟩]
private theorem tca510e658f6k0:FQ.allOk 1 tca510e658f6c0=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c1:List FQ.C:=[⟨[tca510e658f6r7,tca510e658f6r8,tca510e658f6r9],[1,1,8]⟩,⟨[tca510e658f6r10,tca510e658f6r2,tca510e658f6r11],[1,1,4]⟩,⟨[tca510e658f6r12,tca510e658f6r2,tca510e658f6r13],[1,1,2]⟩,⟨[tca510e658f6r14,tca510e658f6r15],[1,1]⟩,⟨[tca510e658f6r16,tca510e658f6r17,tca510e658f6r18],[1,1,8]⟩,⟨[tca510e658f6r7,tca510e658f6r4,tca510e658f6r9],[1,1,8]⟩,⟨[tca510e658f6r19,tca510e658f6r20,tca510e658f6r21],[1,4,1]⟩,⟨[tca510e658f6r7,tca510e658f6r9,tca510e658f6r8],[1,8,1]⟩]
private theorem tca510e658f6k1:FQ.allOk 2 tca510e658f6c1=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c2:List FQ.C:=[⟨[tca510e658f6r22,tca510e658f6r23,tca510e658f6r24,tca510e658f6r25],[1,1,1,2]⟩,⟨[tca510e658f6r22,tca510e658f6r23,tca510e658f6r26,tca510e658f6r27],[1,1,1,2]⟩,⟨[tca510e658f6r22,tca510e658f6r0,tca510e658f6r23,tca510e658f6r27],[1,1,1,2]⟩,⟨[tca510e658f6r28,tca510e658f6r29,tca510e658f6r30],[1,1,4]⟩,⟨[tca510e658f6r31,tca510e658f6r32,tca510e658f6r25],[1,1,4]⟩,⟨[tca510e658f6r33,tca510e658f6r34,tca510e658f6r35,tca510e658f6r36],[1,1,4,2]⟩,⟨[tca510e658f6r12,tca510e658f6r37,tca510e658f6r13,tca510e658f6r27],[1,1,2,4]⟩,⟨[tca510e658f6r22,tca510e658f6r23,tca510e658f6r38,tca510e658f6r39],[1,1,1,2]⟩]
private theorem tca510e658f6k2:FQ.allOk 3 tca510e658f6c2=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c3:List FQ.C:=[⟨[tca510e658f6r22,tca510e658f6r40,tca510e658f6r41,tca510e658f6r23,tca510e658f6r42],[1,1,1,1,2]⟩]
private theorem tca510e658f6k3:FQ.allOk 4 tca510e658f6c3=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c4:List FQ.C:=[⟨[tca510e658f6r24,tca510e658f6r43,tca510e658f6r44,tca510e658f6r45,tca510e658f6r46,tca510e658f6r47],[1,2,3,1,7,5]⟩,⟨[tca510e658f6r48,tca510e658f6r49,tca510e658f6r50],[1,1,2]⟩,⟨[tca510e658f6r51,tca510e658f6r52,tca510e658f6r32],[1,1,2]⟩]
private theorem tca510e658f6k4:FQ.allOk 5 tca510e658f6c4=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c5:List FQ.C:=[⟨[tca510e658f6r48,tca510e658f6r53,tca510e658f6r54,tca510e658f6r55,tca510e658f6r56],[1,1,2,1,8]⟩,⟨[tca510e658f6r51,tca510e658f6r57,tca510e658f6r58,tca510e658f6r32,tca510e658f6r59,tca510e658f6r27],[2,1,1,4,2,2]⟩,⟨[tca510e658f6r22,tca510e658f6r40,tca510e658f6r60,tca510e658f6r61,tca510e658f6r23,tca510e658f6r59,tca510e658f6r62],[1,2,1,4,1,1,2]⟩,⟨[tca510e658f6r24,tca510e658f6r63,tca510e658f6r64,tca510e658f6r65,tca510e658f6r59,tca510e658f6r35,tca510e658f6r66],[1,1,4,1,3,1,3]⟩,⟨[tca510e658f6r24,tca510e658f6r63,tca510e658f6r64,tca510e658f6r67,tca510e658f6r65,tca510e658f6r68,tca510e658f6r35],[1,1,7,3,1,3,1]⟩,⟨[tca510e658f6r24,tca510e658f6r63,tca510e658f6r64,tca510e658f6r65,tca510e658f6r59,tca510e658f6r66,tca510e658f6r35],[1,1,4,1,3,3,1]⟩]
private theorem tca510e658f6k5:FQ.allOk 6 tca510e658f6c5=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c6:List FQ.C:=[⟨[tca510e658f6r22,tca510e658f6r69,tca510e658f6r70,tca510e658f6r23,tca510e658f6r71,tca510e658f6r27],[1,1,1,1,2,2]⟩,⟨[tca510e658f6r51,tca510e658f6r72,tca510e658f6r73,tca510e658f6r74,tca510e658f6r58,tca510e658f6r32,tca510e658f6r25],[2,2,1,2,1,4,2]⟩,⟨[tca510e658f6r22,tca510e658f6r75,tca510e658f6r76,tca510e658f6r23,tca510e658f6r77,tca510e658f6r59,tca510e658f6r27,tca510e658f6r78],[1,1,1,1,2,1,2,8]⟩,⟨[tca510e658f6r24,tca510e658f6r79,tca510e658f6r80,tca510e658f6r81,tca510e658f6r82,tca510e658f6r83,tca510e658f6r84,tca510e658f6r85],[1,2,1,1,5,1,16,3]⟩]
private theorem tca510e658f6k6:FQ.allOk 7 tca510e658f6c6=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c7:List FQ.C:=[⟨[tca510e658f6r48,tca510e658f6r64,tca510e658f6r54,tca510e658f6r82,tca510e658f6r86,tca510e658f6r87,tca510e658f6r55,tca510e658f6r56],[1,1,2,1,1,1,1,8]⟩,⟨[tca510e658f6r22,tca510e658f6r69,tca510e658f6r70,tca510e658f6r88,tca510e658f6r23,tca510e658f6r89,tca510e658f6r62],[1,1,1,2,1,8,2]⟩,⟨[tca510e658f6r90,tca510e658f6r91,tca510e658f6r64,tca510e658f6r92,tca510e658f6r93,tca510e658f6r94,tca510e658f6r58,tca510e658f6r35,tca510e658f6r95],[1,1,1,1,3,1,8,2,3]⟩,⟨[tca510e658f6r24,tca510e658f6r96,tca510e658f6r97,tca510e658f6r98,tca510e658f6r99,tca510e658f6r100,tca510e658f6r101,tca510e658f6r102,tca510e658f6r103],[1,3,1,1,5,2,1,3,6]⟩,⟨[tca510e658f6r24,tca510e658f6r104,tca510e658f6r105,tca510e658f6r106,tca510e658f6r107,tca510e658f6r108,tca510e658f6r109,tca510e658f6r110,tca510e658f6r111],[1,1,2,2,1,1,1,4,2]⟩,⟨[tca510e658f6r112,tca510e658f6r113,tca510e658f6r114,tca510e658f6r115,tca510e658f6r116,tca510e658f6r117,tca510e658f6r118,tca510e658f6r119,tca510e658f6r120],[5,5,1,2,5,10,4,5,1]⟩,⟨[tca510e658f6r22,tca510e658f6r75,tca510e658f6r121,tca510e658f6r122,tca510e658f6r123,tca510e658f6r23,tca510e658f6r116,tca510e658f6r39,tca510e658f6r78],[9,6,5,1,5,7,5,18,48]⟩]
private theorem tca510e658f6k7:FQ.allOk 8 tca510e658f6c7=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c8:List FQ.C:=[⟨[tca510e658f6r24,tca510e658f6r124,tca510e658f6r82,tca510e658f6r125,tca510e658f6r99,tca510e658f6r126,tca510e658f6r127,tca510e658f6r128,tca510e658f6r129],[1,2,2,1,1,1,1,4,2]⟩,⟨[tca510e658f6r112,tca510e658f6r130,tca510e658f6r113,tca510e658f6r82,tca510e658f6r99,tca510e658f6r131,tca510e658f6r132,tca510e658f6r133,tca510e658f6r134,tca510e658f6r120],[1,2,1,1,4,1,4,3,3,1]⟩]
private theorem tca510e658f6k8:FQ.allOk 9 tca510e658f6c8=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c9:List FQ.C:=[⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r137,tca510e658f6r138,tca510e658f6r139,tca510e658f6r140,tca510e658f6r141,tca510e658f6r102,tca510e658f6r11,tca510e658f6r3],[1,4960,1384,1123,4680,538,1464,1560,4000,2440,1560]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r137,tca510e658f6r138,tca510e658f6r142,tca510e658f6r140,tca510e658f6r141,tca510e658f6r102,tca510e658f6r11,tca510e658f6r3],[1,4960,1384,1123,4680,538,388,1560,4000,1364,2636]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r141,tca510e658f6r144,tca510e658f6r102,tca510e658f6r11,tca510e658f6r145,tca510e658f6r146],[1,1384,1076,1123,4680,1560,463,4000,1439,4034,2098]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r143,tca510e658f6r147,tca510e658f6r148,tca510e658f6r149,tca510e658f6r150,tca510e658f6r102,tca510e658f6r151,tca510e658f6r152],[1,1936,458,1076,2681,1902,1560,976,4000,246,926]⟩,⟨[tca510e658f6r135,tca510e658f6r82,tca510e658f6r153,tca510e658f6r154,tca510e658f6r99,tca510e658f6r155,tca510e658f6r102,tca510e658f6r152,tca510e658f6r11,tca510e658f6r156,tca510e658f6r157],[3,1654,3028,1614,9184,4680,12000,5806,7120,1755,8346]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r153,tca510e658f6r138,tca510e658f6r155,tca510e658f6r102,tca510e658f6r152,tca510e658f6r145,tca510e658f6r11,tca510e658f6r156,tca510e658f6r158],[1,376,82,648,1560,4000,1008,2944,1984,1123,1076]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r159,tca510e658f6r138,tca510e658f6r155,tca510e658f6r102,tca510e658f6r11,tca510e658f6r156,tca510e658f6r158,tca510e658f6r3],[1,4960,1384,926,4680,1560,4000,976,1123,1076,3024]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r147,tca510e658f6r153,tca510e658f6r154,tca510e658f6r155,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r160],[1,1608,376,861,82,1984,1560,648,4000,1008,2892]⟩,⟨[tca510e658f6r22,tca510e658f6r161,tca510e658f6r162,tca510e658f6r163,tca510e658f6r64,tca510e658f6r164,tca510e658f6r165,tca510e658f6r23,tca510e658f6r132,tca510e658f6r166,tca510e658f6r42],[2,1,2,2,1,1,1,2,1,4,4]⟩]
private theorem tca510e658f6k9:FQ.allOk 10 tca510e658f6c9=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c10:List FQ.C:=[⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r137,tca510e658f6r168,tca510e658f6r138,tca510e658f6r139,tca510e658f6r141,tca510e658f6r152,tca510e658f6r169,tca510e658f6r66],[1,2716,604,4000,1123,684,1560,538,1560,780,8000,2244]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r137,tca510e658f6r138,tca510e658f6r142,tca510e658f6r141,tca510e658f6r151,tca510e658f6r152,tca510e658f6r169,tca510e658f6r66],[1,2324,996,4000,1123,3128,538,1560,1860,388,8000,2636]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r143,tca510e658f6r137,tca510e658f6r170,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r152,tca510e658f6r171],[1,2862,335,1902,1076,1123,123,484,1560,2098,1049,3804]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r143,tca510e658f6r137,tca510e658f6r172,tca510e658f6r149,tca510e658f6r102,tca510e658f6r152,tca510e658f6r116,tca510e658f6r171],[1,2944,376,1902,1076,1123,82,1560,2098,1008,648,3804]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r143,tca510e658f6r173,tca510e658f6r174,tca510e658f6r175,tca510e658f6r149,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r171],[1,3346,335,1076,902,1779,123,1560,484,4000,1049,7216]⟩,⟨[tca510e658f6r135,tca510e658f6r147,tca510e658f6r153,tca510e658f6r176,tca510e658f6r154,tca510e658f6r99,tca510e658f6r177,tca510e658f6r178,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r1],[1,3059,458,1822,538,1024,1560,5728,168,4000,1384,1128]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r147,tca510e658f6r153,tca510e658f6r176,tca510e658f6r154,tca510e658f6r177,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r179],[1,1608,376,1251,82,390,1594,1560,648,4000,1008,2112]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r147,tca510e658f6r153,tca510e658f6r176,tca510e658f6r177,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r180,tca510e658f6r181],[1,1608,376,2845,82,1984,1560,648,4000,1008,1076,6376]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r153,tca510e658f6r176,tca510e658f6r177,tca510e658f6r178,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r180,tca510e658f6r182],[1,1608,376,82,1984,1560,6376,648,4000,1008,1076,2845]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r147,tca510e658f6r159,tca510e658f6r176,tca510e658f6r154,tca510e658f6r177,tca510e658f6r178,tca510e658f6r150,tca510e658f6r102,tca510e658f6r3,tca510e658f6r145],[1,1384,291,926,438,538,1560,192,4680,4000,3024,8664]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r183,tca510e658f6r147,tca510e658f6r159,tca510e658f6r138,tca510e658f6r154,tca510e658f6r155,tca510e658f6r102,tca510e658f6r184,tca510e658f6r185,tca510e658f6r146],[1,1384,3984,3837,926,4680,4960,1560,7984,7968,8844,3024]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r153,tca510e658f6r138,tca510e658f6r154,tca510e658f6r155,tca510e658f6r102,tca510e658f6r152,tca510e658f6r186,tca510e658f6r156],[1,2406,376,1446,82,648,538,1560,2554,1008,2892,585]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r159,tca510e658f6r138,tca510e658f6r154,tca510e658f6r177,tca510e658f6r102,tca510e658f6r152,tca510e658f6r187,tca510e658f6r146,tca510e658f6r145,tca510e658f6r188],[1,1237,779,4092,1123,1560,4000,147,1170,2583,3543,1560]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r159,tca510e658f6r138,tca510e658f6r176,tca510e658f6r154,tca510e658f6r177,tca510e658f6r102,tca510e658f6r189,tca510e658f6r146,tca510e658f6r145,tca510e658f6r11],[1,1384,926,4680,390,343,1560,4000,390,3024,4227,243]⟩,⟨[tca510e658f6r135,tca510e658f6r190,tca510e658f6r143,tca510e658f6r147,tca510e658f6r82,tca510e658f6r191,tca510e658f6r192,tca510e658f6r99,tca510e658f6r141,tca510e658f6r102,tca510e658f6r152,tca510e658f6r193],[2,2734,2152,3222,1283,2734,535,8984,3120,8000,4051,3906]⟩,⟨[tca510e658f6r24,tca510e658f6r96,tca510e658f6r194,tca510e658f6r195,tca510e658f6r196,tca510e658f6r72,tca510e658f6r197,tca510e658f6r102,tca510e658f6r198,tca510e658f6r199,tca510e658f6r171,tca510e658f6r200],[1,2,1,2,2,1,1,2,4,4,16,1]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r143,tca510e658f6r191,tca510e658f6r192,tca510e658f6r149,tca510e658f6r99,tca510e658f6r152,tca510e658f6r27,tca510e658f6r201],[2,4847,670,1123,2152,1123,877,3120,2540,2098,8000,927]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r190,tca510e658f6r143,tca510e658f6r191,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r117,tca510e658f6r202,tca510e658f6r145,tca510e658f6r201],[2,2768,1123,2152,1123,9360,3120,8000,4196,2975,9920,2681]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r190,tca510e658f6r143,tca510e658f6r191,tca510e658f6r192,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r117,tca510e658f6r203,tca510e658f6r204],[2,2768,1123,2152,1123,9920,3120,30320,8000,4196,6945,17159]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r143,tca510e658f6r191,tca510e658f6r192,tca510e658f6r205,tca510e658f6r149,tca510e658f6r102,tca510e658f6r152,tca510e658f6r206],[3,5863,1005,3092,3228,3092,363,472,4680,11056,3147,927]⟩]
private theorem tca510e658f6k10:FQ.allOk 11 tca510e658f6c10=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c11:List FQ.C:=[⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r207,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r208,tca510e658f6r209,tca510e658f6r102,tca510e658f6r152,tca510e658f6r210],[1,2944,376,3886,1076,1123,648,1984,1560,4000,1008,7772]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r207,tca510e658f6r143,tca510e658f6r137,tca510e658f6r170,tca510e658f6r209,tca510e658f6r102,tca510e658f6r151,tca510e658f6r152,tca510e658f6r211],[1,960,214,1902,1076,1123,2146,1560,4000,1660,1170,3804]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r207,tca510e658f6r143,tca510e658f6r137,tca510e658f6r170,tca510e658f6r82,tca510e658f6r209,tca510e658f6r102,tca510e658f6r152,tca510e658f6r212,tca510e658f6r210],[1,344,1902,1076,1123,2976,616,1560,4000,2000,3320,3804]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r207,tca510e658f6r143,tca510e658f6r137,tca510e658f6r172,tca510e658f6r209,tca510e658f6r102,tca510e658f6r152,tca510e658f6r116,tca510e658f6r211],[1,2944,376,1902,1076,1123,1984,1560,4000,1008,648,3804]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r207,tca510e658f6r143,tca510e658f6r137,tca510e658f6r213,tca510e658f6r149,tca510e658f6r150,tca510e658f6r102,tca510e658f6r210,tca510e658f6r214],[1,9640,1384,1902,1076,1123,4000,1560,4680,4000,3804,7024]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r207,tca510e658f6r143,tca510e658f6r137,tca510e658f6r215,tca510e658f6r149,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r210],[1,3592,376,3886,1076,1123,1984,1560,648,4000,1008,7772]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r216,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r217,tca510e658f6r149,tca510e658f6r144,tca510e658f6r102,tca510e658f6r218,tca510e658f6r59],[1,1384,2098,1076,1123,4680,4976,1560,4000,4000,4196,3040]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r216,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r149,tca510e658f6r219,tca510e658f6r102,tca510e658f6r11,tca510e658f6r220],[1,1936,1384,2098,1076,1123,4680,1560,3024,976,976,4196]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r216,tca510e658f6r137,tca510e658f6r138,tca510e658f6r139,tca510e658f6r219,tca510e658f6r141,tca510e658f6r102,tca510e658f6r11,tca510e658f6r218],[1,1936,1384,1560,1123,4680,538,3024,1560,976,976,3120]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r216,tca510e658f6r137,tca510e658f6r138,tca510e658f6r142,tca510e658f6r219,tca510e658f6r141,tca510e658f6r102,tca510e658f6r11,tca510e658f6r218],[1,1936,1384,2636,1123,4680,538,3024,1560,976,976,5272]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r143,tca510e658f6r221,tca510e658f6r175,tca510e658f6r149,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r222,tca510e658f6r223],[1,3346,335,1779,1076,877,123,1560,484,2221,1049,3558,7016]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r147,tca510e658f6r159,tca510e658f6r224,tca510e658f6r154,tca510e658f6r225,tca510e658f6r102,tca510e658f6r226,tca510e658f6r151,tca510e658f6r152],[1,1788,214,780,975,536,780,538,1560,4000,48,294,1170]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r153,tca510e658f6r225,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r171,tca510e658f6r180,tca510e658f6r156,tca510e658f6r227],[1,3592,376,1984,82,1560,648,2016,1008,3968,1076,1123,1560]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r221,tca510e658f6r153,tca510e658f6r138,tca510e658f6r154,tca510e658f6r155,tca510e658f6r152,tca510e658f6r169,tca510e658f6r66,tca510e658f6r223],[1,2406,376,4000,585,82,648,538,1560,1008,8000,2554,4680]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r173,tca510e658f6r153,tca510e658f6r138,tca510e658f6r228,tca510e658f6r154,tca510e658f6r225,tca510e658f6r102,tca510e658f6r152,tca510e658f6r171,tca510e658f6r229],[1,960,376,2307,82,648,1446,538,1560,4000,1008,18456,4224]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r173,tca510e658f6r153,tca510e658f6r138,tca510e658f6r228,tca510e658f6r154,tca510e658f6r225,tca510e658f6r102,tca510e658f6r152,tca510e658f6r187,tca510e658f6r230],[1,960,376,1251,82,648,390,1594,1560,4000,1008,2112,10008]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r231,tca510e658f6r159,tca510e658f6r138,tca510e658f6r225,tca510e658f6r102,tca510e658f6r189,tca510e658f6r3,tca510e658f6r181,tca510e658f6r11,tca510e658f6r232],[1,4960,1384,1123,926,4680,1560,4000,1076,3024,8984,976,1560]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r173,tca510e658f6r159,tca510e658f6r138,tca510e658f6r228,tca510e658f6r154,tca510e658f6r225,tca510e658f6r102,tca510e658f6r3,tca510e658f6r230,tca510e658f6r11],[1,4032,1384,195,926,4680,390,538,1560,4000,3024,1560,48]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r221,tca510e658f6r153,tca510e658f6r155,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r186,tca510e658f6r233,tca510e658f6r223],[1,3592,376,1984,1123,82,1560,648,2016,1008,3968,1076,8984]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r173,tca510e658f6r153,tca510e658f6r228,tca510e658f6r154,tca510e658f6r225,tca510e658f6r102,tca510e658f6r152,tca510e658f6r116,tca510e658f6r234,tca510e658f6r171],[1,960,376,1251,82,390,1594,1560,4000,1008,648,2112,10008]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r173,tca510e658f6r153,tca510e658f6r228,tca510e658f6r225,tca510e658f6r102,tca510e658f6r152,tca510e658f6r116,tca510e658f6r235,tca510e658f6r229,tca510e658f6r171],[1,960,376,2845,82,1984,1560,4000,1008,648,1076,6376,22760]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r190,tca510e658f6r236,tca510e658f6r143,tca510e658f6r147,tca510e658f6r191,tca510e658f6r192,tca510e658f6r99,tca510e658f6r141,tca510e658f6r102,tca510e658f6r237,tca510e658f6r6],[1,1384,4034,12052,1076,6945,4034,4960,15160,1560,16052,24104,2098]⟩,⟨[tca510e658f6r135,tca510e658f6r190,tca510e658f6r143,tca510e658f6r238,tca510e658f6r82,tca510e658f6r191,tca510e658f6r149,tca510e658f6r99,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r193,tca510e658f6r239],[1,1902,1076,2681,1444,1902,1560,8772,2140,4000,2828,3558,21448]⟩,⟨[tca510e658f6r135,tca510e658f6r190,tca510e658f6r143,tca510e658f6r238,tca510e658f6r82,tca510e658f6r191,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r239,tca510e658f6r201,tca510e658f6r240],[3,3566,3228,3763,2192,3566,4680,11336,12000,6344,30104,2140,6394]⟩,⟨[tca510e658f6r135,tca510e658f6r190,tca510e658f6r143,tca510e658f6r238,tca510e658f6r82,tca510e658f6r191,tca510e658f6r149,tca510e658f6r99,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r241,tca510e658f6r227],[1,1902,1076,2681,1444,1902,1560,8772,2140,4000,2828,3558,21448]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r143,tca510e658f6r221,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r152,tca510e658f6r203,tca510e658f6r242,tca510e658f6r237],[1,2862,335,1902,1076,1123,484,1560,2098,1049,123,3804,8984]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r238,tca510e658f6r191,tca510e658f6r192,tca510e658f6r205,tca510e658f6r149,tca510e658f6r102,tca510e658f6r152,tca510e658f6r227,tca510e658f6r243],[3,5863,1005,3092,927,3092,363,472,4680,11056,3147,7416,3228]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r143,tca510e658f6r173,tca510e658f6r244,tca510e658f6r192,tca510e658f6r205,tca510e658f6r245,tca510e658f6r149,tca510e658f6r102,tca510e658f6r152,tca510e658f6r230],[3,5863,1005,3228,927,3092,363,472,3092,4680,11056,3147,7416]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r143,tca510e658f6r244,tca510e658f6r192,tca510e658f6r245,tca510e658f6r141,tca510e658f6r102,tca510e658f6r152,tca510e658f6r230,tca510e658f6r156],[1,2741,335,1416,1076,244,121,244,1560,2584,1049,2832,635]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r143,tca510e658f6r244,tca510e658f6r192,tca510e658f6r205,tca510e658f6r245,tca510e658f6r209,tca510e658f6r102,tca510e658f6r152,tca510e658f6r242],[6,13271,2010,2781,6456,4639,726,635,4639,9360,19949,6294,5562]⟩]
private theorem tca510e658f6k11:FQ.allOk 12 tca510e658f6c11=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c12:List FQ.C:=[⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r246,tca510e658f6r143,tca510e658f6r170,tca510e658f6r247,tca510e658f6r209,tca510e658f6r102,tca510e658f6r151,tca510e658f6r152,tca510e658f6r248],[2,3043,428,1123,3804,2152,2046,1123,3120,8000,2197,2340,7608]⟩,⟨[tca510e658f6r135,tca510e658f6r167,tca510e658f6r249,tca510e658f6r143,tca510e658f6r137,tca510e658f6r82,tca510e658f6r99,tca510e658f6r209,tca510e658f6r102,tca510e658f6r152,tca510e658f6r250,tca510e658f6r1,tca510e658f6r186],[3,9272,3566,3228,3369,2192,11336,4680,2728,6344,7132,9960,18544]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r246,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r209,tca510e658f6r102,tca510e658f6r3,tca510e658f6r251,tca510e658f6r186],[1,4960,1384,976,926,1076,1123,4680,1560,3024,3024,1852,1952]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r207,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r208,tca510e658f6r149,tca510e658f6r252,tca510e658f6r102,tca510e658f6r152,tca510e658f6r253],[1,2944,376,3886,1076,1123,648,1984,1560,7772,4000,1008,31088]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r249,tca510e658f6r143,tca510e658f6r137,tca510e658f6r140,tca510e658f6r209,tca510e658f6r116,tca510e658f6r186,tca510e658f6r250],[1,4960,1384,4000,2098,1076,1123,3024,1560,4680,8000,4196]⟩,⟨[tca510e658f6r135,tca510e658f6r167,tca510e658f6r249,tca510e658f6r143,tca510e658f6r137,tca510e658f6r82,tca510e658f6r99,tca510e658f6r209,tca510e658f6r102,tca510e658f6r152,tca510e658f6r1,tca510e658f6r186,tca510e658f6r250],[3,9272,3566,3228,3369,2192,11336,4680,2728,6344,9960,18544,7132]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r246,tca510e658f6r143,tca510e658f6r137,tca510e658f6r209,tca510e658f6r102,tca510e658f6r3,tca510e658f6r251,tca510e658f6r186,tca510e658f6r116],[1,4960,1384,976,926,1076,1123,1560,3024,3024,1852,1952,4680]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r249,tca510e658f6r137,tca510e658f6r138,tca510e658f6r139,tca510e658f6r149,tca510e658f6r144,tca510e658f6r102,tca510e658f6r254,tca510e658f6r186],[1,1936,1384,2488,1560,1123,4680,538,1560,1512,1512,3120,4976]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r249,tca510e658f6r137,tca510e658f6r138,tca510e658f6r142,tca510e658f6r149,tca510e658f6r144,tca510e658f6r102,tca510e658f6r254,tca510e658f6r186],[1,1936,1384,2488,2636,1123,4680,538,1560,1512,1512,5272,4976]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r216,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r140,tca510e658f6r149,tca510e658f6r255,tca510e658f6r102,tca510e658f6r11,tca510e658f6r256],[1,4960,1384,2098,1076,1123,4680,3024,1560,4196,4000,4000,16784]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r216,tca510e658f6r143,tca510e658f6r137,tca510e658f6r138,tca510e658f6r149,tca510e658f6r255,tca510e658f6r144,tca510e658f6r102,tca510e658f6r11,tca510e658f6r145,tca510e658f6r256],[1,1384,2098,1076,1123,4680,1560,4196,1512,4000,2488,1936,16784]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r249,tca510e658f6r137,tca510e658f6r140,tca510e658f6r139,tca510e658f6r149,tca510e658f6r150,tca510e658f6r254,tca510e658f6r186],[1,9640,1384,4000,1560,1123,3024,538,1560,4680,3120,8000]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r249,tca510e658f6r137,tca510e658f6r140,tca510e658f6r142,tca510e658f6r149,tca510e658f6r150,tca510e658f6r254,tca510e658f6r186],[1,9640,1384,4000,2636,1123,3024,538,1560,4680,5272,8000]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r238,tca510e658f6r153,tca510e658f6r138,tca510e658f6r257,tca510e658f6r154,tca510e658f6r258,tca510e658f6r152,tca510e658f6r169,tca510e658f6r66,tca510e658f6r239],[1,2016,376,4000,195,82,648,390,538,1560,1008,8000,2944,1560]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r221,tca510e658f6r153,tca510e658f6r138,tca510e658f6r154,tca510e658f6r258,tca510e658f6r102,tca510e658f6r152,tca510e658f6r186,tca510e658f6r237,tca510e658f6r259],[1,2406,376,1446,585,82,648,538,1560,2554,1008,2892,4680,1560]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r221,tca510e658f6r153,tca510e658f6r258,tca510e658f6r102,tca510e658f6r152,tca510e658f6r116,tca510e658f6r235,tca510e658f6r259,tca510e658f6r237,tca510e658f6r186],[1,2944,376,1984,1123,82,1560,2016,1008,648,1076,1560,8984,3968]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r238,tca510e658f6r153,tca510e658f6r257,tca510e658f6r154,tca510e658f6r258,tca510e658f6r102,tca510e658f6r152,tca510e658f6r116,tca510e658f6r227,tca510e658f6r186],[1,2016,376,1056,195,82,390,538,1560,2944,1008,648,1560,2112]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r238,tca510e658f6r159,tca510e658f6r257,tca510e658f6r154,tca510e658f6r258,tca510e658f6r150,tca510e658f6r102,tca510e658f6r186,tca510e658f6r239,tca510e658f6r260],[1,8712,1384,48,195,926,390,538,1560,4680,3952,96,1560,3024]⟩,⟨[tca510e658f6r24,tca510e658f6r96,tca510e658f6r194,tca510e658f6r163,tca510e658f6r72,tca510e658f6r141,tca510e658f6r261,tca510e658f6r262,tca510e658f6r263,tca510e658f6r264,tca510e658f6r102,tca510e658f6r265,tca510e658f6r103,tca510e658f6r184],[3,5,2,6,2,1,3,4,7,3,5,1,10,16]⟩,⟨[tca510e658f6r24,tca510e658f6r96,tca510e658f6r194,tca510e658f6r163,tca510e658f6r72,tca510e658f6r141,tca510e658f6r261,tca510e658f6r190,tca510e658f6r266,tca510e658f6r267,tca510e658f6r102,tca510e658f6r268,tca510e658f6r103,tca510e658f6r223],[3,5,2,6,2,1,3,7,4,3,5,1,10,16]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r269,tca510e658f6r270,tca510e658f6r143,tca510e658f6r263,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r6,tca510e658f6r156,tca510e658f6r271,tca510e658f6r272],[1,4960,1384,926,1852,1076,926,4680,1560,4000,3024,1123,3704,976]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r269,tca510e658f6r270,tca510e658f6r143,tca510e658f6r263,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r273,tca510e658f6r274,tca510e658f6r38,tca510e658f6r201],[1,4960,1384,926,1852,1076,926,4680,1560,4000,3704,1123,3024,976]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r275,tca510e658f6r143,tca510e658f6r276,tca510e658f6r191,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r202,tca510e658f6r277,tca510e658f6r278],[1,4960,1384,4000,2098,1076,2098,4000,4680,1560,4000,7024,4196,6877]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r183,tca510e658f6r143,tca510e658f6r238,tca510e658f6r279,tca510e658f6r192,tca510e658f6r205,tca510e658f6r280,tca510e658f6r209,tca510e658f6r102,tca510e658f6r152,tca510e658f6r239,tca510e658f6r281],[5,1675,17589,5380,13271,14925,605,2741,14925,7800,32107,5245,106168,35178]⟩]
private theorem tca510e658f6k12:FQ.allOk 13 tca510e658f6c12=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c13:List FQ.C:=[⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r249,tca510e658f6r143,tca510e658f6r137,tca510e658f6r168,tca510e658f6r138,tca510e658f6r149,tca510e658f6r282,tca510e658f6r169,tca510e658f6r66,tca510e658f6r283],[1,1936,1384,4000,2098,1076,1123,3024,4680,1560,4196,8000,3024,16784]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r183,tca510e658f6r246,tca510e658f6r143,tca510e658f6r137,tca510e658f6r170,tca510e658f6r149,tca510e658f6r284,tca510e658f6r102,tca510e658f6r151,tca510e658f6r152,tca510e658f6r285,tca510e658f6r286],[1,214,960,2862,1076,1123,3106,1560,5724,4960,2620,1170,22896,1920]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r246,tca510e658f6r143,tca510e658f6r137,tca510e658f6r170,tca510e658f6r149,tca510e658f6r284,tca510e658f6r102,tca510e658f6r152,tca510e658f6r285,tca510e658f6r171],[1,2620,214,1660,242,1076,1123,486,1560,484,2340,1170,1936,3320]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r190,tca510e658f6r287,tca510e658f6r288,tca510e658f6r143,tca510e658f6r147,tca510e658f6r289,tca510e658f6r82,tca510e658f6r191,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r290],[5,10648,5952,3558,7116,5380,6289,3558,104,5952,7800,4696,20000,7024,14232]⟩,⟨[tca510e658f6r135,tca510e658f6r190,tca510e658f6r275,tca510e658f6r291,tca510e658f6r147,tca510e658f6r276,tca510e658f6r82,tca510e658f6r191,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r292,tca510e658f6r193,tca510e658f6r59],[1,2440,538,1076,3757,538,2520,2440,1560,10936,4000,3904,2152,6248,5368]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r291,tca510e658f6r143,tca510e658f6r276,tca510e658f6r138,tca510e658f6r141,tca510e658f6r102,tca510e658f6r152,tca510e658f6r230,tca510e658f6r156,tca510e658f6r293],[1,2944,376,1984,82,164,912,82,648,1560,2016,1008,3968,1123,328]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r291,tca510e658f6r294,tca510e658f6r276,tca510e658f6r205,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r230,tca510e658f6r156,tca510e658f6r295],[5,9680,6920,7904,10490,5380,15600,10490,3024,23400,7800,6048,15808,17711,41960]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r143,tca510e658f6r276,tca510e658f6r205,tca510e658f6r138,tca510e658f6r209,tca510e658f6r296,tca510e658f6r102,tca510e658f6r230,tca510e658f6r156,tca510e658f6r292],[5,9680,6920,7904,10490,5380,10490,3024,23400,7800,20980,6048,15808,17711,83920]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r143,tca510e658f6r276,tca510e658f6r205,tca510e658f6r138,tca510e658f6r297,tca510e658f6r209,tca510e658f6r102,tca510e658f6r230,tca510e658f6r156,tca510e658f6r293],[5,9680,6920,7904,10490,5380,10490,3024,23400,20980,7800,6048,15808,17711,83920]⟩,⟨[tca510e658f6r135,tca510e658f6r298,tca510e658f6r299,tca510e658f6r300,tca510e658f6r301,tca510e658f6r205,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r302,tca510e658f6r241,tca510e658f6r145,tca510e658f6r303,tca510e658f6r201],[1,538,1076,1187,538,16,1560,856,3968,1384,2152,1208,2112,9496,2376]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r287,tca510e658f6r291,tca510e658f6r289,tca510e658f6r191,tca510e658f6r138,tca510e658f6r149,tca510e658f6r102,tca510e658f6r152,tca510e658f6r304,tca510e658f6r117,tca510e658f6r305],[2,9332,2474,1123,2681,2152,2681,1123,8184,3120,8000,294,4304,6289,7514]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r275,tca510e658f6r291,tca510e658f6r294,tca510e658f6r276,tca510e658f6r191,tca510e658f6r192,tca510e658f6r205,tca510e658f6r149,tca510e658f6r102,tca510e658f6r202,tca510e658f6r306],[12,34495,16608,11132,25176,12912,37440,25176,11132,14040,2197,18720,43606,22395,100704]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r269,tca510e658f6r270,tca510e658f6r143,tca510e658f6r263,tca510e658f6r307,tca510e658f6r308,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r201,tca510e658f6r273,tca510e658f6r145],[6,1133,1754,3508,6456,1754,3369,3369,9360,604,24000,7171,6289,7016,15418]⟩]
private theorem tca510e658f6k13:FQ.allOk 14 tca510e658f6c13=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c14:List FQ.C:=[⟨[tca510e658f6r135,tca510e658f6r190,tca510e658f6r236,tca510e658f6r309,tca510e658f6r143,tca510e658f6r64,tca510e658f6r247,tca510e658f6r149,tca510e658f6r99,tca510e658f6r310,tca510e658f6r102,tca510e658f6r151,tca510e658f6r152,tca510e658f6r223,tca510e658f6r311],[1,3320,4280,6182,1076,5517,3320,1560,856,12364,8280,2192,1384,8560,49456]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r190,tca510e658f6r236,tca510e658f6r312,tca510e658f6r313,tca510e658f6r314,tca510e658f6r147,tca510e658f6r315,tca510e658f6r191,tca510e658f6r192,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r237,tca510e658f6r316],[1,1384,1936,7856,2098,1076,3120,2749,2098,1936,4960,1560,15160,11856,15712,8392]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r190,tca510e658f6r236,tca510e658f6r312,tca510e658f6r143,tca510e658f6r315,tca510e658f6r191,tca510e658f6r192,tca510e658f6r205,tca510e658f6r149,tca510e658f6r317,tca510e658f6r99,tca510e658f6r102,tca510e658f6r237,tca510e658f6r318],[4,5536,7744,14930,8392,4304,8392,7744,6095,2749,6240,16784,5660,25432,29860,67136]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r291,tca510e658f6r143,tca510e658f6r319,tca510e658f6r276,tca510e658f6r149,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r292,tca510e658f6r230,tca510e658f6r145,tca510e658f6r320],[1,376,1984,82,164,912,1123,82,1560,648,2016,1008,328,3968,3592,8984]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r291,tca510e658f6r276,tca510e658f6r138,tca510e658f6r209,tca510e658f6r321,tca510e658f6r102,tca510e658f6r152,tca510e658f6r230,tca510e658f6r156,tca510e658f6r293,tca510e658f6r320],[1,2944,376,1984,82,1076,82,648,1560,912,2016,1008,3968,1123,2152,3648]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r322,tca510e658f6r323,tca510e658f6r324,tca510e658f6r143,tca510e658f6r325,tca510e658f6r191,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r326,tca510e658f6r327],[6,15418,1133,3369,6289,1754,3508,6456,1754,3369,9360,604,17711,7171,7016,12578]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r190,tca510e658f6r287,tca510e658f6r288,tca510e658f6r143,tca510e658f6r328,tca510e658f6r289,tca510e658f6r82,tca510e658f6r191,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r316,tca510e658f6r329],[5,10648,5952,3558,7116,5380,6289,3558,104,5952,7800,4696,20000,7024,50312,14232]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r190,tca510e658f6r275,tca510e658f6r291,tca510e658f6r319,tca510e658f6r276,tca510e658f6r191,tca510e658f6r192,tca510e658f6r205,tca510e658f6r149,tca510e658f6r102,tca510e658f6r330,tca510e658f6r331,tca510e658f6r332],[9,16540,12456,884,18882,37764,22395,18882,884,10530,3514,14040,28972,28080,179160,75528]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r287,tca510e658f6r288,tca510e658f6r143,tca510e658f6r289,tca510e658f6r333,tca510e658f6r334,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r335,tca510e658f6r222],[6,15418,1133,6289,1754,3508,6456,1754,3369,3369,9360,604,17711,7171,7016,12578]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r269,tca510e658f6r270,tca510e658f6r143,tca510e658f6r336,tca510e658f6r263,tca510e658f6r82,tca510e658f6r333,tca510e658f6r334,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r293,tca510e658f6r337],[5,10648,3558,7116,5380,6289,3558,104,5952,5952,7800,4696,20000,7024,50312,14232]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r269,tca510e658f6r299,tca510e658f6r336,tca510e658f6r263,tca510e658f6r82,tca510e658f6r333,tca510e658f6r334,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r293,tca510e658f6r338,tca510e658f6r339],[5,10648,3558,5380,6289,3558,104,5952,5952,7800,4696,20000,7024,50312,12496,10760]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r143,tca510e658f6r300,tca510e658f6r276,tca510e658f6r340,tca510e658f6r192,tca510e658f6r341,tca510e658f6r149,tca510e658f6r102,tca510e658f6r230,tca510e658f6r342,tca510e658f6r335],[1,3790,1384,3514,2098,1076,4831,2098,1854,1170,1854,1560,486,7028,4196,38648]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r269,tca510e658f6r270,tca510e658f6r143,tca510e658f6r336,tca510e658f6r263,tca510e658f6r82,tca510e658f6r333,tca510e658f6r334,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r343,tca510e658f6r293],[5,10648,3558,7116,5380,6289,3558,104,5952,5952,7800,4696,20000,7024,14232,50312]⟩,⟨[tca510e658f6r135,tca510e658f6r136,tca510e658f6r298,tca510e658f6r299,tca510e658f6r336,tca510e658f6r301,tca510e658f6r333,tca510e658f6r205,tca510e658f6r334,tca510e658f6r149,tca510e658f6r99,tca510e658f6r150,tca510e658f6r152,tca510e658f6r302,tca510e658f6r344,tca510e658f6r293],[1,604,538,1076,9509,538,9316,2000,9316,1560,5040,6600,780,2152,14876,76072]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r269,tca510e658f6r270,tca510e658f6r143,tca510e658f6r336,tca510e658f6r263,tca510e658f6r82,tca510e658f6r333,tca510e658f6r334,tca510e658f6r149,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r273,tca510e658f6r295],[5,10648,3558,7116,5380,6289,3558,104,5952,5952,7800,4696,20000,7024,14232,50312]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r298,tca510e658f6r299,tca510e658f6r345,tca510e658f6r300,tca510e658f6r301,tca510e658f6r333,tca510e658f6r192,tca510e658f6r205,tca510e658f6r334,tca510e658f6r149,tca510e658f6r102,tca510e658f6r346,tca510e658f6r303],[9,16540,12456,18882,9684,28080,22395,18882,884,10530,3514,884,14040,28972,75528,179160]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r287,tca510e658f6r291,tca510e658f6r289,tca510e658f6r333,tca510e658f6r334,tca510e658f6r209,tca510e658f6r99,tca510e658f6r102,tca510e658f6r152,tca510e658f6r230,tca510e658f6r293,tca510e658f6r347],[6,15418,1133,6289,1754,6456,1754,3369,3369,9360,604,17711,7171,12578,12912,9964]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r143,tca510e658f6r276,tca510e658f6r348,tca510e658f6r192,tca510e658f6r349,tca510e658f6r209,tca510e658f6r350,tca510e658f6r102,tca510e658f6r230,tca510e658f6r351,tca510e658f6r156],[1,3790,1384,3514,2098,1076,2098,1854,1170,1854,1560,4196,486,7028,16784,4831]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r143,tca510e658f6r276,tca510e658f6r348,tca510e658f6r192,tca510e658f6r349,tca510e658f6r352,tca510e658f6r209,tca510e658f6r102,tca510e658f6r230,tca510e658f6r318,tca510e658f6r156],[1,3790,1384,3514,2098,1076,2098,1854,1170,1854,4196,1560,486,7028,16784,4831]⟩]
private theorem tca510e658f6k14:FQ.allOk 15 tca510e658f6c14=true:=by decide +kernel
@[reducible] private noncomputable def tca510e658f6c15:List FQ.C:=[⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r287,tca510e658f6r288,tca510e658f6r143,tca510e658f6r319,tca510e658f6r289,tca510e658f6r353,tca510e658f6r354,tca510e658f6r141,tca510e658f6r102,tca510e658f6r152,tca510e658f6r230,tca510e658f6r320,tca510e658f6r303],[1,2620,214,1174,242,484,1076,151,242,486,486,1560,2826,1170,2348,1208,968]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r291,tca510e658f6r294,tca510e658f6r319,tca510e658f6r276,tca510e658f6r355,tca510e658f6r192,tca510e658f6r356,tca510e658f6r149,tca510e658f6r102,tca510e658f6r230,tca510e658f6r320,tca510e658f6r295],[1,3790,1384,3514,2098,1076,3120,4831,2098,1854,1170,1854,1560,486,7028,38648,8392]⟩,⟨[tca510e658f6r135,tca510e658f6r72,tca510e658f6r136,tca510e658f6r167,tca510e658f6r275,tca510e658f6r291,tca510e658f6r319,tca510e658f6r276,tca510e658f6r355,tca510e658f6r356,tca510e658f6r149,tca510e658f6r150,tca510e658f6r102,tca510e658f6r152,tca510e658f6r304,tca510e658f6r242,tca510e658f6r357],[1,4960,604,3124,538,1076,2491,538,684,684,1560,1560,876,780,2152,6248,19928]⟩]
private theorem tca510e658f6k15:FQ.allOk 16 tca510e658f6c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fru3hi73 (spill:2*w≤r+2*i ∨ w+e≤r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*(u-z/2)-k+r-w ∧ 0≤ -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ (u-z/2)-4*((u-z/2)/4) ∧ 0≤ 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ r+2*i-2*w ∨ 0≤ r+i-w-e:=by clear * - spill g0;omega
  have h32: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h33: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·exact False.elim (FQ.f3 tca510e658f6k2 0 h11.2 h6 h7 hh0)
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·rcases h30 with h30|h30
    ·rcases lt_or_ge ((u-z/2)/4) (0) with hh3|hh3
     ·rcases h18 with h18|h18
      ·exact False.elim (FQ.f8 tca510e658f6k7 0 h12.1 h18 h28.2 h3 h4 h8 hh1 hh3)
      ·exact False.elim (FQ.f6 tca510e658f6k5 0 h12.1 h18 h28.2 hh1 hh3)
     ·rcases h19 with h19|h19
      ·exact False.elim (FQ.f14 tca510e658f6k13 0 bad h0 h1 h11.1 h12.2 h15 h16.2 h17 h19 h27 h30 hh0 hh1 hh3)
      ·exact False.elim (FQ.f1 tca510e658f6k0 0 h19.1 hh1)
    ·rcases h21 with h21|h21
     ·rcases h19 with h19|h19
      ·exact False.elim (FQ.f11 tca510e658f6k10 0 bad h0 h1 h11.1 h16.2 h17 h19 h21 h30 h9 hh0 hh1)
      ·exact False.elim (FQ.f1 tca510e658f6k0 0 h19.1 hh1)
     ·rcases h19 with h19|h19
      ·exact False.elim (FQ.f11 tca510e658f6k10 1 bad h0 h1 h11.1 h16.2 h19 h21 h30 h8 h9 hh0 hh1)
      ·exact False.elim (FQ.f1 tca510e658f6k0 0 h19.1 hh1)
   ·rcases lt_or_ge (u-z/2) (0) with hh2|hh2
    ·rcases h18 with h18|h18
     ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
      ·rcases h19 with h19|h19
       ·rcases h24 with h24|h24
        ·rcases lt_or_ge r (2) with hh8|hh8
         ·exact False.elim (FQ.f9 tca510e658f6k8 0 h10 h12.1 h16.1 h24 h3 h4 h8 hh2 hh8)
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·exact False.elim (FQ.f3 tca510e658f6k2 1 h11.2 h6 hh8 hh9)
          ·rcases h32 with h32|h32
           ·rcases lt_or_ge ((r-e)/2) (2) with hh11|hh11
            ·exact False.elim (FQ.f15 tca510e658f6k14 0 bad h10 h11.2 h12.1 h15 h16.1 h24 h27 h3 h32 h6 h8 h9 hh11 hh5)
            ·exact False.elim (FQ.f11 tca510e658f6k10 2 bad h0 h1 h11.1 h15 h16.2 h18 h19 h27 h6 h9 hh11)
           ·rcases lt_or_ge (u-z/2) (-1) with hh14|hh14
            ·exact False.elim (FQ.f13 tca510e658f6k12 0 bad h0 h1 h10 h12.1 h15 h18 h24 h32 h6 h8 h9 hh14)
            ·rcases lt_or_ge k (1) with hh15|hh15
             ·exact False.elim (FQ.f13 tca510e658f6k12 1 bad h11.1 h12.2 h15 h16.2 h2 h3 h32 h6 h9 hh14 hh15 hh9)
             ·exact False.elim (FQ.f13 tca510e658f6k12 2 bad h0 h1 h11.1 h12.1 h15 h16.2 h19 h32 h6 hh15 hh2 hh9)
        ·rcases h32 with h32|h32
         ·exact False.elim (FQ.f13 tca510e658f6k12 3 bad h0 h1 h12.1 h15 h16.2 h19 h24 h27 h32 h6 h9 hh5)
         ·exact False.elim (FQ.f12 tca510e658f6k11 0 bad h0 h1 h12.1 h15 h16.2 h19 h24 h32 h6 h9 hh2)
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·exact False.elim (FQ.f3 tca510e658f6k2 2 h11.2 h19.1 h6 hh7)
        ·rcases h32 with h32|h32
         ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
          ·exact False.elim (FQ.f14 tca510e658f6k13 1 bad h1 h11.2 h12.1 h15 h16.2 h18 h27 h32 h6 h8 h9 hh5 hh9)
          ·exact False.elim (FQ.f14 tca510e658f6k13 2 bad h0 h1 h11.1 h12.1 h15 h16.2 h18 h27 h32 h6 h9 hh5 hh9)
         ·rcases lt_or_ge (u-z/2) (-1) with hh9|hh9
          ·exact False.elim (FQ.f12 tca510e658f6k11 1 bad h0 h1 h12.1 h15 h16.2 h18 h32 h6 h8 h9 hh9)
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·exact False.elim (FQ.f13 tca510e658f6k12 4 bad h0 h1 h11.1 h12.2 h15 h16.2 h19.2 h32 hh10 hh7 hh9)
           ·exact False.elim (FQ.f12 tca510e658f6k11 2 bad h0 h12.1 h15 h16.2 h18 h2 h32 h6 h9 hh10 hh2)
      ·exact False.elim (FQ.f3 tca510e658f6k2 3 h28.1 hh2 hh5)
     ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·exact False.elim (FQ.f7 tca510e658f6k6 0 h11.2 h12.1 h18 h6 hh2 hh6)
       ·rcases lt_or_ge v (1) with hh7|hh7
        ·rcases h32 with h32|h32
         ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
          ·exact False.elim (FQ.f8 tca510e658f6k7 1 h11.2 h12.1 h18 h32 h6 hh5 hh9)
          ·exact False.elim (FQ.f11 tca510e658f6k10 3 bad h0 h1 h11.1 h15 h16.2 h18 h27 h6 h9 hh7 hh9)
         ·rcases lt_or_ge (u-z/2) (-1) with hh9|hh9
          ·exact False.elim (FQ.f12 tca510e658f6k11 3 bad h0 h1 h12.1 h15 h16.2 h18 h32 h6 h9 hh7 hh9)
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·exact False.elim (FQ.f13 tca510e658f6k12 5 bad h11.1 h12.2 h15 h16.2 h2 h3 h32 h6 h9 hh10 hh6 hh9)
           ·exact False.elim (FQ.f13 tca510e658f6k12 6 bad h0 h1 h11.1 h12.1 h15 h16.2 h32 h6 hh10 hh2 hh6 hh7)
        ·rcases h22 with h22|h22|h22
         ·exact False.elim (FQ.f1 tca510e658f6k0 1 h22 hh7)
         ·rcases lt_or_ge w (0) with hh9|hh9
          ·exact False.elim (FQ.f12 tca510e658f6k11 4 bad h0 h1 h12.1 h15 h16.2 h22.1 h27 h4 h6 hh2 hh9)
          ·exact False.elim (FQ.f5 tca510e658f6k4 0 h2 h22.2 h4 h9 hh7 hh9)
         ·exact False.elim (FQ.f12 tca510e658f6k11 5 bad h0 h1 h12.1 h15 h16.2 h22 h27 h4 h6 h9 hh2)
      ·exact False.elim (FQ.f3 tca510e658f6k2 3 h28.1 hh2 hh5)
    ·rcases h19 with h19|h19
     ·rcases h31 with h31|h31
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·exact False.elim (FQ.f6 tca510e658f6k5 1 h12.2 h31 hh1 hh2 hh5 hh6)
        ·rcases h23 with h23|h23|h23|h23
         ·exact False.elim (FQ.f1 tca510e658f6k0 1 h23 hh1)
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·exact False.elim (FQ.f3 tca510e658f6k2 2 h11.2 h23 h6 hh8)
          ·rcases h21 with h21|h21
           ·exact False.elim (FQ.f13 tca510e658f6k12 7 bad h0 h1 h11.1 h12.2 h16.2 h19 h21 h27 h31 h6 hh2 hh8)
           ·exact False.elim (FQ.f13 tca510e658f6k12 8 bad h0 h1 h11.1 h12.2 h16.2 h19 h21 h27 h31 h6 hh2 hh8)
         ·rcases h30 with h30|h30
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh9|hh9
           ·exact False.elim (FQ.f3 tca510e658f6k2 4 h28.2 hh2 hh9)
           ·exact False.elim (FQ.f13 tca510e658f6k12 9 bad h0 h1 h12.2 h15 h16.2 h19 h23 h27 h30 h6 hh1 hh9)
          ·rcases h21 with h21|h21
           ·exact False.elim (FQ.f10 tca510e658f6k9 0 bad h0 h1 h16.2 h19 h21 h23 h30 h6 hh1 hh6)
           ·exact False.elim (FQ.f10 tca510e658f6k9 1 bad h0 h1 h16.2 h19 h21 h23 h30 h6 hh1 hh6)
         ·exact False.elim (FQ.f12 tca510e658f6k11 6 bad h1 h12.2 h15 h16.2 h19 h23 h27 h31 h6 hh2 hh5)
       ·rcases lt_or_ge k (0) with hh6|hh6
        ·exact False.elim (FQ.f7 tca510e658f6k6 1 h12.2 h3 h31 h4 hh1 hh2 hh6)
        ·rcases h30 with h30|h30
         ·rcases lt_or_ge ((u-z/2)/4) (0) with hh8|hh8
          ·exact False.elim (FQ.f3 tca510e658f6k2 4 h28.2 hh2 hh8)
          ·exact False.elim (FQ.f13 tca510e658f6k12 10 bad h1 h12.2 h15 h16.2 h19 h27 h30 h31 h6 hh1 hh5 hh8)
         ·exact False.elim (FQ.f10 tca510e658f6k9 2 bad h1 h15 h16.2 h19 h30 h31 h6 hh1 hh5 hh6)
      ·rcases h33 with h33|h33|h33
       ·rcases lt_or_ge (u-z/2) (1) with hh7|hh7
        ·exact False.elim (FQ.f5 tca510e658f6k4 1 h12.1 h33 hh7)
        ·exact False.elim (FQ.f12 tca510e658f6k11 7 bad h0 h1 h12.2 h15 h16.2 h19 h27 h31 h6 hh1 hh7)
       ·exact False.elim (FQ.f5 tca510e658f6k4 2 h12.2 h33 hh2)
       ·rcases h21 with h21|h21
        ·exact False.elim (FQ.f12 tca510e658f6k11 8 bad h0 h1 h12.2 h16.2 h19 h21 h31 h33 h6 hh1 hh2)
        ·exact False.elim (FQ.f12 tca510e658f6k11 9 bad h0 h1 h12.2 h16.2 h19 h21 h31 h33 h6 hh1 hh2)
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·exact False.elim (FQ.f3 tca510e658f6k2 2 h11.2 h19.1 h6 hh4)
      ·rcases h21 with h21|h21
       ·exact False.elim (FQ.f13 tca510e658f6k12 11 bad h0 h1 h11.1 h12.2 h16.2 h19.2 h21 h27 h4 hh2 hh4)
       ·exact False.elim (FQ.f13 tca510e658f6k12 12 bad h0 h1 h11.1 h12.2 h16.2 h19.2 h21 h27 h4 hh2 hh4)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge ((r-e)/2) (4) with hh1|hh1
   ·exact False.elim (FQ.f4 tca510e658f6k3 0 h11.2 h16 h20 h6 hh1)
   ·rcases lt_or_ge (g/8) (2) with hh2|hh2
    ·exact False.elim (FQ.f12 tca510e658f6k11 10 bad h0 h1 h11.1 h15 h17.2 h21 h28 h4 h6 h9 hh1 hh2)
    ·exact False.elim (FQ.f11 tca510e658f6k10 4 bad h0 h1 h15 h17.1 h20 h21 h28 h4 h6 h9 hh2)
  ·exact False.elim (FQ.f10 tca510e658f6k9 3 bad h0 h1 h15 h16 h21 h28 h4 h6 h8 h9)
 ·have near:=hnu un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ 2*n-a-2*g+w+r ∨ 0≤ 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+2*D:=by clear * - lg;omega
  have h34: 0≤ y-n+2:=by clear * - near;omega
  have h35: 0≤ 3-n ∨ 0≤ y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·exact False.elim (FQ.f12 tca510e658f6k11 11 bad h0 h1 h10 h16 h20.2 h24 h25 h34 h6 h7 h8 h9)
  ·rcases h35 with h35|h35
   ·rcases lt_or_ge k (1) with hh2|hh2
    ·exact False.elim (FQ.f11 tca510e658f6k10 5 bad h16 h20.1 h24 h25 h3 h34 h35 h4 h6 h9 hh2)
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·exact False.elim (FQ.f6 tca510e658f6k5 2 h11.2 h16 h24 h35 h6 hh3 hh4)
      ·rcases lt_or_ge D (2) with hh5|hh5
       ·exact False.elim (FQ.f11 tca510e658f6k10 6 bad h0 h1 h16 h20.1 h24 h25 h34 h4 h6 h9 hh5)
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·rcases lt_or_ge n (3) with hh7|hh7
         ·exact False.elim (FQ.f11 tca510e658f6k10 7 bad h0 h1 h16 h20.1 h24 h34 h4 h6 h9 hh5 hh7)
         ·exact False.elim (FQ.f12 tca510e658f6k11 12 bad h0 h1 h11.1 h20.1 h34 h4 h6 h9 hh4 hh5 hh6 hh7)
        ·exact False.elim (FQ.f11 tca510e658f6k10 8 bad h0 h1 h20.1 h24 h34 h35 h4 h6 h9 hh5 hh6)
     ·exact False.elim (FQ.f11 tca510e658f6k10 9 bad h1 h16 h20.2 h24 h25 h34 h35 h4 h6 hh2 hh3)
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·exact False.elim (FQ.f3 tca510e658f6k2 0 h11.2 h6 h7 hh2)
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge r (1) with hh5|hh5
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·exact False.elim (FQ.f12 tca510e658f6k11 13 bad h0 h1 h11.1 h17.2 h20.1 h23 h25 h35 h9 hh2 hh5 hh6)
       ·exact False.elim (FQ.f13 tca510e658f6k12 13 bad h0 h1 h11.1 h17.1 h20.1 h23 h24 h25 h34 h9 hh2 hh5 hh6)
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·rcases lt_or_ge D (4) with hh8|hh8
        ·rcases lt_or_ge k (0) with hh9|hh9
         ·exact False.elim (FQ.f10 tca510e658f6k9 4 bad h2 h20.1 h25 h3 h35 h6 h9 hh5 hh6 hh9)
         ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
          ·exact False.elim (FQ.f11 tca510e658f6k10 10 bad h1 h11.2 h16 h20.2 h23 h25 h35 h6 hh10 hh8 hh9)
          ·exact False.elim (FQ.f11 tca510e658f6k10 11 bad h0 h1 h11.1 h20.1 h23 h25 h35 h6 h9 hh10 hh6)
        ·rcases lt_or_ge k (1) with hh9|hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·exact False.elim (FQ.f6 tca510e658f6k5 3 h2 h20.1 h3 h9 hh10 hh5 hh9)
          ·exact False.elim (FQ.f10 tca510e658f6k9 5 bad h1 h20.1 h23 h35 h6 h9 hh10 hh5 hh6 hh8)
         ·exact False.elim (FQ.f10 tca510e658f6k9 6 bad h0 h1 h20.2 h23 h35 h6 hh5 hh6 hh8 hh9)
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·exact False.elim (FQ.f2 tca510e658f6k1 0 h17.2 hh6 hh7)
        ·rcases lt_or_ge n (8) with hh9|hh9
         ·exact False.elim (FQ.f12 tca510e658f6k11 14 bad h0 h1 h17.1 h20.1 h23 h24 h25 h34 h6 h9 hh7 hh9)
         ·rcases lt_or_ge D (8) with hh11|hh11
          ·rcases lt_or_ge k (0) with hh12|hh12
           ·exact False.elim (FQ.f6 tca510e658f6k5 4 h2 h20.1 h3 h4 h9 hh12 hh5)
           ·rcases lt_or_ge i (1) with hh13|hh13
            ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
             ·exact False.elim (FQ.f7 tca510e658f6k6 2 h11.2 h17.1 h25 h6 hh11 hh13 hh14 hh7)
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·exact False.elim (FQ.f13 tca510e658f6k12 14 bad h0 h1 h11.1 h17.2 h20.1 h23 h25 h34 h6 h9 hh14 hh15 hh9)
              ·exact False.elim (FQ.f12 tca510e658f6k11 15 bad h0 h1 h17.1 h20.1 h23 h24 h25 h34 h6 h9 hh11 hh15)
            ·exact False.elim (FQ.f11 tca510e658f6k10 12 bad h1 h20.2 h23 h25 h34 h6 h9 hh11 hh12 hh13 hh9)
          ·rcases lt_or_ge k (0) with hh12|hh12
           ·exact False.elim (FQ.f6 tca510e658f6k5 4 h2 h20.1 h3 h4 h9 hh12 hh5)
           ·rcases lt_or_ge i (1) with hh13|hh13
            ·rcases lt_or_ge k (1) with hh14|hh14
             ·exact False.elim (FQ.f6 tca510e658f6k5 5 h2 h20.1 h3 h9 hh13 hh14 hh5)
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·exact False.elim (FQ.f12 tca510e658f6k11 16 bad h0 h1 h17.2 h20.2 h23 h34 h6 hh11 hh14 hh15 hh5 hh9)
              ·exact False.elim (FQ.f12 tca510e658f6k11 17 bad h0 h1 h17.1 h20.2 h23 h24 h25 h34 h6 hh14 hh15 hh5)
            ·exact False.elim (FQ.f11 tca510e658f6k10 13 bad h1 h20.2 h23 h24 h25 h34 h6 hh11 hh12 hh13 hh5)
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·exact False.elim (FQ.f3 tca510e658f6k2 2 h11.2 h23 h6 hh4)
      ·rcases lt_or_ge D (3) with hh5|hh5
       ·exact False.elim (FQ.f10 tca510e658f6k9 7 bad h0 h1 h16 h20.1 h25 h35 h4 h6 h9 hh5)
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·exact False.elim (FQ.f12 tca510e658f6k11 18 bad h0 h1 h11.1 h17.2 h20.1 h35 h4 h6 h9 hh4 hh5 hh7)
        ·rcases lt_or_ge k (3) with hh9|hh9
         ·rcases lt_or_ge v (1) with hh10|hh10
          ·rcases lt_or_ge D (7) with hh11|hh11
           ·exact False.elim (FQ.f12 tca510e658f6k11 19 bad h0 h1 h17.1 h20.1 h24 h25 h34 h6 h9 hh10 hh11 hh7)
           ·rcases lt_or_ge n (8) with hh13|hh13
            ·exact False.elim (FQ.f12 tca510e658f6k11 20 bad h0 h1 h17.1 h20.1 h24 h34 h6 h9 hh10 hh11 hh13 hh7)
            ·rcases lt_or_ge (g/8) (3) with hh14|hh14
             ·exact False.elim (FQ.f13 tca510e658f6k12 15 bad h0 h1 h11.1 h17.2 h20.1 h34 h6 h9 hh10 hh11 hh13 hh14 hh4)
             ·exact False.elim (FQ.f13 tca510e658f6k12 16 bad h0 h1 h11.1 h17.1 h20.1 h24 h25 h34 h6 h9 hh10 hh14 hh4)
          ·exact False.elim (FQ.f8 tca510e658f6k7 2 h11.1 h19 h2 h20.1 h4 h9 hh10 hh4 hh9)
         ·exact False.elim (FQ.f13 tca510e658f6k12 17 bad h0 h1 h11.1 h17.1 h20.2 h24 h25 h34 h4 h6 hh4 hh7 hh9)
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h30: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases lt_or_ge (u/2) (1) with hh0|hh0
  ·exact False.elim (FQ.f14 tca510e658f6k13 3 bad h0 h10 h12.1 h14.2 h15 h16 h18.1 h2 h20.1 h27 h3 h6 h9 hh0)
  ·rcases lt_or_ge ((r-e)/2) (3) with hh1|hh1
   ·rcases lt_or_ge (u/4) (1) with hh2|hh2
    ·exact False.elim (FQ.f13 tca510e658f6k12 18 h10 h11.2 h12.1 h16 h18.1 h2 h20.1 h28.2 h3 h4 h6 h9 hh1 hh2)
    ·rcases lt_or_ge (u/4) (2) with hh3|hh3
     ·rcases h30 with h30|h30|h30|h30|h30
      ·rcases lt_or_ge k (5) with hh5|hh5
       ·exact False.elim (FQ.f11 tca510e658f6k10 14 bad h10 h15 h16 h2 h20.1 h21 h3 h30 h6 h9 hh5)
       ·exact False.elim (FQ.f12 tca510e658f6k11 21 bad h1 h10 h11.2 h15 h16 h20.1 h21 h3 h30 h6 hh1 hh5)
      ·exact False.elim (FQ.f8 tca510e658f6k7 3 h10 h11.2 h20.1 h21 h3 h30 h4 h6 hh1)
      ·exact False.elim (FQ.f2 tca510e658f6k1 1 h28.1 h30 hh2)
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·exact False.elim (FQ.f3 tca510e658f6k2 5 h14.2 h30 hh2 hh5)
       ·exact False.elim (FQ.f15 tca510e658f6k14 1 bad h1 h10 h11.2 h12.2 h13 h14.1 h16 h18.2 h20.1 h21 h27 h3 h6 hh1 hh5)
      ·exact False.elim (FQ.f13 tca510e658f6k12 19 h10 h11.2 h12.1 h16 h18.1 h2 h20.1 h3 h30 h4 h6 h9 hh1 hh3)
     ·exact False.elim (FQ.f15 tca510e658f6k14 2 bad h1 h10 h11.2 h12.2 h15 h18.2 h20.1 h21 h22 h27 h28.1 h3 h6 hh1 hh3)
   ·rcases lt_or_ge k (5) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·exact False.elim (FQ.f14 tca510e658f6k13 4 bad h10 h12.2 h13 h16 h18.2 h2 h20.1 h27 h3 h6 h9 hh0 hh2 hh3)
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·exact False.elim (FQ.f15 tca510e658f6k14 3 bad h1 h11.1 h12.2 h13 h15 h17.2 h18.2 h27 h4 h6 h9 hh0 hh1 hh3 hh4)
      ·exact False.elim (FQ.f12 tca510e658f6k11 22 bad h10 h15 h17.1 h2 h20.1 h27 h3 h4 h6 h9 hh2 hh4)
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge g (9) with hh4|hh4
      ·rcases lt_or_ge (u/2) (2) with hh5|hh5
       ·rcases lt_or_ge r (8) with hh6|hh6
        ·exact False.elim (FQ.f8 tca510e658f6k7 4 h10 h12.1 h14.2 h16 h18.1 h20.1 hh2 hh5 hh6)
        ·exact False.elim (FQ.f13 tca510e658f6k12 20 bad h0 h1 h12.1 h14.2 h15 h18.1 h23 h27 h6 hh2 hh4 hh5 hh6)
       ·rcases lt_or_ge (u/4) (1) with hh6|hh6
        ·exact False.elim (FQ.f3 tca510e658f6k2 6 h14.1 h28.2 hh5 hh6)
        ·rcases h29 with h29|h29
         ·rcases h30 with h30|h30|h30|h30|h30
          ·exact False.elim (FQ.f14 tca510e658f6k13 5 bad h0 h1 h11.1 h12.2 h13 h15 h18.2 h23 h30 h6 h9 hh1 hh4 hh5)
          ·exact False.elim (FQ.f1 tca510e658f6k0 2 h30 hh4)
          ·exact False.elim (FQ.f2 tca510e658f6k1 2 h14.1 h30 hh5)
          ·rcases lt_or_ge (u/2) (3) with hh9|hh9
           ·exact False.elim (FQ.f3 tca510e658f6k2 5 h14.2 h30 hh6 hh9)
           ·exact False.elim (FQ.f14 tca510e658f6k13 6 bad h0 h1 h11.1 h12.2 h13 h14.1 h18.2 h22 h23 h27 h6 hh1 hh4 hh9)
          ·exact False.elim (FQ.f2 tca510e658f6k1 3 h29 h30)
         ·rcases h30 with h30|h30|h30|h30|h30
          ·exact False.elim (FQ.f14 tca510e658f6k13 5 bad h0 h1 h11.1 h12.2 h13 h15 h18.2 h23 h30 h6 h9 hh1 hh4 hh5)
          ·exact False.elim (FQ.f1 tca510e658f6k0 2 h30 hh4)
          ·exact False.elim (FQ.f2 tca510e658f6k1 2 h14.1 h30 hh5)
          ·exact False.elim (FQ.f14 tca510e658f6k13 7 bad h0 h1 h11.1 h12.2 h15 h18.2 h22 h23 h29 h30 h6 hh1 hh4 hh6)
          ·rcases lt_or_ge (u/4) (2) with hh9|hh9
           ·exact False.elim (FQ.f15 tca510e658f6k14 4 bad h0 h1 h11.1 h12.2 h13 h18.2 h23 h29 h30 h6 h9 hh1 hh4 hh5 hh9)
           ·exact False.elim (FQ.f14 tca510e658f6k13 8 bad h0 h1 h11.1 h12.2 h15 h18.2 h22 h23 h28.1 h29 h6 hh1 hh4 hh9)
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·exact False.elim (FQ.f2 tca510e658f6k1 0 h17.2 hh4 hh5)
       ·rcases lt_or_ge r (11) with hh6|hh6
        ·exact False.elim (FQ.f7 tca510e658f6k6 3 h10 h17.1 h20.1 h21 h3 h4 hh5 hh6)
        ·rcases lt_or_ge k (10) with hh8|hh8
         ·exact False.elim (FQ.f12 tca510e658f6k11 23 bad h10 h15 h17.1 h2 h20.1 h27 h3 h6 h9 hh5 hh6 hh8)
         ·rcases lt_or_ge (u/2) (5) with hh11|hh11
          ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
           ·exact False.elim (FQ.f11 tca510e658f6k10 15 h10 h11.2 h12.1 h14.2 h17.1 h18.1 h20.1 h6 hh11 hh12 hh5 hh8)
           ·exact False.elim (FQ.f15 tca510e658f6k14 5 bad h0 h1 h10 h11.1 h12.1 h14.2 h15 h18.1 h20.1 h27 h3 h6 h9 hh11 hh12)
          ·rcases lt_or_ge k (11) with hh13|hh13
           ·rcases lt_or_ge i (1) with hh14|hh14
            ·exact False.elim (FQ.f9 tca510e658f6k8 1 h12.2 h14.1 h18.2 h2 h3 h9 hh11 hh13 hh14 hh6)
            ·rcases lt_or_ge (g/8) (3) with hh15|hh15
             ·exact False.elim (FQ.f14 tca510e658f6k13 9 bad h12.2 h13 h17.2 h18.2 h22 h27 h3 h6 h9 hh11 hh13 hh14 hh15 hh6)
             ·exact False.elim (FQ.f12 tca510e658f6k11 24 bad h10 h15 h17.1 h2 h20.1 h27 h3 h4 h6 h9 hh13 hh15)
           ·rcases lt_or_ge e (1) with hh14|hh14
            ·exact False.elim (FQ.f11 tca510e658f6k10 16 bad h0 h1 h10 h15 h20.1 h21 h27 h3 h9 hh14 hh6)
            ·rcases lt_or_ge w (23) with hh15|hh15
             ·rcases lt_or_ge i (1) with hh16|hh16
              ·rcases lt_or_ge (u/2) (6) with hh17|hh17
               ·rcases lt_or_ge u (11) with hh18|hh18
                ·exact False.elim (FQ.f14 tca510e658f6k13 10 bad h0 h1 h10 h12.1 h13 h18.1 h20.1 h23 h27 h6 h9 hh11 hh13 hh18)
                ·rcases lt_or_ge g (17) with hh19|hh19
                 ·rcases lt_or_ge k (12) with hh20|hh20
                  ·exact False.elim (FQ.f8 tca510e658f6k7 5 h12.2 h18.2 h22 hh14 hh16 hh18 hh19 hh20 hh6)
                  ·exact False.elim (FQ.f13 tca510e658f6k12 21 bad h0 h1 h12.1 h14.2 h15 h18.1 h23 h27 h6 hh17 hh19 hh20 hh6)
                 ·exact False.elim (FQ.f13 tca510e658f6k12 22 bad h0 h1 h10 h12.2 h15 h18.2 h20.1 h23 h27 h6 hh15 hh18 hh19)
               ·exact False.elim (FQ.f14 tca510e658f6k13 11 bad h0 h1 h10 h12.2 h13 h14.1 h18.2 h20.1 h21 h22 h27 h6 hh15 hh17)
              ·exact False.elim (FQ.f11 tca510e658f6k10 17 bad h1 h10 h15 h20.1 h23 h27 h6 hh13 hh15 hh16 hh6)
             ·rcases lt_or_ge r (12) with hh16|hh16
              ·exact False.elim (FQ.f11 tca510e658f6k10 18 bad h1 h10 h15 h20.1 h21 h27 h3 h6 hh13 hh15 hh16)
              ·rcases lt_or_ge ((r-e)/2) (6) with hh17|hh17
               ·exact False.elim (FQ.f3 tca510e658f6k2 7 h11.2 h6 hh16 hh17)
               ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                ·exact False.elim (FQ.f12 tca510e658f6k11 25 bad h0 h1 h11.1 h15 h17.2 h23 h27 h6 h9 hh15 hh17 hh18)
                ·rcases lt_or_ge D (0) with hh19|hh19
                 ·rcases lt_or_ge g (27) with hh22|hh22
                  ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                   ·rcases lt_or_ge (u/2) (8) with hh24|hh24
                    ·exact False.elim (FQ.f15 tca510e658f6k14 6 bad h0 h10 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h27 h3 h6 h9 hh18 hh24)
                    ·exact False.elim (FQ.f15 tca510e658f6k14 7 bad h0 h1 h10 h12.2 h13 h17.2 h18.2 h20.1 h21 h22 h27 h6 hh19 hh23 hh24)
                   ·exact False.elim (FQ.f2 tca510e658f6k1 4 h17.1 hh22 hh23)
                  ·exact False.elim (FQ.f11 tca510e658f6k10 19 bad h0 h1 h10 h15 h20.1 h21 h22 h27 h6 h9 hh22)
                 ·exact False.elim (FQ.f12 tca510e658f6k11 26 bad h0 h1 h10 h17.1 h20.1 h21 h22 h27 h6 h9 hh18 hh19)
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
       ·exact False.elim (FQ.f10 tca510e658f6k9 8 h11.2 h12.1 h14.2 h16 h18.1 h20.1 h23.1 h6 hh2 hh4 hh5)
       ·exact False.elim (FQ.f15 tca510e658f6k14 8 bad h0 h1 h11.1 h12.1 h14.2 h15 h18.1 h20.1 h23.1 h27 h3 h6 h9 hh4 hh5)
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·exact False.elim (FQ.f3 tca510e658f6k2 6 h14.1 h28.2 hh4 hh5)
       ·rcases h29 with h29|h29
        ·rcases lt_or_ge u (7) with hh7|hh7
         ·rcases lt_or_ge (u/2) (3) with hh9|hh9
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·rcases h30 with h30|h30|h30|h30|h30
            ·exact False.elim (FQ.f16 tca510e658f6k15 0 bad h0 h1 h11.1 h12.1 h14.2 h15 h17.2 h18.1 h20.1 h23.1 h30 h6 h9 hh1 hh10 hh9)
            ·exact False.elim (FQ.f2 tca510e658f6k1 5 h17.2 h30 hh10)
            ·exact False.elim (FQ.f2 tca510e658f6k1 2 h14.1 h30 hh4)
            ·exact False.elim (FQ.f3 tca510e658f6k2 5 h14.2 h30 hh5 hh9)
            ·exact False.elim (FQ.f2 tca510e658f6k1 3 h29 h30)
           ·exact False.elim (FQ.f15 tca510e658f6k14 9 bad h0 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh10 hh9)
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact False.elim (FQ.f16 tca510e658f6k15 1 bad h0 h1 h11.1 h12.2 h13 h14.1 h17.2 h18.2 h20.2 h21 h23.2 h27 h6 hh1 hh10 hh9)
           ·exact False.elim (FQ.f15 tca510e658f6k14 10 bad h0 h12.1 h13 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh10 hh7 hh9)
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exact False.elim (FQ.f15 tca510e658f6k14 11 bad h0 h1 h11.1 h12.2 h15 h17.2 h18.2 h20.2 h21 h23.2 h27 h6 hh1 hh7 hh8)
          ·rcases lt_or_ge (u/2) (5) with hh11|hh11
           ·exact False.elim (FQ.f15 tca510e658f6k14 12 bad h0 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh11 hh8)
           ·rcases lt_or_ge r (11) with hh13|hh13
            ·exact False.elim (FQ.f15 tca510e658f6k14 13 bad h1 h12.2 h13 h17.1 h18.2 h20.1 h22 h23.1 h27 h3 h4 h9 hh11 hh13 hh8)
            ·rcases lt_or_ge (u/2) (6) with hh14|hh14
             ·rcases lt_or_ge i (1) with hh15|hh15
              ·rcases lt_or_ge ((r-e)/2) (6) with hh16|hh16
               ·exact False.elim (FQ.f8 tca510e658f6k7 6 h11.2 h17.1 h20.1 h22 h23.1 h6 hh15 hh16 hh8)
               ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                ·exact False.elim (FQ.f16 tca510e658f6k15 2 bad h0 h1 h11.1 h12.2 h13 h17.2 h18.2 h20.2 h23.2 h27 h4 h6 h9 hh11 hh16 hh17)
                ·exact False.elim (FQ.f15 tca510e658f6k14 14 bad h0 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh14 hh17)
              ·exact False.elim (FQ.f14 tca510e658f6k13 12 bad h1 h12.1 h14.2 h15 h18.1 h20.1 h23.1 h27 h3 h6 h9 hh13 hh14 hh15)
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·exact False.elim (FQ.f15 tca510e658f6k14 15 bad h0 h1 h12.2 h13 h14.1 h17.2 h18.2 h20.1 h21 h22 h23.1 h27 h6 hh14 hh15)
              ·exact False.elim (FQ.f12 tca510e658f6k11 27 bad h0 h1 h15 h17.1 h20.1 h21 h22 h23.1 h27 h6 h9 hh15)
        ·rcases lt_or_ge u (5) with hh7|hh7
         ·exact False.elim (FQ.f15 tca510e658f6k14 16 bad h0 h1 h11.1 h12.1 h13 h18.1 h20.1 h23.1 h29 h3 h6 h9 hh1 hh4 hh7)
         ·rcases lt_or_ge g (9) with hh9|hh9
          ·rcases h30 with h30|h30|h30|h30|h30
           ·exact False.elim (FQ.f12 tca510e658f6k11 28 bad h0 h1 h11.1 h15 h20.1 h21 h23.1 h30 h6 h9 hh1 hh9)
           ·exact False.elim (FQ.f1 tca510e658f6k0 2 h30 hh9)
           ·exact False.elim (FQ.f1 tca510e658f6k0 3 h30 hh7)
           ·exact False.elim (FQ.f15 tca510e658f6k14 17 bad h0 h1 h11.1 h12.2 h15 h18.2 h20.2 h21 h23.2 h29 h30 h6 hh1 hh5 hh9)
           ·rcases lt_or_ge (u/4) (2) with hh11|hh11
            ·exact False.elim (FQ.f2 tca510e658f6k1 6 h30 hh11 hh7)
            ·exact False.elim (FQ.f15 tca510e658f6k14 18 bad h0 h1 h11.1 h12.2 h15 h18.2 h20.2 h21 h23.2 h28.1 h29 h6 hh1 hh11 hh9)
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact False.elim (FQ.f2 tca510e658f6k1 7 h17.2 hh10 hh9)
           ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
            ·exact False.elim (FQ.f13 tca510e658f6k12 23 bad h1 h11.2 h15 h17.1 h20.1 h21 h22 h23.1 h29 h6 h9 hh10 hh12)
            ·exact False.elim (FQ.f12 tca510e658f6k11 29 bad h0 h1 h11.1 h15 h20.1 h21 h22 h23.1 h29 h6 h9 hh12)
end ProximityPrize.SubmissionBinaryLower.T60
