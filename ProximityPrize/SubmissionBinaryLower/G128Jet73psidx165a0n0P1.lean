import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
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
private noncomputable def fg73r2:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r4:FQ.R:=.le (.v 0) (.k 128)
private noncomputable def fg73r5:FQ.R:=.le (.mul (4) (.v 1)) (.v 0)
private noncomputable def fg73r6:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def fg73r7:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r9:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r11:FQ.R:=.le (.v 0) (.k 174)
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r13:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r14:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 43))
private noncomputable def fg73r15:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 1)
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.add (.k 44) (.k 1))) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r17:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def fg73r18:FQ.R:=.le (.v 0) (.k 180)
private noncomputable def fg73r19:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r20:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r21:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r22:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r24:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r25:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (128) (.neg (.k 3)))
private noncomputable def fg73r26:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-3) (.k 128))
private noncomputable def fg73r27:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r28:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r30:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r32:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r33:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r34:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r35:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r36:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.v 1)) (.v 2))
private noncomputable def fg73r37:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 31))
private noncomputable def fg73r38:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r39:FQ.R:=.le (.add (.add (.v 4) (.v 2)) (.v 5)) (.k 1)
private noncomputable def fg73r40:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 3)) (.v 1))) (.mul (-2) (.k 128))
private noncomputable def fg73r41:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r42:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r43:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r44:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r45:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fg73r46:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def fg73r47:FQ.R:=.le (.v 3) (.k 86)
private noncomputable def fg73r48:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r49:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r50:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r51:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r52:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r53:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 42))
private noncomputable def fg73r54:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r55:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r56:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r57:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r58:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r59:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def fg73r60:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 0)) (.k 1)) (.v 4)) (.v 5)) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r61:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r62:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 0)
private noncomputable def fg73r63:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r64:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r65:FQ.R:=.le (.v 5) (.k 83)
private noncomputable def fg73r66:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 6))) (.mul (5) (.k 128))
private noncomputable def fg73r68:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r69:FQ.R:=.le (.sub (.mul (2) (.v 0)) (.mul (2) (.v 2))) (.v 4)
private noncomputable def fg73r70:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 0))) (.v 4)) (.v 3)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r71:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r72:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r73:FQ.R:=.le (.add (.v 2) (.v 7)) (.k 1)
private noncomputable def fg73r74:FQ.R:=.le (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 5)) (.v 0))
private noncomputable def fg73r75:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 1)) (.v 0))) (.k 128)
private noncomputable def fg73r76:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r77:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r78:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r79:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r80:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r82:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r83:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r84:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r85:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r86:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r87:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r89:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r90:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r92:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r93:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r94:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r95:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r96:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r97:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r98:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r100:FQ.R:=.le (.add (.v 5) (.v 6)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 7)) (.v 1)) (.mul (3) (.v 0))) (.mul (4) (.v 8))) (.v 6)) (.v 3)) (.v 0))
private noncomputable def fg73r101:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r102:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r103:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 57))
private noncomputable def fg73r104:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r105:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r106:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r107:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 2))
private noncomputable def fg73r108:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r109:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 2)
private noncomputable def fg73r110:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 8)) (.v 4)) (.sub (.add (.mul (3) (.v 8)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r111:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r112:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r113:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.k 1)) (.v 3)) (.v 2)))) (.mul (2) (.v 6))
private noncomputable def fg73r114:FQ.R:=.le (.add (.v 4) (.v 7)) (.k 1)
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.v 3)) (.v 2))
private noncomputable def fg73r116:FQ.R:=.le (.v 6) (.k 373)
private noncomputable def fg73r117:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 8)) (.v 2)) (.v 5))
private noncomputable def fg73r118:FQ.R:=.eq (.v 8) (.k 128)
private noncomputable def fg73r119:FQ.R:=.le (.sub (.v 5) (.v 3)) (.mul (2) (.k 42))
private noncomputable def fg73r120:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (6) (.k 128))
private noncomputable def fg73r121:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3732513382400) (.sub (.v 0) (.v 1))) (.mul (3638550874112) (.v 1))) (.mul (-3604389324800) (.v 2))) (.mul (935352436832) (.v 3))) (.mul (1991260043168) (.sub (.v 4) (.v 5)))) (.mul (-2926612480000) (.v 6))) (.mul (-548325310368) (.sub (.v 7) (.v 5)))) (.mul (79346872462) (.v 8))) (.mul (53450586112) (.v 9))) (.mul (79264789632) (.v 10))) (.mul (115838297344) (.v 11))) (.mul (13727947002) (.v 12))) (.mul (95897486586) (.v 13))) (.mul (12346219193) (.v 14))) (.k 0)
private noncomputable def fg73r122:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r123:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r124:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r125:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r126:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r129:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r130:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r131:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r132:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r133:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def fg73r134:FQ.R:=.le (.mul (0) (.k 128)) (.v 13)
private noncomputable def fg73r135:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r136:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r137:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r138:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r139:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r140:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fg73r141:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fg73r142:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r143:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r144:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fg73r145:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r146:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r147:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r148:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r149:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r150:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r151:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 3)))
private noncomputable def fg73r152:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r153:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r154:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r155:FQ.R:=.le (.mul (128) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r156:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r157:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r158:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-3) (.k 128))
private noncomputable def fg73r159:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r160:FQ.R:=.le (.mul (4) (.k 128)) (.v 14)
private noncomputable def fg73r161:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r162:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r163:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r164:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def fg73r165:FQ.R:=.le (.mul (-4) (.k 128)) (.v 12)
private noncomputable def fg73r166:FQ.R:=.le (.mul (-3) (.k 128)) (.v 13)
private noncomputable def fg73r167:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r168:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r169:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r170:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r171:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r172:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r173:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r174:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r175:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r176:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r177:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r178:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def fg73r179:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def fg73r180:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r181:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r182:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r183:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r184:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r185:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fg73r186:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r187:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r188:FQ.R:=.le (.mul (-8) (.k 128)) (.v 12)
private noncomputable def fg73r189:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def fg73r190:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r191:FQ.R:=.le (.mul (-12) (.k 128)) (.v 12)
private noncomputable def fg73r192:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r193:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r194:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fg73r195:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r196:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3732513382400) (.sub (.v 0) (.v 1))) (.mul (3638550874112) (.v 1))) (.mul (-3604389324800) (.v 2))) (.mul (935352436832) (.v 3))) (.mul (1991260043168) (.sub (.v 4) (.v 5)))) (.mul (-2926612480000) (.v 6))) (.mul (-548325310368) (.sub (.v 7) (.v 5)))) (.mul (79346872462) (.v 8))) (.mul (3604389324800) (.v 6))) (.mul (53450586112) (.v 9))) (.mul (79264789632) (.v 10))) (.mul (-1186982070296) (.v 11))) (.mul (115838297344) (.v 12))) (.mul (13727947002) (.v 13))) (.mul (95897486586) (.v 14))) (.mul (12346219193) (.v 15))) (.k 0)
private noncomputable def fg73r197:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r198:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r199:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fg73r200:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r201:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r202:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fg73r203:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fg73r204:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r205:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fg73r206:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fg73r207:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 13)
private noncomputable def fg73r208:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r209:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r210:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fg73r211:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r212:FQ.R:=.le (.mul (2) (.k 128)) (.v 15)
private noncomputable def fg73r213:FQ.R:=.le (.mul (6) (.k 128)) (.v 14)
private noncomputable def fg73r214:FQ.R:=.le (.mul (4) (.k 128)) (.v 12)
private noncomputable def fg73r215:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r216:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fg73r217:FQ.R:=.le (.mul (9) (.k 128)) (.v 13)
private noncomputable def fg73r218:FQ.R:=.le (.v 3) (.k 70)
private noncomputable def fg73r219:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r220:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fg73r221:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r222:FQ.R:=.le (.mul (4) (.k 128)) (.v 15)
private noncomputable def fg73r223:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def fg73r224:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r225:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fg73r226:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def fg73r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r228:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r229:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r230:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fg73r231:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fg73r232:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def fg73r233:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r234:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fg73r235:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r236:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r237:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r238:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r239:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r240:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r241:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fg73r242:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r243:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r244:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r245:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fg73r246:FQ.R:=.le (.mul (-5) (.k 128)) (.v 13)
private noncomputable def fg73r247:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def fg73r248:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def fg73r249:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def fg73r250:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r251:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def fg73r252:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r253:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def fg73r254:FQ.R:=.le (.mul (-9) (.k 128)) (.v 13)
private noncomputable def fg73r255:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r256:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r257:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r258:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r259:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fg73r260:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r261:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r262:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r263:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r264:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r265:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r266:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r267:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r268:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r269:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fg73r270:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r271:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r272:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r273:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 42))
private noncomputable def fg73r274:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r275:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 43))
private noncomputable def fg73r276:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r277:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def fg73r278:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 44))
private noncomputable def fg73r279:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def fg73r280:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 10)
private noncomputable def fg73r281:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r282:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r283:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fg73r284:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fg73r285:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def fg73r286:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def fg73r287:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fg73r288:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def fg73r289:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r290:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r291:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r292:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fg73r293:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fg73r294:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r295:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r296:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r297:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def fg73r298:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r299:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r300:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r301:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r302:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def fg73r303:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r304:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r305:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r306:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r307:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fg73r308:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def fg73r309:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def fg73r310:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def fg73r311:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 14)
private noncomputable def fg73r312:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def fg73r313:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 13)
private noncomputable def fg73r314:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r315:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 16))) (.v 15)
private noncomputable def fg73r316:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r317:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r318:FQ.R:=.le (.mul (4) (.v 11)) (.v 12)
private noncomputable def fg73r319:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def fg73r320:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 13)
private noncomputable def fg73r321:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 18))) (.v 15)
private noncomputable def fg73r322:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 18))) (.v 14)
private noncomputable def fg73r323:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 13)
private noncomputable def fg73r324:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r325:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 17))) (.v 15)
private noncomputable def fg73r326:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r327:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r328:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r329:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 16))) (.v 13)
private noncomputable def fg73r330:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 12)
private noncomputable def fg73r331:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 19))) (.v 14)
private noncomputable def fg73r332:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r333:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r334:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r335:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r336:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 19))) (.v 15)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r2,fg73r3],[1,2,1]⟩,⟨[fg73r4,fg73r5,fg73r6],[1,1,4]⟩,⟨[fg73r7,fg73r8,fg73r9],[1,1,4]⟩,⟨[fg73r7,fg73r10,fg73r9],[1,1,4]⟩,⟨[fg73r11,fg73r12,fg73r13],[1,1,2]⟩,⟨[fg73r1,fg73r14,fg73r15],[2,1,1]⟩,⟨[fg73r16,fg73r17,fg73r18],[1,2,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r19,fg73r20],[1,1]⟩,⟨[fg73r21,fg73r22],[1,1]⟩,⟨[fg73r23,fg73r24],[-1,1]⟩,⟨[fg73r23,fg73r25],[-1,1]⟩,⟨[fg73r23,fg73r26],[-1,1]⟩,⟨[fg73r27,fg73r24],[1,1]⟩,⟨[fg73r28,fg73r29],[1,-1]⟩,⟨[fg73r28,fg73r30],[1,1]⟩,⟨[fg73r31,fg73r28],[-1,1]⟩,⟨[fg73r31,fg73r29],[1,-1]⟩,⟨[fg73r31,fg73r30],[1,1]⟩,⟨[fg73r32,fg73r33],[1,1]⟩,⟨[fg73r28,fg73r33],[1,1]⟩,⟨[fg73r29,fg73r30],[1,1]⟩,⟨[fg73r32,fg73r30],[1,1]⟩,⟨[fg73r28,fg73r34],[1,1]⟩,⟨[fg73r32,fg73r34],[1,1]⟩,⟨[fg73r29,fg73r34],[1,1]⟩,⟨[fg73r28,fg73r35],[1,1]⟩,⟨[fg73r32,fg73r35],[1,1]⟩,⟨[fg73r29,fg73r35],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r36,fg73r37,fg73r38,fg73r39,fg73r40],[4,4,4,4,1]⟩,⟨[fg73r41,fg73r42,fg73r43,fg73r44,fg73r45,fg73r46,fg73r47],[3,3,1,3,4,2,8]⟩,⟨[fg73r9,fg73r48,fg73r49,fg73r50,fg73r51,fg73r52,fg73r53],[8,2,3,19,3,6,12]⟩,⟨[fg73r41,fg73r54,fg73r55,fg73r56,fg73r57,fg73r58],[1,1,1,2,-3,1]⟩,⟨[fg73r59,fg73r60,fg73r52,fg73r50,fg73r61,fg73r57],[1,1,1,2,-3,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 6 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r1,fg73r13,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66,fg73r67],[12,4,12,4,28,12,4,-1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 7 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r68,fg73r64,fg73r69,fg73r70,fg73r71,fg73r72,fg73r73,fg73r74,fg73r75],[4,1,1,1,2,51,43,2,-1]⟩,⟨[fg73r76,fg73r77,fg73r71,fg73r78,fg73r79,fg73r52,fg73r41,fg73r80,fg73r81],[2,4,1,1,1,2,51,43,-1]⟩,⟨[fg73r76,fg73r77,fg73r71,fg73r78,fg73r79,fg73r52,fg73r41,fg73r80,fg73r82],[2,4,1,1,1,2,51,43,1]⟩,⟨[fg73r83,fg73r84,fg73r85,fg73r86,fg73r71,fg73r87,fg73r64,fg73r88,fg73r89],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r41,fg73r13,fg73r90,fg73r91,fg73r71,fg73r92,fg73r93,fg73r94,fg73r95],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r96,fg73r97,fg73r86,fg73r71,fg73r64,fg73r98,fg73r72,fg73r89,fg73r99],[20,-4,24,56,4,8,8,8,-1]⟩]
private theorem fg73k5:WidePrice73.allOkay73 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r1,fg73r97,fg73r100,fg73r101,fg73r64,fg73r71,fg73r102,fg73r89,fg73r103,fg73r104],[8,-6,2,8,4,4,8,12,10,1]⟩,⟨[fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r71,fg73r110,fg73r111,fg73r13,fg73r112],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[fg73r113,fg73r72,fg73r114,fg73r115,fg73r116,fg73r117,fg73r118,fg73r56,fg73r119,fg73r120],[1,42,42,15,2,25,50,20,5,-10]⟩]
private theorem fg73k6:WidePrice73.allOkay73 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r121,fg73r122,fg73r123,fg73r124,fg73r125,fg73r101,fg73r126,fg73r41,fg73r127,fg73r128,fg73r52,fg73r129,fg73r130,fg73r131,fg73r132],[1,-935352436832,721467366400,1483677747200,721467366400,79346872462,93962508288,2154873126912,53450586112,79264789632,805900902400,115838297344,13727947002,95897486586,12346219193]⟩,⟨[fg73r121,fg73r122,fg73r123,fg73r124,fg73r125,fg73r101,fg73r126,fg73r41,fg73r127,fg73r128,fg73r52,fg73r129,fg73r130,fg73r131,fg73r133],[1,-935352436832,721467366400,1483677747200,721467366400,79346872462,93962508288,2154873126912,53450586112,79264789632,805900902400,115838297344,13727947002,95897486586,12346219193]⟩,⟨[fg73r121,fg73r122,fg73r123,fg73r124,fg73r125,fg73r101,fg73r126,fg73r41,fg73r127,fg73r128,fg73r52,fg73r129,fg73r130,fg73r134,fg73r132],[1,-935352436832,721467366400,1483677747200,721467366400,79346872462,93962508288,2154873126912,53450586112,79264789632,805900902400,115838297344,13727947002,95897486586,12346219193]⟩,⟨[fg73r121,fg73r122,fg73r123,fg73r124,fg73r125,fg73r101,fg73r126,fg73r41,fg73r127,fg73r128,fg73r52,fg73r129,fg73r130,fg73r134,fg73r133],[1,-935352436832,721467366400,1483677747200,721467366400,79346872462,93962508288,2154873126912,53450586112,79264789632,805900902400,115838297344,13727947002,95897486586,12346219193]⟩,⟨[fg73r121,fg73r135,fg73r136,fg73r101,fg73r126,fg73r41,fg73r137,fg73r127,fg73r138,fg73r139,fg73r140,fg73r141,fg73r142,fg73r143,fg73r144,fg73r145],[3,8779837440000,4328804198400,238040617386,281887524864,10915652622336,3573983803136,160351758336,279231657472,237794368896,347514892032,41183841006,287692459758,877049438464,37038657579,1369893509358]⟩,⟨[fg73r121,fg73r135,fg73r136,fg73r101,fg73r126,fg73r41,fg73r137,fg73r127,fg73r138,fg73r139,fg73r140,fg73r141,fg73r142,fg73r143,fg73r133,fg73r145],[3,8779837440000,4328804198400,238040617386,281887524864,10915652622336,3573983803136,160351758336,279231657472,237794368896,347514892032,41183841006,287692459758,877049438464,37038657579,1369893509358]⟩,⟨[fg73r121,fg73r135,fg73r136,fg73r101,fg73r126,fg73r41,fg73r137,fg73r127,fg73r138,fg73r139,fg73r140,fg73r141,fg73r134,fg73r143,fg73r144,fg73r145],[3,8779837440000,4328804198400,238040617386,281887524864,10915652622336,3573983803136,160351758336,279231657472,237794368896,347514892032,41183841006,287692459758,877049438464,37038657579,1369893509358]⟩,⟨[fg73r121,fg73r135,fg73r136,fg73r101,fg73r126,fg73r41,fg73r137,fg73r127,fg73r138,fg73r139,fg73r140,fg73r141,fg73r134,fg73r143,fg73r133,fg73r145],[3,8779837440000,4328804198400,238040617386,281887524864,10915652622336,3573983803136,160351758336,279231657472,237794368896,347514892032,41183841006,287692459758,877049438464,37038657579,1369893509358]⟩,⟨[fg73r121,fg73r146,fg73r147,fg73r136,fg73r139,fg73r101,fg73r126,fg73r137,fg73r127,fg73r148,fg73r41,fg73r140,fg73r141,fg73r149,fg73r150,fg73r151],[1,199272593664,2926612480000,1442934732800,79264789632,79346872462,93962508288,1284405153536,53450586112,3604389324800,711938394112,115838297344,13727947002,95897486586,12346219193,360733683200]⟩,⟨[fg73r121,fg73r152,fg73r49,fg73r153,fg73r148,fg73r101,fg73r13,fg73r154,fg73r41,fg73r127,fg73r140,fg73r141,fg73r149,fg73r147,fg73r150,fg73r155],[3,237794368896,3853215460608,5812481945600,4878456985600,238040617386,1201790222336,1483677747200,6746506905600,160351758336,347514892032,41183841006,287692459758,2967355494400,37038657579,370919436800]⟩,⟨[fg73r121,fg73r154,fg73r156,fg73r101,fg73r13,fg73r153,fg73r135,fg73r127,fg73r49,fg73r139,fg73r52,fg73r140,fg73r141,fg73r149,fg73r150,fg73r155],[1,1304047782400,2428465600000,79346872462,1210085274112,2746982515200,179629964800,53450586112,1284405153536,79264789632,1791431769600,115838297344,13727947002,95897486586,12346219193,326011945600]⟩,⟨[fg73r121,fg73r148,fg73r135,fg73r153,fg73r101,fg73r126,fg73r157,fg73r127,fg73r49,fg73r139,fg73r41,fg73r140,fg73r141,fg73r149,fg73r150],[1,2120711577600,1483677747200,1442934732800,79346872462,93962508288,1483677747200,53450586112,1284405153536,79264789632,5122228621312,115838297344,13727947002,95897486586,12346219193]⟩,⟨[fg73r121,fg73r146,fg73r147,fg73r136,fg73r139,fg73r101,fg73r126,fg73r41,fg73r137,fg73r127,fg73r148,fg73r140,fg73r141,fg73r149,fg73r150,fg73r158],[1,199272593664,2926612480000,1442934732800,79264789632,79346872462,93962508288,711938394112,1284405153536,53450586112,3604389324800,115838297344,13727947002,95897486586,12346219193,360733683200]⟩,⟨[fg73r121,fg73r146,fg73r147,fg73r136,fg73r139,fg73r101,fg73r126,fg73r41,fg73r137,fg73r127,fg73r148,fg73r140,fg73r141,fg73r149,fg73r159,fg73r160],[1,199272593664,2926612480000,1442934732800,79264789632,79346872462,93962508288,711938394112,1284405153536,53450586112,3604389324800,115838297344,13727947002,95897486586,360733683200,12346219193]⟩,⟨[fg73r121,fg73r139,fg73r135,fg73r136,fg73r41,fg73r101,fg73r126,fg73r143,fg73r127,fg73r138,fg73r140,fg73r141,fg73r149,fg73r161,fg73r150,fg73r159],[1,79264789632,2926612480000,1442934732800,3638550874112,79346872462,93962508288,1483677747200,53450586112,1284405153536,115838297344,13727947002,95897486586,-3573983803136,12346219193,360733683200]⟩]
private theorem fg73k7:WidePrice73.allOkay73 15 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r121,fg73r162,fg73r163,fg73r135,fg73r125,fg73r147,fg73r101,fg73r126,fg73r164,fg73r128,fg73r38,fg73r140,fg73r165,fg73r166,fg73r41,fg73r144,fg73r167],[3,53450586112,6856309616640,5362594744320,2725286615040,424703150080,238040617386,281887524864,7658068408320,237794368896,1121769031680,347514892032,41183841006,287692459758,4451033241600,37038657579,-3150537290824]⟩,⟨[fg73r121,fg73r163,fg73r135,fg73r125,fg73r147,fg73r101,fg73r126,fg73r164,fg73r128,fg73r38,fg73r162,fg73r140,fg73r165,fg73r166,fg73r41,fg73r133,fg73r167],[3,6856309616640,5362594744320,2725286615040,424703150080,238040617386,281887524864,7658068408320,237794368896,1121769031680,53450586112,347514892032,41183841006,287692459758,4451033241600,37038657579,-3150537290824]⟩,⟨[fg73r121,fg73r163,fg73r135,fg73r125,fg73r147,fg73r101,fg73r126,fg73r164,fg73r128,fg73r38,fg73r162,fg73r140,fg73r165,fg73r134,fg73r41,fg73r144,fg73r167],[3,6856309616640,5362594744320,2725286615040,424703150080,238040617386,281887524864,7658068408320,237794368896,1121769031680,53450586112,347514892032,41183841006,287692459758,4451033241600,37038657579,-3150537290824]⟩,⟨[fg73r121,fg73r163,fg73r135,fg73r125,fg73r147,fg73r101,fg73r126,fg73r164,fg73r128,fg73r38,fg73r162,fg73r140,fg73r165,fg73r134,fg73r41,fg73r133,fg73r167],[3,6856309616640,5362594744320,2725286615040,424703150080,238040617386,281887524864,7658068408320,237794368896,1121769031680,53450586112,347514892032,41183841006,287692459758,4451033241600,37038657579,-3150537290824]⟩,⟨[fg73r121,fg73r168,fg73r124,fg73r52,fg73r85,fg73r101,fg73r126,fg73r169,fg73r41,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r163,fg73r144,fg73r167],[1,26725293056,2792986014720,1447076843520,373923010560,79346872462,93962508288,294209315840,230652026880,642202576768,721467366400,115838297344,13727947002,95897486586,267252930560,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r124,fg73r52,fg73r85,fg73r101,fg73r126,fg73r169,fg73r41,fg73r170,fg73r139,fg73r168,fg73r140,fg73r165,fg73r166,fg73r163,fg73r133,fg73r167],[1,2792986014720,1447076843520,373923010560,79346872462,93962508288,294209315840,230652026880,642202576768,721467366400,26725293056,115838297344,13727947002,95897486586,267252930560,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r124,fg73r52,fg73r85,fg73r101,fg73r126,fg73r169,fg73r41,fg73r170,fg73r139,fg73r168,fg73r140,fg73r165,fg73r134,fg73r163,fg73r144,fg73r167],[1,2792986014720,1447076843520,373923010560,79346872462,93962508288,294209315840,230652026880,642202576768,721467366400,26725293056,115838297344,13727947002,95897486586,267252930560,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r124,fg73r52,fg73r85,fg73r101,fg73r126,fg73r169,fg73r41,fg73r170,fg73r139,fg73r168,fg73r140,fg73r165,fg73r134,fg73r163,fg73r133,fg73r167],[1,2792986014720,1447076843520,373923010560,79346872462,93962508288,294209315840,230652026880,642202576768,721467366400,26725293056,115838297344,13727947002,95897486586,267252930560,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r85,fg73r163,fg73r170,fg73r71,fg73r101,fg73r126,fg73r41,fg73r171,fg73r124,fg73r52,fg73r139,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[1,373923010560,267252930560,642202576768,1496847503360,79346872462,93962508288,230652026880,26725293056,3087195330560,2035495475200,721467366400,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r163,fg73r172,fg73r85,fg73r124,fg73r101,fg73r126,fg73r170,fg73r123,fg73r41,fg73r52,fg73r139,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[1,267252930560,26725293056,801758791680,2018183608320,79346872462,93962508288,642202576768,106670080000,230652026880,431977891840,721467366400,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r173,fg73r174,fg73r175,fg73r41,fg73r101,fg73r126,fg73r170,fg73r124,fg73r52,fg73r139,fg73r140,fg73r165,fg73r166,fg73r85,fg73r144,fg73r167],[25,299369500672,368762825728,2081799751680,9671890933760,1983671811550,2349062707200,16055064419200,53230323210240,16350913300480,18036684160000,2895957433600,343198675050,2397437164650,24534512302080,308655479825,-12527275994200]⟩,⟨[fg73r121,fg73r176,fg73r124,fg73r170,fg73r123,fg73r41,fg73r101,fg73r126,fg73r163,fg73r52,fg73r139,fg73r140,fg73r165,fg73r166,fg73r85,fg73r144,fg73r167],[3,13362646528,6054550824960,1926607730304,52757309440,691956080640,238040617386,281887524864,534505861120,1295933675520,2164402099200,347514892032,41183841006,287692459758,2672529305600,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r177,fg73r124,fg73r41,fg73r163,fg73r71,fg73r101,fg73r126,fg73r170,fg73r52,fg73r139,fg73r140,fg73r165,fg73r166,fg73r85,fg73r144,fg73r167],[3,6681323264,6589056686080,691956080640,267252930560,481748551680,238040617386,281887524864,1926607730304,2364945397760,2164402099200,347514892032,41183841006,287692459758,2725286615040,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r85,fg73r124,fg73r52,fg73r41,fg73r101,fg73r126,fg73r178,fg73r171,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r71,fg73r144,fg73r167],[1,373923010560,3087195330560,2035495475200,497904957440,79346872462,93962508288,267252930560,26725293056,642202576768,721467366400,115838297344,13727947002,95897486586,1496847503360,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r41,fg73r172,fg73r178,fg73r170,fg73r52,fg73r101,fg73r126,fg73r123,fg73r85,fg73r139,fg73r140,fg73r165,fg73r166,fg73r124,fg73r144,fg73r167],[1,497904957440,26725293056,267252930560,642202576768,431977891840,79346872462,93962508288,106670080000,801758791680,721467366400,115838297344,13727947002,95897486586,2018183608320,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r173,fg73r174,fg73r85,fg73r41,fg73r101,fg73r126,fg73r71,fg73r52,fg73r125,fg73r139,fg73r140,fg73r165,fg73r166,fg73r124,fg73r144,fg73r167],[1,13362646528,13362646528,533479225472,497904957440,79346872462,93962508288,468719264128,1716383045376,642202576768,79264789632,115838297344,13727947002,95897486586,2018183608320,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r176,fg73r41,fg73r125,fg73r52,fg73r101,fg73r126,fg73r178,fg73r71,fg73r85,fg73r139,fg73r140,fg73r165,fg73r166,fg73r124,fg73r144,fg73r167],[3,13362646528,1226461941760,1926607730304,5149149136128,238040617386,281887524864,534505861120,1873850420864,798678884736,237794368896,347514892032,41183841006,287692459758,6054550824960,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r177,fg73r178,fg73r41,fg73r52,fg73r85,fg73r101,fg73r126,fg73r170,fg73r179,fg73r139,fg73r140,fg73r165,fg73r166,fg73r124,fg73r144,fg73r167],[3,6681323264,749001482240,1440957562880,1401448294400,2484412339200,238040617386,281887524864,1926607730304,240874275840,2164402099200,347514892032,41183841006,287692459758,6107308134400,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r125,fg73r52,fg73r124,fg73r101,fg73r126,fg73r41,fg73r147,fg73r128,fg73r38,fg73r173,fg73r140,fg73r165,fg73r166,fg73r163,fg73r133,fg73r167],[1,1442934732800,1179823912960,949171886080,79346872462,93962508288,765157888000,400879395840,79264789632,1442934732800,26725293056,115838297344,13727947002,95897486586,801758791680,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r125,fg73r52,fg73r124,fg73r101,fg73r126,fg73r41,fg73r147,fg73r128,fg73r38,fg73r173,fg73r140,fg73r165,fg73r134,fg73r163,fg73r144,fg73r167],[1,1442934732800,1179823912960,949171886080,79346872462,93962508288,765157888000,400879395840,79264789632,1442934732800,26725293056,115838297344,13727947002,95897486586,801758791680,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r125,fg73r52,fg73r124,fg73r101,fg73r126,fg73r41,fg73r147,fg73r128,fg73r38,fg73r173,fg73r140,fg73r165,fg73r134,fg73r163,fg73r133,fg73r167],[1,1442934732800,1179823912960,949171886080,79346872462,93962508288,765157888000,400879395840,79264789632,1442934732800,26725293056,115838297344,13727947002,95897486586,801758791680,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r180,fg73r170,fg73r41,fg73r123,fg73r124,fg73r101,fg73r126,fg73r179,fg73r52,fg73r139,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[1,26725293056,642202576768,230652026880,507549475840,2285436538880,79346872462,93962508288,400879395840,966483752960,721467366400,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r170,fg73r41,fg73r123,fg73r124,fg73r101,fg73r126,fg73r179,fg73r52,fg73r139,fg73r180,fg73r140,fg73r165,fg73r166,fg73r133,fg73r167],[1,642202576768,230652026880,507549475840,2285436538880,79346872462,93962508288,400879395840,966483752960,721467366400,26725293056,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r170,fg73r41,fg73r123,fg73r124,fg73r101,fg73r126,fg73r179,fg73r52,fg73r139,fg73r180,fg73r140,fg73r165,fg73r134,fg73r144,fg73r167],[1,642202576768,230652026880,507549475840,2285436538880,79346872462,93962508288,400879395840,966483752960,721467366400,26725293056,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r170,fg73r41,fg73r123,fg73r124,fg73r101,fg73r126,fg73r179,fg73r52,fg73r139,fg73r180,fg73r140,fg73r165,fg73r134,fg73r133,fg73r167],[1,642202576768,230652026880,507549475840,2285436538880,79346872462,93962508288,400879395840,966483752960,721467366400,26725293056,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r163,fg73r41,fg73r85,fg73r52,fg73r101,fg73r126,fg73r171,fg73r124,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r71,fg73r144,fg73r167],[1,267252930560,230652026880,373923010560,2035495475200,79346872462,93962508288,26725293056,3087195330560,642202576768,721467366400,115838297344,13727947002,95897486586,1496847503360,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r41,fg73r85,fg73r52,fg73r101,fg73r126,fg73r171,fg73r124,fg73r170,fg73r139,fg73r163,fg73r140,fg73r165,fg73r166,fg73r71,fg73r133,fg73r167],[1,230652026880,373923010560,2035495475200,79346872462,93962508288,26725293056,3087195330560,642202576768,721467366400,267252930560,115838297344,13727947002,95897486586,1496847503360,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r163,fg73r172,fg73r124,fg73r41,fg73r71,fg73r101,fg73r126,fg73r139,fg73r125,fg73r85,fg73r52,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[1,267252930560,26725293056,2018183608320,230652026880,535532496768,79346872462,93962508288,79264789632,642202576768,266226294912,1716383045376,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r172,fg73r124,fg73r41,fg73r71,fg73r101,fg73r126,fg73r139,fg73r125,fg73r85,fg73r52,fg73r163,fg73r140,fg73r165,fg73r166,fg73r133,fg73r167],[1,26725293056,2018183608320,230652026880,535532496768,79346872462,93962508288,79264789632,642202576768,266226294912,1716383045376,267252930560,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r181,fg73r174,fg73r52,fg73r169,fg73r85,fg73r101,fg73r126,fg73r124,fg73r41,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[1,7288716288,19436576768,232290795520,294209315840,908428871680,79346872462,93962508288,1918340060160,303539189760,642202576768,721467366400,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r174,fg73r52,fg73r169,fg73r85,fg73r101,fg73r126,fg73r124,fg73r41,fg73r170,fg73r139,fg73r181,fg73r140,fg73r165,fg73r166,fg73r133,fg73r167],[1,19436576768,232290795520,294209315840,908428871680,79346872462,93962508288,1918340060160,303539189760,642202576768,721467366400,7288716288,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r176,fg73r123,fg73r41,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r52,fg73r144,fg73r167],[3,13362646528,52757309440,691956080640,2672529305600,238040617386,281887524864,6054550824960,534505861120,1926607730304,2164402099200,347514892032,41183841006,287692459758,1295933675520,37038657579,-1503273119304]⟩]
private theorem fg73k8:WidePrice73.allOkay73 16 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r121,fg73r123,fg73r41,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r176,fg73r140,fg73r165,fg73r166,fg73r52,fg73r133,fg73r167],[3,52757309440,691956080640,2672529305600,238040617386,281887524864,6054550824960,534505861120,1926607730304,2164402099200,13362646528,347514892032,41183841006,287692459758,1295933675520,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r177,fg73r169,fg73r41,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r52,fg73r144,fg73r167],[3,6681323264,481748551680,691956080640,2725286615040,238040617386,281887524864,6107308134400,267252930560,1926607730304,2164402099200,347514892032,41183841006,287692459758,1401448294400,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r169,fg73r41,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r177,fg73r140,fg73r165,fg73r166,fg73r52,fg73r133,fg73r167],[3,481748551680,691956080640,2725286615040,238040617386,281887524864,6107308134400,267252930560,1926607730304,2164402099200,6681323264,347514892032,41183841006,287692459758,1401448294400,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r162,fg73r135,fg73r41,fg73r101,fg73r126,fg73r125,fg73r147,fg73r128,fg73r38,fg73r181,fg73r140,fg73r165,fg73r134,fg73r163,fg73r144,fg73r167],[15,11983983616,26812973721600,33742268820480,1190203086930,1409437624320,13626433075200,1485343383040,1188971844480,5608845158400,382903420416,1737574460160,205919205030,1438462298790,30452513879040,185193287895,-7456445678440]⟩,⟨[fg73r121,fg73r162,fg73r135,fg73r41,fg73r101,fg73r126,fg73r125,fg73r147,fg73r128,fg73r38,fg73r181,fg73r140,fg73r165,fg73r134,fg73r163,fg73r133,fg73r167],[15,11983983616,26812973721600,33742268820480,1190203086930,1409437624320,13626433075200,1485343383040,1188971844480,5608845158400,382903420416,1737574460160,205919205030,1438462298790,30452513879040,185193287895,-7456445678440]⟩,⟨[fg73r121,fg73r163,fg73r52,fg73r85,fg73r41,fg73r101,fg73r126,fg73r171,fg73r71,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r124,fg73r144,fg73r167],[1,267252930560,2035495475200,373923010560,230652026880,79346872462,93962508288,26725293056,1496847503360,642202576768,721467366400,115838297344,13727947002,95897486586,3087195330560,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r52,fg73r85,fg73r41,fg73r101,fg73r126,fg73r171,fg73r71,fg73r170,fg73r139,fg73r163,fg73r140,fg73r165,fg73r166,fg73r124,fg73r133,fg73r167],[1,2035495475200,373923010560,230652026880,79346872462,93962508288,26725293056,1496847503360,642202576768,721467366400,267252930560,115838297344,13727947002,95897486586,3087195330560,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r163,fg73r172,fg73r139,fg73r71,fg73r101,fg73r126,fg73r125,fg73r124,fg73r41,fg73r85,fg73r52,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[1,267252930560,26725293056,79264789632,535532496768,79346872462,93962508288,642202576768,2018183608320,230652026880,266226294912,1716383045376,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r172,fg73r139,fg73r71,fg73r101,fg73r126,fg73r125,fg73r124,fg73r41,fg73r85,fg73r52,fg73r163,fg73r140,fg73r165,fg73r166,fg73r133,fg73r167],[1,26725293056,79264789632,535532496768,79346872462,93962508288,642202576768,2018183608320,230652026880,266226294912,1716383045376,267252930560,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r182,fg73r174,fg73r52,fg73r169,fg73r85,fg73r101,fg73r126,fg73r124,fg73r41,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[5,40087939584,93538525696,1489446210560,1671486277120,4542144358400,396734362310,469812541440,9755696417280,1153260134400,3211012883840,3607336832000,579191486720,68639735010,479487432930,61731095965,-2505455198840]⟩,⟨[fg73r121,fg73r174,fg73r52,fg73r169,fg73r85,fg73r101,fg73r126,fg73r124,fg73r41,fg73r170,fg73r139,fg73r182,fg73r140,fg73r165,fg73r166,fg73r133,fg73r167],[5,93538525696,1489446210560,1671486277120,4542144358400,396734362310,469812541440,9755696417280,1153260134400,3211012883840,3607336832000,40087939584,579191486720,68639735010,479487432930,61731095965,-2505455198840]⟩,⟨[fg73r121,fg73r176,fg73r41,fg73r52,fg73r123,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r144,fg73r167],[3,13362646528,691956080640,1295933675520,52757309440,2672529305600,238040617386,281887524864,6054550824960,534505861120,1926607730304,2164402099200,347514892032,41183841006,287692459758,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r41,fg73r52,fg73r123,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r176,fg73r140,fg73r165,fg73r166,fg73r133,fg73r167],[3,691956080640,1295933675520,52757309440,2672529305600,238040617386,281887524864,6054550824960,534505861120,1926607730304,2164402099200,13362646528,347514892032,41183841006,287692459758,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r177,fg73r41,fg73r169,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r52,fg73r144,fg73r167],[3,6681323264,691956080640,481748551680,2725286615040,238040617386,281887524864,6107308134400,267252930560,1926607730304,2164402099200,347514892032,41183841006,287692459758,1401448294400,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r41,fg73r169,fg73r85,fg73r101,fg73r126,fg73r124,fg73r163,fg73r170,fg73r139,fg73r177,fg73r140,fg73r165,fg73r166,fg73r52,fg73r133,fg73r167],[3,691956080640,481748551680,2725286615040,238040617386,281887524864,6107308134400,267252930560,1926607730304,2164402099200,6681323264,347514892032,41183841006,287692459758,1401448294400,37038657579,-1503273119304]⟩,⟨[fg73r121,fg73r124,fg73r41,fg73r148,fg73r101,fg73r126,fg73r123,fg73r147,fg73r170,fg73r139,fg73r182,fg73r140,fg73r165,fg73r134,fg73r163,fg73r144,fg73r167],[1,414666024960,230652026880,2775057274880,79346872462,93962508288,908428871680,1469891118080,642202576768,721467366400,26725293056,115838297344,13727947002,95897486586,1870770513920,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r124,fg73r41,fg73r148,fg73r101,fg73r126,fg73r123,fg73r147,fg73r170,fg73r139,fg73r182,fg73r140,fg73r165,fg73r134,fg73r163,fg73r133,fg73r167],[1,414666024960,230652026880,2775057274880,79346872462,93962508288,908428871680,1469891118080,642202576768,721467366400,26725293056,115838297344,13727947002,95897486586,1870770513920,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r182,fg73r124,fg73r135,fg73r41,fg73r101,fg73r126,fg73r183,fg73r184,fg73r170,fg73r139,fg73r140,fg73r165,fg73r166,fg73r185,fg73r144,fg73r167],[1,26725293056,414666024960,2378319989760,4479742530560,79346872462,93962508288,4649969899520,396737285120,47096649088,126361438720,115838297344,13727947002,95897486586,2267507799040,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r124,fg73r135,fg73r41,fg73r101,fg73r126,fg73r183,fg73r184,fg73r170,fg73r139,fg73r182,fg73r140,fg73r165,fg73r166,fg73r185,fg73r133,fg73r167],[1,414666024960,2378319989760,4479742530560,79346872462,93962508288,4649969899520,396737285120,47096649088,126361438720,26725293056,115838297344,13727947002,95897486586,2267507799040,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r124,fg73r135,fg73r41,fg73r101,fg73r126,fg73r183,fg73r184,fg73r170,fg73r139,fg73r182,fg73r140,fg73r165,fg73r134,fg73r185,fg73r144,fg73r167],[1,414666024960,2378319989760,4479742530560,79346872462,93962508288,4649969899520,396737285120,47096649088,126361438720,26725293056,115838297344,13727947002,95897486586,2267507799040,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r124,fg73r135,fg73r41,fg73r101,fg73r126,fg73r183,fg73r184,fg73r170,fg73r139,fg73r182,fg73r140,fg73r165,fg73r134,fg73r185,fg73r133,fg73r167],[1,414666024960,2378319989760,4479742530560,79346872462,93962508288,4649969899520,396737285120,47096649088,126361438720,26725293056,115838297344,13727947002,95897486586,2267507799040,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r162,fg73r169,fg73r186,fg73r184,fg73r101,fg73r126,fg73r187,fg73r124,fg73r125,fg73r85,fg73r140,fg73r188,fg73r189,fg73r52,fg73r144,fg73r190],[3,33634388704,1780935710144,605174802336,801758791680,238040617386,281887524864,59448592224,8255076387136,59346148224,457248081120,347514892032,41183841006,287692459758,6617435888000,37038657579,-1632344136904]⟩,⟨[fg73r121,fg73r162,fg73r163,fg73r135,fg73r125,fg73r147,fg73r101,fg73r126,fg73r164,fg73r128,fg73r38,fg73r140,fg73r188,fg73r189,fg73r41,fg73r144,fg73r190],[3,53450586112,6856309616640,5362594744320,2725286615040,424703150080,238040617386,281887524864,7658068408320,237794368896,1121769031680,347514892032,41183841006,287692459758,4451033241600,37038657579,-3150537290824]⟩,⟨[fg73r121,fg73r168,fg73r124,fg73r52,fg73r85,fg73r101,fg73r126,fg73r169,fg73r41,fg73r170,fg73r139,fg73r140,fg73r188,fg73r189,fg73r163,fg73r144,fg73r190],[1,26725293056,2792986014720,1447076843520,373923010560,79346872462,93962508288,294209315840,230652026880,642202576768,721467366400,115838297344,13727947002,95897486586,267252930560,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r173,fg73r125,fg73r52,fg73r124,fg73r101,fg73r126,fg73r41,fg73r147,fg73r128,fg73r38,fg73r140,fg73r188,fg73r189,fg73r163,fg73r144,fg73r190],[1,26725293056,1442934732800,1179823912960,949171886080,79346872462,93962508288,765157888000,400879395840,79264789632,1442934732800,115838297344,13727947002,95897486586,801758791680,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r180,fg73r170,fg73r41,fg73r123,fg73r124,fg73r101,fg73r126,fg73r179,fg73r52,fg73r139,fg73r140,fg73r188,fg73r189,fg73r144,fg73r190],[1,26725293056,642202576768,230652026880,507549475840,2285436538880,79346872462,93962508288,400879395840,966483752960,721467366400,115838297344,13727947002,95897486586,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r181,fg73r162,fg73r135,fg73r41,fg73r101,fg73r126,fg73r125,fg73r147,fg73r128,fg73r38,fg73r140,fg73r188,fg73r189,fg73r163,fg73r144,fg73r190],[15,382903420416,11983983616,26812973721600,33742268820480,1190203086930,1409437624320,13626433075200,1485343383040,1188971844480,5608845158400,1737574460160,205919205030,1438462298790,30452513879040,185193287895,-7456445678440]⟩,⟨[fg73r121,fg73r182,fg73r124,fg73r41,fg73r148,fg73r101,fg73r126,fg73r123,fg73r147,fg73r170,fg73r139,fg73r140,fg73r188,fg73r189,fg73r163,fg73r144,fg73r190],[1,26725293056,414666024960,230652026880,2775057274880,79346872462,93962508288,908428871680,1469891118080,642202576768,721467366400,115838297344,13727947002,95897486586,1870770513920,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r182,fg73r124,fg73r135,fg73r41,fg73r101,fg73r126,fg73r183,fg73r184,fg73r170,fg73r139,fg73r140,fg73r188,fg73r189,fg73r185,fg73r144,fg73r190],[1,26725293056,414666024960,2378319989760,4479742530560,79346872462,93962508288,4649969899520,396737285120,47096649088,126361438720,115838297344,13727947002,95897486586,2267507799040,12346219193,-501091039768]⟩,⟨[fg73r121,fg73r162,fg73r169,fg73r125,fg73r186,fg73r52,fg73r101,fg73r126,fg73r187,fg73r124,fg73r85,fg73r184,fg73r140,fg73r191,fg73r189,fg73r144,fg73r192],[3,33634388704,1780935710144,59346148224,605174802336,6617435888000,238040617386,281887524864,59448592224,8255076387136,457248081120,801758791680,347514892032,41183841006,287692459758,37038657579,1632344136904]⟩,⟨[fg73r121,fg73r162,fg73r163,fg73r135,fg73r125,fg73r147,fg73r101,fg73r126,fg73r164,fg73r128,fg73r38,fg73r140,fg73r191,fg73r189,fg73r41,fg73r144,fg73r192],[3,53450586112,6856309616640,5362594744320,2725286615040,424703150080,238040617386,281887524864,7658068408320,237794368896,1121769031680,347514892032,41183841006,287692459758,4451033241600,37038657579,3150537290824]⟩,⟨[fg73r121,fg73r168,fg73r124,fg73r52,fg73r85,fg73r101,fg73r126,fg73r169,fg73r41,fg73r170,fg73r139,fg73r140,fg73r191,fg73r189,fg73r163,fg73r144,fg73r192],[1,26725293056,2792986014720,1447076843520,373923010560,79346872462,93962508288,294209315840,230652026880,642202576768,721467366400,115838297344,13727947002,95897486586,267252930560,12346219193,501091039768]⟩]
private theorem fg73k9:WidePrice73.allOkay73 16 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r121,fg73r173,fg73r125,fg73r52,fg73r124,fg73r101,fg73r126,fg73r41,fg73r147,fg73r128,fg73r38,fg73r140,fg73r191,fg73r189,fg73r163,fg73r144,fg73r192],[1,26725293056,1442934732800,1179823912960,949171886080,79346872462,93962508288,765157888000,400879395840,79264789632,1442934732800,115838297344,13727947002,95897486586,801758791680,12346219193,501091039768]⟩,⟨[fg73r121,fg73r180,fg73r170,fg73r41,fg73r123,fg73r124,fg73r101,fg73r126,fg73r179,fg73r52,fg73r139,fg73r140,fg73r191,fg73r189,fg73r144,fg73r192],[1,26725293056,642202576768,230652026880,507549475840,2285436538880,79346872462,93962508288,400879395840,966483752960,721467366400,115838297344,13727947002,95897486586,12346219193,501091039768]⟩,⟨[fg73r121,fg73r181,fg73r162,fg73r135,fg73r41,fg73r101,fg73r126,fg73r125,fg73r147,fg73r128,fg73r38,fg73r140,fg73r191,fg73r189,fg73r163,fg73r144,fg73r192],[15,382903420416,11983983616,26812973721600,33742268820480,1190203086930,1409437624320,13626433075200,1485343383040,1188971844480,5608845158400,1737574460160,205919205030,1438462298790,30452513879040,185193287895,7456445678440]⟩,⟨[fg73r121,fg73r182,fg73r124,fg73r41,fg73r148,fg73r101,fg73r126,fg73r123,fg73r147,fg73r170,fg73r139,fg73r140,fg73r191,fg73r189,fg73r163,fg73r144,fg73r192],[1,26725293056,414666024960,230652026880,2775057274880,79346872462,93962508288,908428871680,1469891118080,642202576768,721467366400,115838297344,13727947002,95897486586,1870770513920,12346219193,501091039768]⟩,⟨[fg73r121,fg73r182,fg73r124,fg73r135,fg73r41,fg73r101,fg73r126,fg73r183,fg73r184,fg73r170,fg73r139,fg73r140,fg73r191,fg73r189,fg73r185,fg73r144,fg73r192],[1,26725293056,414666024960,2378319989760,4479742530560,79346872462,93962508288,4649969899520,396737285120,47096649088,126361438720,115838297344,13727947002,95897486586,2267507799040,12346219193,501091039768]⟩,⟨[fg73r121,fg73r135,fg73r41,fg73r154,fg73r193,fg73r101,fg73r13,fg73r179,fg73r194,fg73r49,fg73r139,fg73r147,fg73r140,fg73r141,fg73r149,fg73r150,fg73r159],[3,2526631196672,2538364252160,2071634194432,11999117993984,238040617386,1789746669568,6079734876160,160351758336,3853215460608,237794368896,6092854484992,347514892032,41183841006,287692459758,37038657579,2602134768640]⟩,⟨[fg73r121,fg73r173,fg73r135,fg73r154,fg73r193,fg73r101,fg73r13,fg73r179,fg73r49,fg73r139,fg73r41,fg73r140,fg73r141,fg73r149,fg73r147,fg73r150,fg73r159],[3,80175879168,3809445263360,1750930677760,14564746127360,238040617386,1469043152896,6079734876160,3853215460608,237794368896,6386806452224,347514892032,41183841006,287692459758,4569512780800,37038657579,2602134768640]⟩,⟨[fg73r121,fg73r41,fg73r148,fg73r154,fg73r193,fg73r101,fg73r13,fg73r181,fg73r179,fg73r49,fg73r139,fg73r140,fg73r141,fg73r149,fg73r147,fg73r150,fg73r159],[1,591867465728,913477847040,672727869440,5300336926720,79346872462,578765361152,26725293056,1581156741120,1284405153536,79264789632,115838297344,13727947002,95897486586,2792986014720,12346219193,1023275799040]⟩,⟨[fg73r121,fg73r147,fg73r135,fg73r154,fg73r193,fg73r101,fg73r13,fg73r182,fg73r179,fg73r49,fg73r139,fg73r140,fg73r141,fg73r149,fg73r41,fg73r150,fg73r159],[3,6707536225280,1671421818880,2285436538880,15633757849600,238040617386,2003549014016,80175879168,5010723153920,3853215460608,237794368896,347514892032,41183841006,287692459758,2645265424384,37038657579,3136640629760]⟩,⟨[fg73r121,fg73r147,fg73r187,fg73r153,fg73r41,fg73r101,fg73r126,fg73r195,fg73r127,fg73r184,fg73r148,fg73r102,fg73r140,fg73r141,fg73r149,fg73r150,fg73r159],[1,1780920708320,19816197408,1046610784640,1917078758016,79346872462,93962508288,2672649591680,33634388704,99080987040,3505308337760,947529797600,115838297344,13727947002,95897486586,12346219193,99080987040]⟩,⟨[fg73r196,fg73r41,fg73r197,fg73r198,fg73r147,fg73r101,fg73r126,fg73r137,fg73r127,fg73r139,fg73r199,fg73r200,fg73r201,fg73r146,fg73r202,fg73r203],[1,4316327718912,1442934732800,3604389324800,2926612480000,79346872462,93962508288,1284405153536,53450586112,79264789632,115838297344,13727947002,95897486586,199272593664,12346219193,1698887395304]⟩,⟨[fg73r196,fg73r154,fg73r204,fg73r198,fg73r41,fg73r101,fg73r13,fg73r197,fg73r127,fg73r138,fg73r139,fg73r199,fg73r200,fg73r205,fg73r71,fg73r202,fg73r203],[3,1483677747200,83226977042,1025241524992,1959266484992,238040617386,1201790222336,5812481945600,160351758336,3853215460608,237794368896,347514892032,41183841006,287692459758,1008089009408,37038657579,8064017680312]⟩,⟨[fg73r196,fg73r154,fg73r167,fg73r41,fg73r101,fg73r13,fg73r198,fg73r197,fg73r127,fg73r138,fg73r139,fg73r199,fg73r206,fg73r205,fg73r71,fg73r202,fg73r203],[3,1483677747200,40324545976,1959266484992,238040617386,1201790222336,1025241524992,5812481945600,160351758336,3853215460608,237794368896,347514892032,41183841006,287692459758,1008089009408,37038657579,8064017680312]⟩,⟨[fg73r196,fg73r127,fg73r154,fg73r197,fg73r198,fg73r41,fg73r101,fg73r13,fg73r203,fg73r138,fg73r139,fg73r130,fg73r207,fg73r205,fg73r71,fg73r202,fg73r208],[3,160351758336,1483677747200,5812481945600,1025241524992,1959266484992,238040617386,1201790222336,8064017680312,3853215460608,237794368896,347514892032,41183841006,287692459758,1008089009408,37038657579,83226977042]⟩,⟨[fg73r196,fg73r127,fg73r154,fg73r197,fg73r198,fg73r41,fg73r101,fg73r13,fg73r203,fg73r138,fg73r139,fg73r199,fg73r207,fg73r205,fg73r71,fg73r202,fg73r192],[3,160351758336,1483677747200,5812481945600,1025241524992,1959266484992,238040617386,1201790222336,8064017680312,3853215460608,237794368896,347514892032,41183841006,287692459758,1008089009408,37038657579,83226977042]⟩,⟨[fg73r196,fg73r154,fg73r209,fg73r41,fg73r210,fg73r13,fg73r71,fg73r211,fg73r127,fg73r186,fg73r139,fg73r212,fg73r213,fg73r214,fg73r215,fg73r216,fg73r217],[15,4525097291008,806490919520,24099495876480,16614527967510,3115659666688,10166652672000,1446645722496,801758791680,9633038651520,1188971844480,185193287895,1438462298790,1737574460160,17982725353984,1190203086930,205919205030]⟩,⟨[fg73r196,fg73r49,fg73r152,fg73r218,fg73r219,fg73r210,fg73r216,fg73r154,fg73r52,fg73r127,fg73r13,fg73r199,fg73r189,fg73r220,fg73r198,fg73r221,fg73r222],[1,1284405153536,79264789632,7296159692800,4369547212800,1107635197834,79346872462,2926612480000,13149384652800,53450586112,2832649971712,115838297344,13727947002,95897486586,5047324057600,-594571792408,12346219193]⟩,⟨[fg73r196,fg73r223,fg73r219,fg73r154,fg73r13,fg73r41,fg73r49,fg73r210,fg73r152,fg73r127,fg73r216,fg73r199,fg73r189,fg73r220,fg73r198,fg73r221,fg73r222],[1,593471098880,1739670282240,296735549440,202773041152,5259753861120,1284405153536,1107635197834,79264789632,53450586112,79346872462,115838297344,13727947002,95897486586,2417447127040,62897440232,12346219193]⟩,⟨[fg73r196,fg73r224,fg73r127,fg73r52,fg73r225,fg73r210,fg73r13,fg73r216,fg73r63,fg73r154,fg73r49,fg73r139,fg73r199,fg73r134,fg73r133,fg73r226,fg73r227],[3,2033330534400,160351758336,4116885555200,6746506905600,3322905593502,3450625857536,238040617386,8061317580800,3732513382400,3853215460608,237794368896,347514892032,41183841006,287692459758,37038657579,-521884362824]⟩,⟨[fg73r196,fg73r71,fg73r41,fg73r63,fg73r49,fg73r210,fg73r126,fg73r148,fg73r216,fg73r127,fg73r228,fg73r139,fg73r199,fg73r134,fg73r133,fg73r226,fg73r227],[1,677776844800,3638550874112,1442934732800,1284405153536,1107635197834,93962508288,3604389324800,79346872462,53450586112,1483677747200,79264789632,115838297344,13727947002,95897486586,12346219193,137081327592]⟩]
private theorem fg73k10:WidePrice73.allOkay73 16 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r121,fg73r194,fg73r169,fg73r85,fg73r186,fg73r229,fg73r101,fg73r126,fg73r124,fg73r187,fg73r52,fg73r184,fg73r140,fg73r165,fg73r166,fg73r230,fg73r144,fg73r167],[1,33634388704,282365151872,441273186080,423313315744,23743364000,79346872462,93962508288,2793897104256,19816197408,2116120259456,132715375744,115838297344,13727947002,95897486586,23743364000,12346219193,-499268860696]⟩,⟨[fg73r121,fg73r169,fg73r85,fg73r186,fg73r229,fg73r101,fg73r126,fg73r124,fg73r187,fg73r52,fg73r184,fg73r194,fg73r140,fg73r165,fg73r166,fg73r230,fg73r133,fg73r167],[1,282365151872,441273186080,423313315744,23743364000,79346872462,93962508288,2793897104256,19816197408,2116120259456,132715375744,33634388704,115838297344,13727947002,95897486586,23743364000,12346219193,-499268860696]⟩,⟨[fg73r121,fg73r169,fg73r85,fg73r186,fg73r229,fg73r101,fg73r126,fg73r124,fg73r187,fg73r52,fg73r184,fg73r194,fg73r140,fg73r165,fg73r134,fg73r230,fg73r144,fg73r167],[1,282365151872,441273186080,423313315744,23743364000,79346872462,93962508288,2793897104256,19816197408,2116120259456,132715375744,33634388704,115838297344,13727947002,95897486586,23743364000,12346219193,-499268860696]⟩,⟨[fg73r121,fg73r169,fg73r85,fg73r186,fg73r229,fg73r101,fg73r126,fg73r124,fg73r187,fg73r52,fg73r184,fg73r194,fg73r140,fg73r165,fg73r134,fg73r230,fg73r133,fg73r167],[1,282365151872,441273186080,423313315744,23743364000,79346872462,93962508288,2793897104256,19816197408,2116120259456,132715375744,33634388704,115838297344,13727947002,95897486586,23743364000,12346219193,-499268860696]⟩,⟨[fg73r121,fg73r194,fg73r169,fg73r85,fg73r186,fg73r229,fg73r101,fg73r126,fg73r124,fg73r187,fg73r52,fg73r184,fg73r140,fg73r188,fg73r189,fg73r230,fg73r144,fg73r190],[1,33634388704,282365151872,441273186080,423313315744,23743364000,79346872462,93962508288,2793897104256,19816197408,2116120259456,132715375744,115838297344,13727947002,95897486586,23743364000,12346219193,-499268860696]⟩,⟨[fg73r121,fg73r194,fg73r169,fg73r85,fg73r186,fg73r229,fg73r101,fg73r126,fg73r124,fg73r187,fg73r52,fg73r184,fg73r140,fg73r191,fg73r189,fg73r230,fg73r144,fg73r192],[1,33634388704,282365151872,441273186080,423313315744,23743364000,79346872462,93962508288,2793897104256,19816197408,2116120259456,132715375744,115838297344,13727947002,95897486586,23743364000,12346219193,499268860696]⟩,⟨[fg73r121,fg73r49,fg73r231,fg73r153,fg73r148,fg73r101,fg73r13,fg73r154,fg73r41,fg73r127,fg73r164,fg73r139,fg73r140,fg73r141,fg73r149,fg73r232,fg73r150,fg73r155],[1,1284405153536,593471098880,2926612480000,2417447127040,79346872462,202773041152,296735549440,2842306734080,53450586112,593471098880,79264789632,115838297344,13727947002,95897486586,593471098880,12346219193,370919436800]⟩,⟨[fg73r196,fg73r233,fg73r234,fg73r71,fg73r154,fg73r235,fg73r101,fg73r13,fg73r41,fg73r236,fg73r127,fg73r52,fg73r139,fg73r199,fg73r200,fg73r201,fg73r202,fg73r203],[3,210328757760,3487489167360,2033330534400,2646174136320,2203084013824,238040617386,2364286611456,3259017738240,1284405153536,160351758336,1055933724416,237794368896,347514892032,41183841006,287692459758,37038657579,3414032123832]⟩,⟨[fg73r196,fg73r154,fg73r233,fg73r52,fg73r71,fg73r41,fg73r101,fg73r13,fg73r236,fg73r234,fg73r127,fg73r128,fg73r38,fg73r199,fg73r200,fg73r205,fg73r202,fg73r203],[1,882058045440,166007072506,1086339246080,677776844800,1086339246080,79346872462,788095537152,1162496389120,1162496389120,53450586112,79264789632,2044554434560,115838297344,13727947002,95897486586,12346219193,1138010707944]⟩,⟨[fg73r196,fg73r154,fg73r167,fg73r52,fg73r71,fg73r41,fg73r101,fg73r13,fg73r236,fg73r234,fg73r127,fg73r128,fg73r38,fg73r199,fg73r206,fg73r205,fg73r202,fg73r203],[1,882058045440,207190913512,1086339246080,677776844800,1086339246080,79346872462,788095537152,1162496389120,1162496389120,53450586112,79264789632,2044554434560,115838297344,13727947002,95897486586,12346219193,1138010707944]⟩,⟨[fg73r196,fg73r127,fg73r154,fg73r234,fg73r236,fg73r52,fg73r41,fg73r101,fg73r13,fg73r71,fg73r203,fg73r128,fg73r38,fg73r130,fg73r207,fg73r205,fg73r202,fg73r190],[1,53450586112,882058045440,1162496389120,1162496389120,1086339246080,1086339246080,79346872462,788095537152,677776844800,1138010707944,79264789632,2044554434560,115838297344,13727947002,95897486586,12346219193,166007072506]⟩,⟨[fg73r196,fg73r237,fg73r234,fg73r236,fg73r198,fg73r41,fg73r238,fg73r126,fg73r239,fg73r216,fg73r147,fg73r128,fg73r38,fg73r199,fg73r207,fg73r205,fg73r202,fg73r192],[1,53450586112,553817598917,607268185029,2997121139771,4978703844411,2678902379461,93962508288,121497190518,79346872462,2144396518341,79264789632,378869822287,115838297344,13727947002,95897486586,12346219193,381923122438]⟩,⟨[fg73r196,fg73r238,fg73r237,fg73r198,fg73r236,fg73r41,fg73r101,fg73r126,fg73r197,fg73r203,fg73r240,fg73r138,fg73r139,fg73r199,fg73r241,fg73r205,fg73r202,fg73r242],[1,2125084780544,53450586112,731227430912,53450586112,3179335659776,79346872462,93962508288,1229132388352,1271282706408,1695657912576,1124053395200,79264789632,115838297344,13727947002,95897486586,12346219193,340739281432]⟩,⟨[fg73r196,fg73r237,fg73r234,fg73r236,fg73r198,fg73r239,fg73r147,fg73r126,fg73r238,fg73r216,fg73r41,fg73r128,fg73r38,fg73r199,fg73r241,fg73r205,fg73r202,fg73r242],[1,53450586112,553817598917,607268185029,2997121139771,121497190518,2144396518341,93962508288,2678902379461,79346872462,4978703844411,79264789632,378869822287,115838297344,13727947002,95897486586,12346219193,340739281432]⟩,⟨[fg73r196,fg73r238,fg73r237,fg73r198,fg73r236,fg73r41,fg73r101,fg73r126,fg73r197,fg73r203,fg73r240,fg73r138,fg73r139,fg73r199,fg73r206,fg73r205,fg73r202,fg73r243],[1,2125084780544,53450586112,731227430912,53450586112,3179335659776,79346872462,93962508288,1229132388352,1271282706408,1695657912576,1124053395200,79264789632,115838297344,13727947002,95897486586,12346219193,340739281432]⟩,⟨[fg73r196,fg73r243,fg73r237,fg73r198,fg73r128,fg73r238,fg73r239,fg73r147,fg73r126,fg73r236,fg73r216,fg73r234,fg73r41,fg73r38,fg73r199,fg73r206,fg73r205,fg73r202],[1,340739281432,53450586112,2997121139771,79264789632,2678902379461,121497190518,2144396518341,93962508288,607268185029,79346872462,553817598917,4978703844411,378869822287,115838297344,13727947002,95897486586,12346219193]⟩,⟨[fg73r196,fg73r154,fg73r209,fg73r41,fg73r244,fg73r101,fg73r13,fg73r198,fg73r127,fg73r138,fg73r139,fg73r245,fg73r246,fg73r220,fg73r247,fg73r71,fg73r203,fg73r212],[3,1483677747200,161298183904,1959266484992,2906240972800,238040617386,1201790222336,1025241524992,160351758336,3853215460608,237794368896,2558726080768,41183841006,287692459758,347514892032,1008089009408,8064017680312,37038657579]⟩,⟨[fg73r196,fg73r154,fg73r209,fg73r41,fg73r101,fg73r13,fg73r198,fg73r127,fg73r138,fg73r139,fg73r248,fg73r249,fg73r212,fg73r133,fg73r244,fg73r71,fg73r203,fg73r250],[3,1483677747200,161298183904,1959266484992,238040617386,1201790222336,1025241524992,160351758336,3853215460608,237794368896,41183841006,2906240972800,37038657579,287692459758,2906240972800,1008089009408,8064017680312,347514892032]⟩,⟨[fg73r196,fg73r154,fg73r209,fg73r41,fg73r251,fg73r101,fg73r13,fg73r198,fg73r127,fg73r138,fg73r139,fg73r212,fg73r244,fg73r133,fg73r247,fg73r71,fg73r203,fg73r217],[3,1483677747200,161298183904,1959266484992,2558726080768,238040617386,1201790222336,1025241524992,160351758336,3853215460608,237794368896,37038657579,2906240972800,287692459758,347514892032,1008089009408,8064017680312,41183841006]⟩,⟨[fg73r196,fg73r252,fg73r52,fg73r139,fg73r236,fg73r198,fg73r154,fg73r101,fg73r13,fg73r235,fg73r203,fg73r253,fg73r127,fg73r130,fg73r254,fg73r205,fg73r202,fg73r190],[3,4410290227200,10145728622336,237794368896,1284405153536,2033330534400,4410290227200,238040617386,4128402702336,3085142059264,5178148214712,-4369547212800,160351758336,347514892032,41183841006,287692459758,37038657579,1503630785976]⟩,⟨[fg73r196,fg73r198,fg73r253,fg73r255,fg73r235,fg73r256,fg73r101,fg73r257,fg73r240,fg73r203,fg73r127,fg73r236,fg73r139,fg73r199,fg73r189,fg73r220,fg73r221,fg73r222],[3,2174274296832,-2234873980416,140943762432,809525064448,19598752868608,238040617386,6263075934720,6790713474304,908801749944,160351758336,1284405153536,237794368896,347514892032,41183841006,287692459758,934726537272,37038657579]⟩,⟨[fg73r196,fg73r219,fg73r253,fg73r41,fg73r258,fg73r210,fg73r126,fg73r221,fg73r127,fg73r198,fg73r71,fg73r139,fg73r199,fg73r189,fg73r220,fg73r49,fg73r216,fg73r222],[1,4410290227200,1483677747200,7242940198912,1483677747200,4074990692234,93962508288,-233838109208,53450586112,3604389324800,1483677747200,79264789632,115838297344,13727947002,95897486586,1284405153536,79346872462,12346219193]⟩,⟨[fg73r196,fg73r221,fg73r259,fg73r154,fg73r198,fg73r101,fg73r13,fg73r253,fg73r203,fg73r127,fg73r41,fg73r139,fg73r199,fg73r189,fg73r220,fg73r71,fg73r49,fg73r222],[1,207190913512,1162496389120,882058045440,76157143040,79346872462,788095537152,-1162496389120,1138010707944,53450586112,1162496389120,79264789632,115838297344,13727947002,95897486586,601619701760,1284405153536,12346219193]⟩,⟨[fg73r196,fg73r203,fg73r154,fg73r253,fg73r260,fg73r138,fg73r101,fg73r13,fg73r221,fg73r71,fg73r41,fg73r261,fg73r52,fg73r199,fg73r189,fg73r220,fg73r127,fg73r222],[1,1138010707944,882058045440,-1162496389120,1162496389120,1442934732800,79346872462,788095537152,207190913512,677776844800,1086339246080,79264789632,1366777589760,115838297344,13727947002,95897486586,53450586112,12346219193]⟩,⟨[fg73r196,fg73r13,fg73r253,fg73r154,fg73r71,fg73r41,fg73r101,fg73r52,fg73r127,fg73r212,fg73r236,fg73r128,fg73r38,fg73r130,fg73r166,fg73r144,fg73r203,fg73r262],[1,788095537152,-1162496389120,882058045440,677776844800,1086339246080,79346872462,1086339246080,53450586112,12346219193,1162496389120,79264789632,2044554434560,115838297344,13727947002,95897486586,1138010707944,207190913512]⟩,⟨[fg73r196,fg73r52,fg73r154,fg73r263,fg73r235,fg73r253,fg73r101,fg73r13,fg73r127,fg73r203,fg73r198,fg73r236,fg73r139,fg73r199,fg73r134,fg73r133,fg73r226,fg73r227],[3,10145728622336,4410290227200,8820580454400,7495432286464,-8779837440000,238040617386,4128402702336,160351758336,13998728669112,2033330534400,1284405153536,237794368896,347514892032,41183841006,287692459758,37038657579,1503630785976]⟩,⟨[fg73r196,fg73r198,fg73r253,fg73r41,fg73r154,fg73r264,fg73r127,fg73r101,fg73r161,fg73r13,fg73r203,fg73r49,fg73r139,fg73r199,fg73r134,fg73r133,fg73r226,fg73r227],[1,677776844800,-1162496389120,1764116090880,882058045440,-1162496389120,53450586112,79346872462,-601619701760,788095537152,1138010707944,1284405153536,79264789632,115838297344,13727947002,95897486586,12346219193,207190913512]⟩,⟨[fg73r196,fg73r41,fg73r253,fg73r154,fg73r260,fg73r138,fg73r101,fg73r71,fg73r203,fg73r13,fg73r261,fg73r52,fg73r199,fg73r134,fg73r133,fg73r127,fg73r226,fg73r227],[1,1086339246080,-1162496389120,882058045440,1162496389120,1442934732800,79346872462,677776844800,1138010707944,788095537152,79264789632,1366777589760,115838297344,13727947002,95897486586,53450586112,12346219193,207190913512]⟩,⟨[fg73r196,fg73r52,fg73r235,fg73r147,fg73r265,fg73r266,fg73r101,fg73r126,fg73r237,fg73r267,fg73r240,fg73r268,fg73r236,fg73r130,fg73r241,fg73r269,fg73r202,fg73r270],[3,28605061384790,1824083026678,8512273180890,9228786768384,890236552722,238040617386,281887524864,100903166112,59448592224,1258309526934,11833986395244,1244772758720,347514892032,41183841006,287692459758,37038657579,-1497806582088]⟩,⟨[fg73r196,fg73r52,fg73r216,fg73r253,fg73r271,fg73r198,fg73r272,fg73r210,fg73r126,fg73r266,fg73r267,fg73r273,fg73r49,fg73r130,fg73r241,fg73r269,fg73r202,fg73r270],[1,2277888149504,79346872462,12353709412352,7662996498432,5882277474304,908428871680,9699778713482,93962508288,4028818827264,53450586112,134537554816,1177503981312,115838297344,13727947002,95897486586,12346219193,-2684093094936]⟩,⟨[fg73r196,fg73r273,fg73r41,fg73r71,fg73r270,fg73r216,fg73r253,fg73r210,fg73r126,fg73r148,fg73r267,fg73r274,fg73r49,fg73r130,fg73r241,fg73r269,fg73r272,fg73r202],[1,134537554816,6204179007488,1853458647040,337521025512,79346872462,267252930560,1642141058954,93962508288,3604389324800,53450586112,4423459983360,1177503981312,115838297344,13727947002,95897486586,908428871680,12346219193]⟩,⟨[fg73r196,fg73r52,fg73r272,fg73r271,fg73r216,fg73r266,fg73r210,fg73r126,fg73r198,fg73r267,fg73r49,fg73r237,fg73r130,fg73r241,fg73r269,fg73r253,fg73r202,fg73r270],[1,1151136127920,1177503981312,5359040872208,79346872462,2767529250864,6908124451050,93962508288,4755525452720,19816197408,1244772758720,33634388704,115838297344,13727947002,95897486586,8435303128336,12346219193,-1839029078748]⟩]
private theorem fg73k11:WidePrice73.allOkay73 17 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r196,fg73r274,fg73r275,fg73r216,fg73r71,fg73r272,fg73r148,fg73r210,fg73r126,fg73r253,fg73r267,fg73r49,fg73r130,fg73r241,fg73r269,fg73r41,fg73r202,fg73r270],[1,4423459983360,134537554816,79346872462,1853458647040,908428871680,3604389324800,1642141058954,93962508288,267252930560,53450586112,1177503981312,115838297344,13727947002,95897486586,6204179007488,12346219193,337521025512]⟩,⟨[fg73r196,fg73r274,fg73r49,fg73r216,fg73r272,fg73r71,fg73r41,fg73r210,fg73r126,fg73r148,fg73r237,fg73r276,fg73r130,fg73r241,fg73r269,fg73r253,fg73r202,fg73r270],[1,2071634194432,1284405153536,79346872462,1336033560576,2067260991488,1981582704640,1214536370058,93962508288,3604389324800,53450586112,79264789632,115838297344,13727947002,95897486586,53450586112,12346219193,177169267176]⟩,⟨[fg73r196,fg73r253,fg73r216,fg73r260,fg73r198,fg73r277,fg73r210,fg73r126,fg73r278,fg73r267,fg73r266,fg73r102,fg73r130,fg73r241,fg73r269,fg73r148,fg73r202,fg73r270],[1,4690712913920,79346872462,1915749124608,135030100480,2923069377536,2036782215050,93962508288,134537554816,53450586112,2113069702656,1177503981312,115838297344,13727947002,95897486586,3469359224320,12346219193,-768343970328]⟩,⟨[fg73r196,fg73r279,fg73r253,fg73r216,fg73r277,fg73r280,fg73r266,fg73r210,fg73r126,fg73r267,fg73r148,fg73r237,fg73r130,fg73r241,fg73r269,fg73r138,fg73r202,fg73r270],[105,292451248584704,236101316487168,8331421608510,154328960479232,7242185033856,76469462355968,282626479323034,9866063370240,270154469376,229654276853760,5342157072384,12163021221120,1441434435210,10069236091530,148806602250240,1296353015265,-37938860305368]⟩,⟨[fg73r196,fg73r237,fg73r216,fg73r253,fg73r281,fg73r41,fg73r210,fg73r126,fg73r198,fg73r267,fg73r71,fg73r102,fg73r130,fg73r241,fg73r269,fg73r282,fg73r202,fg73r270],[5,168171943520,396734362310,663576878720,2943546880384,21039523721440,18639517268146,469812541440,18021946624000,99080987040,748675026432,6223863793600,579191486720,68639735010,479487432930,8831066786944,61731095965,-2496344303480]⟩,⟨[fg73r196,fg73r236,fg73r283,fg73r268,fg73r235,fg73r253,fg73r101,fg73r126,fg73r203,fg73r284,fg73r240,fg73r128,fg73r52,fg73r130,fg73r241,fg73r269,fg73r202,fg73r270],[3,1442934732800,15264201216000,32561732966400,24634434457600,-10813167974400,238040617386,281887524864,18065389737912,160351758336,19612749809664,237794368896,25506717784064,347514892032,41183841006,287692459758,37038657579,-701514327624]⟩,⟨[fg73r196,fg73r285,fg73r253,fg73r148,fg73r286,fg73r198,fg73r210,fg73r126,fg73r287,fg73r216,fg73r170,fg73r139,fg73r130,fg73r241,fg73r269,fg73r272,fg73r202,fg73r270],[31,2879631225856,94987785728000,103586634680320,4102294282240,8149434388480,224312262588854,2912837756928,66191473469440,2459753046322,19908279879808,22365488358400,3590987217664,425566357062,2972822084166,53329825669120,382732794983,-36045293644008]⟩,⟨[fg73r196,fg73r253,fg73r71,fg73r148,fg73r272,fg73r210,fg73r126,fg73r216,fg73r288,fg73r41,fg73r170,fg73r139,fg73r130,fg73r241,fg73r269,fg73r287,fg73r202,fg73r270],[1,741838873600,2120711577600,3604389324800,2184773606400,2591312945034,93962508288,79346872462,53450586112,3638550874112,642202576768,721467366400,115838297344,13727947002,95897486586,741838873600,12346219193,-233838109208]⟩,⟨[fg73r196,fg73r285,fg73r253,fg73r265,fg73r161,fg73r41,fg73r210,fg73r126,fg73r198,fg73r216,fg73r138,fg73r139,fg73r130,fg73r241,fg73r269,fg73r264,fg73r202,fg73r270],[3,80175879168,2178766458880,5479301949440,-16990585818368,4102294282240,7680438511262,281887524864,2033330534400,238040617386,3853215460608,237794368896,347514892032,41183841006,287692459758,1377007667200,37038657579,-1503273119304]⟩,⟨[fg73r196,fg73r289,fg73r253,fg73r272,fg73r41,fg73r210,fg73r126,fg73r216,fg73r290,fg73r148,fg73r170,fg73r139,fg73r130,fg73r241,fg73r269,fg73r266,fg73r202,fg73r270],[9,240527637504,27784757975040,3365307095040,8680893562880,25284853597146,845662574592,714121852158,3302512660480,40552569333760,5779823190912,6493206297600,1042544676096,123551523018,863077379274,10063344783360,111115972737,-4509819357912]⟩,⟨[fg73r196,fg73r291,fg73r52,fg73r216,fg73r253,fg73r266,fg73r292,fg73r210,fg73r126,fg73r71,fg73r170,fg73r139,fg73r130,fg73r241,fg73r269,fg73r198,fg73r202,fg73r270],[3,160351758336,359519508480,238040617386,16797425356800,6240317726720,2725286615040,11956485400222,281887524864,6240317726720,1926607730304,2164402099200,347514892032,41183841006,287692459758,11172687482880,37038657579,-2305031910984]⟩,⟨[fg73r196,fg73r291,fg73r71,fg73r52,fg73r292,fg73r253,fg73r210,fg73r126,fg73r216,fg73r266,fg73r170,fg73r139,fg73r130,fg73r241,fg73r269,fg73r198,fg73r202,fg73r270],[3,160351758336,6240317726720,359519508480,2725286615040,16797425356800,11956485400222,281887524864,238040617386,6240317726720,1926607730304,2164402099200,347514892032,41183841006,287692459758,11172687482880,37038657579,-2305031910984]⟩,⟨[fg73r196,fg73r237,fg73r216,fg73r253,fg73r198,fg73r41,fg73r210,fg73r126,fg73r266,fg73r267,fg73r265,fg73r71,fg73r236,fg73r199,fg73r293,fg73r205,fg73r202,fg73r243],[3,100903166112,238040617386,8185820341888,5396529509696,5962303009440,7651283646110,281887524864,3010815657792,59448592224,1042966426496,45762809728,1244772758720,347514892032,41183841006,287692459758,37038657579,1497806582088]⟩,⟨[fg73r196,fg73r285,fg73r253,fg73r41,fg73r52,fg73r266,fg73r71,fg73r210,fg73r126,fg73r216,fg73r170,fg73r139,fg73r199,fg73r293,fg73r205,fg73r265,fg73r202,fg73r243],[3,80175879168,4932781793280,691956080640,87978485760,1377007667200,3410338201600,7680438511262,281887524864,238040617386,1926607730304,2164402099200,347514892032,41183841006,287692459758,2725286615040,37038657579,1503273119304]⟩,⟨[fg73r196,fg73r289,fg73r216,fg73r235,fg73r266,fg73r210,fg73r126,fg73r41,fg73r290,fg73r148,fg73r170,fg73r139,fg73r199,fg73r293,fg73r205,fg73r253,fg73r202,fg73r243],[9,240527637504,714121852158,1682653547520,10624229299200,23041315533786,845662574592,5128624962560,2367705134080,39617761807360,5779823190912,6493206297600,1042544676096,123551523018,863077379274,27784757975040,111115972737,4509819357912]⟩,⟨[fg73r196,fg73r291,fg73r52,fg73r71,fg73r253,fg73r266,fg73r210,fg73r126,fg73r292,fg73r216,fg73r170,fg73r139,fg73r199,fg73r293,fg73r205,fg73r198,fg73r202,fg73r243],[3,160351758336,359519508480,6240317726720,16797425356800,6240317726720,11956485400222,281887524864,2725286615040,238040617386,1926607730304,2164402099200,347514892032,41183841006,287692459758,11172687482880,37038657579,2305031910984]⟩,⟨[fg73r196,fg73r291,fg73r52,fg73r216,fg73r292,fg73r71,fg73r210,fg73r126,fg73r253,fg73r266,fg73r170,fg73r139,fg73r199,fg73r293,fg73r205,fg73r198,fg73r202,fg73r243],[3,160351758336,359519508480,238040617386,2725286615040,6240317726720,11956485400222,281887524864,16797425356800,6240317726720,1926607730304,2164402099200,347514892032,41183841006,287692459758,11172687482880,37038657579,2305031910984]⟩,⟨[fg73r196,fg73r237,fg73r216,fg73r71,fg73r198,fg73r253,fg73r210,fg73r126,fg73r41,fg73r267,fg73r265,fg73r266,fg73r236,fg73r199,fg73r206,fg73r205,fg73r202,fg73r294],[3,100903166112,238040617386,45762809728,5396529509696,8185820341888,7651283646110,281887524864,5962303009440,59448592224,1042966426496,3010815657792,1244772758720,347514892032,41183841006,287692459758,37038657579,1497806582088]⟩,⟨[fg73r196,fg73r285,fg73r253,fg73r52,fg73r266,fg73r71,fg73r210,fg73r126,fg73r216,fg73r41,fg73r265,fg73r170,fg73r139,fg73r199,fg73r206,fg73r205,fg73r202,fg73r294],[3,80175879168,4932781793280,87978485760,1377007667200,3410338201600,7680438511262,281887524864,238040617386,691956080640,2725286615040,1926607730304,2164402099200,347514892032,41183841006,287692459758,37038657579,1503273119304]⟩,⟨[fg73r196,fg73r289,fg73r41,fg73r216,fg73r235,fg73r210,fg73r126,fg73r266,fg73r290,fg73r148,fg73r170,fg73r139,fg73r199,fg73r206,fg73r205,fg73r253,fg73r202,fg73r294],[9,240527637504,5128624962560,714121852158,1682653547520,23041315533786,845662574592,10624229299200,2367705134080,39617761807360,5779823190912,6493206297600,1042544676096,123551523018,863077379274,27784757975040,111115972737,4509819357912]⟩,⟨[fg73r196,fg73r291,fg73r266,fg73r71,fg73r253,fg73r292,fg73r210,fg73r126,fg73r52,fg73r216,fg73r170,fg73r139,fg73r199,fg73r206,fg73r205,fg73r198,fg73r202,fg73r294],[3,160351758336,6240317726720,6240317726720,16797425356800,2725286615040,11956485400222,281887524864,359519508480,238040617386,1926607730304,2164402099200,347514892032,41183841006,287692459758,11172687482880,37038657579,2305031910984]⟩,⟨[fg73r196,fg73r291,fg73r52,fg73r216,fg73r292,fg73r71,fg73r210,fg73r126,fg73r253,fg73r266,fg73r170,fg73r139,fg73r199,fg73r206,fg73r205,fg73r198,fg73r202,fg73r294],[3,160351758336,359519508480,238040617386,2725286615040,6240317726720,11956485400222,281887524864,16797425356800,6240317726720,1926607730304,2164402099200,347514892032,41183841006,287692459758,11172687482880,37038657579,2305031910984]⟩,⟨[fg73r196,fg73r236,fg73r253,fg73r255,fg73r295,fg73r41,fg73r296,fg73r13,fg73r71,fg73r154,fg73r127,fg73r52,fg73r139,fg73r199,fg73r166,fg73r144,fg73r202,fg73r297],[3,1284405153536,-3487489167360,2203084013824,-238040617386,1055933724416,621572740536,4567370625280,4236414548224,443090122496,160351758336,1055933724416,237794368896,347514892032,41183841006,287692459758,37038657579,-3652072741218]⟩,⟨[fg73r196,fg73r154,fg73r41,fg73r236,fg73r295,fg73r253,fg73r71,fg73r13,fg73r127,fg73r297,fg73r52,fg73r128,fg73r38,fg73r130,fg73r166,fg73r144,fg73r202,fg73r298],[1,882058045440,1086339246080,1162496389120,-79346872462,-1162496389120,677776844800,788095537152,53450586112,-1217357580406,1086339246080,79264789632,2044554434560,115838297344,13727947002,95897486586,12346219193,207190913512]⟩,⟨[fg73r196,fg73r237,fg73r295,fg73r265,fg73r198,fg73r253,fg73r297,fg73r126,fg73r266,fg73r267,fg73r41,fg73r71,fg73r236,fg73r199,fg73r166,fg73r144,fg73r202,fg73r299],[3,100903166112,-238040617386,1042966426496,5396529509696,8185820341888,7651283646110,281887524864,3010815657792,59448592224,5962303009440,45762809728,1244772758720,347514892032,41183841006,287692459758,37038657579,1497806582088]⟩,⟨[fg73r196,fg73r285,fg73r71,fg73r41,fg73r295,fg73r266,fg73r253,fg73r52,fg73r126,fg73r297,fg73r170,fg73r139,fg73r199,fg73r166,fg73r144,fg73r265,fg73r202,fg73r299],[3,80175879168,3410338201600,691956080640,-238040617386,1377007667200,4932781793280,87978485760,281887524864,7680438511262,1926607730304,2164402099200,347514892032,41183841006,287692459758,2725286615040,37038657579,1503273119304]⟩,⟨[fg73r196,fg73r289,fg73r295,fg73r297,fg73r281,fg73r265,fg73r41,fg73r126,fg73r198,fg73r170,fg73r138,fg73r139,fg73r199,fg73r166,fg73r144,fg73r253,fg73r202,fg73r299],[3,80175879168,-238040617386,7680438511262,1490262625280,2612031656960,2498776698880,281887524864,1806820618240,1845738574464,161738311680,2083532943360,347514892032,41183841006,287692459758,-801758791680,37038657579,1503273119304]⟩,⟨[fg73r196,fg73r291,fg73r266,fg73r52,fg73r253,fg73r292,fg73r297,fg73r126,fg73r295,fg73r198,fg73r71,fg73r170,fg73r139,fg73r199,fg73r166,fg73r144,fg73r202,fg73r299],[3,160351758336,6240317726720,359519508480,16797425356800,2725286615040,11956485400222,281887524864,-238040617386,11172687482880,6240317726720,1926607730304,2164402099200,347514892032,41183841006,287692459758,37038657579,2305031910984]⟩,⟨[fg73r196,fg73r291,fg73r295,fg73r71,fg73r292,fg73r198,fg73r253,fg73r297,fg73r126,fg73r52,fg73r266,fg73r170,fg73r139,fg73r199,fg73r166,fg73r144,fg73r202,fg73r299],[3,160351758336,-238040617386,6240317726720,2725286615040,11172687482880,16797425356800,11956485400222,281887524864,359519508480,6240317726720,1926607730304,2164402099200,347514892032,41183841006,287692459758,37038657579,2305031910984]⟩,⟨[fg73r196,fg73r236,fg73r300,fg73r255,fg73r301,fg73r41,fg73r253,fg73r13,fg73r71,fg73r154,fg73r127,fg73r52,fg73r139,fg73r199,fg73r166,fg73r144,fg73r202,fg73r302],[3,1284405153536,79346872462,2203084013824,621572740536,1055933724416,-3487489167360,4567370625280,4236414548224,443090122496,160351758336,1055933724416,237794368896,347514892032,41183841006,287692459758,37038657579,-3572725868756]⟩,⟨[fg73r196,fg73r127,fg73r300,fg73r41,fg73r236,fg73r71,fg73r253,fg73r265,fg73r13,fg73r52,fg73r235,fg73r128,fg73r154,fg73r130,fg73r166,fg73r144,fg73r202,fg73r302],[3,160351758336,79346872462,4916545046336,1442934732800,2033330534400,-1829961859264,2071909135120,1121141130384,4529517919872,387027126464,237794368896,1403028655248,347514892032,41183841006,287692459758,37038657579,-257671252564]⟩,⟨[fg73r196,fg73r303,fg73r302,fg73r41,fg73r266,fg73r253,fg73r198,fg73r237,fg73r126,fg73r71,fg73r216,fg73r265,fg73r236,fg73r139,fg73r199,fg73r166,fg73r144,fg73r202],[3,1022217844296,5114810377886,2217041699328,2020005787392,4935963966976,3771601322240,160351758336,281887524864,442086757888,238040617386,1439290374656,1284405153536,237794368896,347514892032,41183841006,287692459758,37038657579]⟩]
private theorem fg73k12:WidePrice73.allOkay73 17 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r196,fg73r236,fg73r253,fg73r71,fg73r41,fg73r304,fg73r266,fg73r13,fg73r198,fg73r154,fg73r127,fg73r128,fg73r38,fg73r199,fg73r166,fg73r144,fg73r202,fg73r305],[3,2865916426824,241947275856,734148175376,6215727405360,238040617386,1035954567560,1121141130384,2335136926584,1403028655248,160351758336,237794368896,4268945082072,347514892032,41183841006,287692459758,37038657579,98977507640]⟩]
private theorem fg73k13:WidePrice73.allOkay73 17 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r196,fg73r209,fg73r71,fg73r154,fg73r235,fg73r306,fg73r101,fg73r13,fg73r52,fg73r41,fg73r127,fg73r236,fg73r139,fg73r307,fg73r246,fg73r220,fg73r308,fg73r203,fg73r212],[3,2486290962144,2033330534400,2646174136320,2203084013824,871872291840,238040617386,2364286611456,1055933724416,3259017738240,160351758336,1284405153536,237794368896,524357399808,41183841006,287692459758,347514892032,3414032123832,37038657579]⟩,⟨[fg73r196,fg73r209,fg73r71,fg73r154,fg73r235,fg73r101,fg73r13,fg73r52,fg73r41,fg73r127,fg73r236,fg73r139,fg73r248,fg73r309,fg73r212,fg73r133,fg73r306,fg73r203,fg73r250],[3,2486290962144,2033330534400,2646174136320,2203084013824,238040617386,2364286611456,1055933724416,3259017738240,160351758336,1284405153536,237794368896,41183841006,871872291840,37038657579,287692459758,871872291840,3414032123832,347514892032]⟩,⟨[fg73r196,fg73r209,fg73r71,fg73r154,fg73r235,fg73r310,fg73r101,fg73r13,fg73r52,fg73r41,fg73r127,fg73r236,fg73r139,fg73r212,fg73r306,fg73r133,fg73r308,fg73r203,fg73r217],[3,2486290962144,2033330534400,2646174136320,2203084013824,524357399808,238040617386,2364286611456,1055933724416,3259017738240,160351758336,1284405153536,237794368896,37038657579,871872291840,287692459758,347514892032,3414032123832,41183841006]⟩,⟨[fg73r196,fg73r209,fg73r71,fg73r154,fg73r198,fg73r306,fg73r210,fg73r13,fg73r128,fg73r41,fg73r127,fg73r236,fg73r139,fg73r85,fg73r212,fg73r213,fg73r308,fg73r216,fg73r217],[1,362668187552,132781958144,649010312192,544994886656,115838297344,180928819082,555047803904,52827207296,2330477332480,53450586112,463353189376,26437582336,1165238666240,12346219193,95897486586,115838297344,79346872462,13727947002]⟩]
private theorem fg73k14:WidePrice73.allOkay73 18 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r196,fg73r154,fg73r209,fg73r41,fg73r244,fg73r198,fg73r13,fg73r216,fg73r127,fg73r138,fg73r139,fg73r311,fg73r312,fg73r313,fg73r247,fg73r314,fg73r71,fg73r315,fg73r316,fg73r317],[3,1483677747200,161298183904,1959266484992,2207304530266,1025241524992,1201790222336,238040617386,160351758336,3853215460608,237794368896,287692459758,1859789638234,41183841006,347514892032,123551523018,1008089009408,37038657579,575384919516,862899744762]⟩,⟨[fg73r196,fg73r154,fg73r318,fg73r41,fg73r52,fg73r13,fg73r71,fg73r216,fg73r127,fg73r139,fg73r209,fg73r319,fg73r215,fg73r320,fg73r316,fg73r186,fg73r321,fg73r244,fg73r317],[3,1483677747200,347514892032,3422026290228,97545674856,1201790222336,2033330534400,238040617386,160351758336,237794368896,161298183904,287692459758,2488001330228,41183841006,123551523018,1926607730304,37038657579,575384919516,862899744762]⟩]
private theorem fg73k15:WidePrice73.allOkay73 19 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r196,fg73r209,fg73r71,fg73r154,fg73r235,fg73r306,fg73r41,fg73r13,fg73r52,fg73r216,fg73r127,fg73r236,fg73r139,fg73r322,fg73r323,fg73r130,fg73r308,fg73r324,fg73r325,fg73r326,fg73r317],[3,2486290962144,2033330534400,2646174136320,2203084013824,172935849306,3259017738240,2364286611456,1055933724416,238040617386,160351758336,1284405153536,237794368896,287692459758,41183841006,174579042726,172935849306,123551523018,37038657579,575384919516,3652072741218]⟩,⟨[fg73r196,fg73r216,fg73r209,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r128,fg73r52,fg73r41,fg73r328,fg73r329,fg73r127,fg73r330,fg73r247,fg73r331,fg73r332,fg73r321,fg73r333,fg73r317],[21,1666284321702,16007404393200,1745790427260,14233313740800,1551674478090,17824902783336,15851690109288,1664560582272,5707978442144,21416491825872,12216932529208,288286887042,1122462308352,1551674478090,880929766134,2013847218306,10100543129600,259270603053,4027694436612,28357773872142]⟩,⟨[fg73r196,fg73r216,fg73r209,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r128,fg73r38,fg73r41,fg73r198,fg73r319,fg73r127,fg73r330,fg73r85,fg73r323,fg73r332,fg73r321,fg73r333,fg73r317],[1,79346872462,472491763568,191794973172,517164474200,115838297344,703922100200,609959591912,79264789632,441330927400,1397769506056,160612370600,95897486586,53450586112,115838297344,507089779856,13727947002,628088553400,12346219193,41183841006,915721801654]⟩,⟨[fg73r196,fg73r216,fg73r209,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r128,fg73r139,fg73r41,fg73r198,fg73r319,fg73r127,fg73r85,fg73r323,fg73r334,fg73r332,fg73r321,fg73r330,fg73r317],[1,79346872462,362668187552,191794973172,132781958144,115838297344,649010312192,555047803904,52827207296,26437582336,1864519704124,544994886656,95897486586,53450586112,699281037884,13727947002,41183841006,463353189376,12346219193,115838297344,750986437630]⟩,⟨[fg73r196,fg73r216,fg73r209,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r41,fg73r52,fg73r128,fg73r328,fg73r127,fg73r330,fg73r323,fg73r322,fg73r333,fg73r332,fg73r315,fg73r247,fg73r317],[21,1666284321702,16007404393200,1745790427260,14233313740800,4714508253576,17824902783336,15851690109288,21416491825872,5707978442144,1664560582272,12216932529208,1122462308352,686813816964,288286887042,2013847218306,864860661126,10100543129600,259270603053,1745790427260,28357773872142]⟩,⟨[fg73r196,fg73r216,fg73r209,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r128,fg73r52,fg73r41,fg73r328,fg73r323,fg73r127,fg73r330,fg73r247,fg73r322,fg73r332,fg73r315,fg73r334,fg73r317],[21,1666284321702,16007404393200,880929766134,14233313740800,5579368914702,17824902783336,15851690109288,1664560582272,5707978442144,21416491825872,12216932529208,288286887042,1122462308352,1551674478090,880929766134,2013847218306,10100543129600,259270603053,864860661126,28357773872142]⟩,⟨[fg73r196,fg73r216,fg73r209,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r128,fg73r38,fg73r41,fg73r198,fg73r331,fg73r127,fg73r330,fg73r312,fg73r313,fg73r332,fg73r315,fg73r334,fg73r317],[1,79346872462,472491763568,253544889928,517164474200,157022138350,703922100200,609959591912,79264789632,441330927400,890679726200,160612370600,95897486586,53450586112,115838297344,253544889928,13727947002,628088553400,12346219193,191794973172,915721801654]⟩,⟨[fg73r196,fg73r318,fg73r71,fg73r247,fg73r328,fg73r335,fg73r41,fg73r13,fg73r52,fg73r216,fg73r127,fg73r332,fg73r139,fg73r154,fg73r313,fg73r319,fg73r327,fg73r336,fg73r209,fg73r317],[3,174579042726,2033330534400,172935849306,2203084013824,748320768822,3259017738240,2364286611456,1055933724416,238040617386,160351758336,1284405153536,237794368896,2646174136320,41183841006,287692459758,123551523018,37038657579,2486290962144,4350388912122]⟩,⟨[fg73r196,fg73r216,fg73r318,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r128,fg73r330,fg73r41,fg73r328,fg73r52,fg73r127,fg73r329,fg73r322,fg73r332,fg73r336,fg73r209,fg73r317],[15,1190203086930,440464883067,617757615090,10166652672000,4174034174673,12983767635564,11574330011244,1188971844480,1297109577093,15800882599128,9481463034692,5083904334256,801758791680,205919205030,1438462298790,7214673664000,185193287895,11937248718648,21010635422502]⟩,⟨[fg73r196,fg73r216,fg73r85,fg73r244,fg73r71,fg73r327,fg73r154,fg73r13,fg73r128,fg73r330,fg73r41,fg73r198,fg73r38,fg73r127,fg73r313,fg73r319,fg73r332,fg73r336,fg73r209,fg73r317],[1,79346872462,507089779856,191794973172,517164474200,157022138350,703922100200,609959591912,79264789632,115838297344,1397769506056,160612370600,441330927400,53450586112,13727947002,95897486586,628088553400,12346219193,472491763568,915721801654]⟩]
private theorem fg73k16:WidePrice73.allOkay73 20 fg73c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Jet73psidx165a0n0P1:JRules72 .d .psi 128 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 0 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3 d1x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 1 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3 d1x4
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 2 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 3 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f8 fg73k5 0 hz.hw h.q.he.1 az d1x0 h.b0 h.q.hv.1 h.q.hv.2 h.so z0x0)
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d0x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x0 d0x0)
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 0 ζ d1x0 h.limit ez ezr h.q.he.2 h.q.hc h.bi d2x1 h.pay.pole.1 un h.q.hL z0x1 d3x1 h.q.hi d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 1 ζ h.limit ez ezr h.q.he.2 h.q.hc h.bi d2x1 h.pay.pole.1 un d1x0 h.q.hL z0x1 d3x1 h.q.hi d4x2 z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 2 ζ h.limit ez ezr h.q.he.2 h.q.hc h.bi d2x1 h.pay.pole.1 un d1x0 h.q.hL z0x1 d3x2 h.q.hi d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 3 ζ h.limit ez ezr h.q.he.2 h.q.hc h.bi d2x1 h.pay.pole.1 un d1x0 h.q.hL z0x1 d3x2 h.q.hi d4x2 z0x0
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 4 ζ d2x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d0x0 ut h.q.hL z0x1 d3x1 h.limit d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 5 ζ erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d0x0 ut d2x3 h.q.hL z0x1 d3x1 h.limit d4x2 z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 6 ζ erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d0x0 ut d2x3 h.q.hL z0x1 d3x2 h.limit d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 7 ζ erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d0x0 ut d2x3 h.q.hL z0x1 d3x2 h.limit d4x2 z0x0
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x0 d0x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d5x0)
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d6x0 d0x0)
         ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 8 ζ h.q.hr h.limit d0x0 h.q.he.1 h.q.hc h.bi h.q.hi d6x0 erz h.q.hv.1 ut h.q.hL z0x1 d3x1 d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 9 ζ h.limit d6x1 h.q.hr erz h.q.hc h.bi d0x0 re h.q.hi h.q.hv.1 ut h.q.hL z0x1 d3x1 d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 10 ζ d2x3 d6x0 h.q.ha h.q.hi h.q.hc h.bi d0x0 erz h.q.hv.1 ut h.q.hL z0x1 d3x1 h.q.hr d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 11 ζ d6x0 erz d0x0 re h.q.hi h.q.hc h.bi h.limit h.q.hv.1 ut h.q.hL z0x1 d3x1 h.q.hr d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 12 ζ d6x0 erz h.q.hi h.limit h.q.he.1 h.q.hc h.bi d0x0 h.q.hv.1 ut h.q.hL z0x1 d3x1 h.q.hr d4x1 z0x0
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d6x0 d0x0)
         ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 13 ζ h.q.hr erz h.q.hv.1 h.q.hi h.q.hc h.bi d5x0 d6x0 d0x0 ut h.q.hL z0x1 d3x1 h.q.he.1 d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 14 ζ h.q.hi d6x1 d5x0 d0x0 h.q.hv.1 h.q.hc h.bi re h.q.hr ut h.q.hL z0x1 d3x1 erz d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 15 ζ d2x3 d6x0 h.q.hr h.q.hi h.q.hc h.bi h.q.he.1 h.q.hv.1 ezr ut h.q.hL z0x1 d3x1 erz d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 16 ζ d6x0 h.q.hi ezr h.q.hv.1 h.q.hc h.bi d5x0 h.q.he.1 h.q.hr ut h.q.hL z0x1 d3x1 erz d4x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 17 ζ d6x0 d5x0 h.q.hi h.q.hv.1 h.q.hr h.q.hc h.bi d0x0 d2x2 ut h.q.hL z0x1 d3x1 erz d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 18 ζ ezr h.q.hv.1 erz h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un d2x3 h.q.hL z0x1 d3x1 h.limit d4x2 z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 19 ζ ezr h.q.hv.1 erz h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un d2x3 h.q.hL z0x1 d3x2 h.limit d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 20 ζ ezr h.q.hv.1 erz h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un d2x3 h.q.hL z0x1 d3x2 h.limit d4x2 z0x0
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 21 ζ d2x3 d0x0 h.q.hi re erz h.q.hc h.bi d2x2 h.q.hv.1 ut h.q.hL z0x1 d3x1 d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 22 ζ d0x0 h.q.hi re erz h.q.hc h.bi d2x2 h.q.hv.1 ut d2x3 h.q.hL z0x1 d3x1 d4x2 z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 23 ζ d0x0 h.q.hi re erz h.q.hc h.bi d2x2 h.q.hv.1 ut d2x3 h.q.hL z0x1 d3x2 d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 24 ζ d0x0 h.q.hi re erz h.q.hc h.bi d2x2 h.q.hv.1 ut d2x3 h.q.hL z0x1 d3x2 d4x2 z0x0
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d0x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d4x0 d2x1)
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 25 ζ h.limit h.q.hi h.q.hr h.q.hv.1 h.q.hc h.bi d4x0 erz d0x0 ut h.q.hL z0x1 d3x1 h.q.he.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 26 ζ h.q.hi h.q.hr h.q.hv.1 h.q.hc h.bi d4x0 erz d0x0 ut h.limit h.q.hL z0x1 d3x1 h.q.he.1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 27 ζ h.limit d4x1 erz h.q.hi h.q.he.1 h.q.hc h.bi ut ezr h.q.hr h.q.hv.1 h.q.hL z0x1 d3x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 28 ζ d4x1 erz h.q.hi h.q.he.1 h.q.hc h.bi ut ezr h.q.hr h.q.hv.1 h.limit h.q.hL z0x1 d3x1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 29 ζ d2x3 d4x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut h.q.hL z0x1 d3x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 30 ζ d4x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut d2x3 h.q.hL z0x1 d3x1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 31 ζ d4x0 re h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.q.hL z0x1 d3x1 h.q.hv.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 0 ζ re h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d4x0 h.q.hL z0x1 d3x1 h.q.hv.1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 1 ζ d4x0 hz.hw h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.q.hL z0x1 d3x1 h.q.hv.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 2 ζ hz.hw h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d4x0 h.q.hL z0x1 d3x1 h.q.hv.1 d5x2 z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 3 ζ d1x0 ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un d2x3 h.q.hL z0x1 d3x2 h.limit d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 4 ζ d1x0 ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un d2x3 h.q.hL z0x1 d3x2 h.limit d4x2 z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x0 d0x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 1 d5x0 d2x1)
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 5 ζ h.limit h.q.hv.1 h.q.hr h.q.hi h.q.hc h.bi d5x0 h.q.he.1 d0x0 ut h.q.hL z0x1 d4x1 erz d6x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 6 ζ h.q.hv.1 h.q.hr h.q.hi h.q.hc h.bi d5x0 h.q.he.1 d0x0 ut h.limit h.q.hL z0x1 d4x1 erz d6x2 z0x0
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 7 ζ h.limit d5x1 ut h.q.he.1 h.q.hc h.bi ezr erz h.q.hi h.q.hr h.q.hv.1 h.q.hL z0x1 d4x1 d6x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 8 ζ d5x1 ut h.q.he.1 h.q.hc h.bi ezr erz h.q.hi h.q.hr h.q.hv.1 h.limit h.q.hL z0x1 d4x1 d6x2 z0x0
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 9 ζ d2x3 d5x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut h.q.hL z0x1 d4x1 d6x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 10 ζ d5x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut d2x3 h.q.hL z0x1 d4x1 d6x2 z0x0
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 11 ζ d5x0 h.q.hi h.q.hv.1 re h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.q.hL z0x1 d4x1 d6x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 12 ζ h.q.hi h.q.hv.1 re h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d5x0 h.q.hL z0x1 d4x1 d6x2 z0x0
        ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 13 ζ d5x0 h.q.hi hz.hw h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.q.hL z0x1 d4x1 h.q.hv.1 d6x1 z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 14 ζ h.q.hi hz.hw h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d5x0 h.q.hL z0x1 d4x1 h.q.hv.1 d6x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 15 ζ erz h.q.hi d3x0 h.q.hc h.bi re h.q.he.2 d0x0 ut d2x3 h.q.hL z0x1 d4x2 h.limit d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 16 ζ erz h.q.hi d3x0 h.q.hc h.bi re h.q.he.2 d0x0 ut d2x3 h.q.hL z0x1 d4x2 h.limit d5x2 z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have mixZ:=pickZero73_1 (by decide) z0x0 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 17 ζ d2x3 erz ez h.q.hi h.q.hc h.bi vr av d0x0 ut h.q.hL z0x1 d4x1 d3x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 18 ζ erz ez h.q.hi h.q.hc h.bi vr av d0x0 ut d2x3 h.q.hL z0x1 d4x1 d3x1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 19 ζ erz ez h.q.hi h.q.hc h.bi vr av d0x0 ut d2x3 h.q.hL z0x1 d4x2 d3x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 20 ζ erz ez h.q.hi h.q.hc h.bi vr av d0x0 ut d2x3 h.q.hL z0x1 d4x2 d3x1 d5x2 z0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 0 ζ h.pay.floor hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 yn d3x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 1 ζ hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.pay.floor h.q.hL z0x1 d2x1 yn d3x2 z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 2 ζ hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.pay.floor h.q.hL z0x1 d2x2 yn d3x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 3 ζ hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.pay.floor h.q.hL z0x1 d2x2 yn d3x2 z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 1 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 4 ζ h.pay.floor hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 yn d3x1 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 21 ζ d0x0 hz.hw ur av h.q.hc h.bi d2x1 erz ezr h.q.hr h.q.hL z0x1 d3x1 h.q.hv.1 d4x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 22 ζ d0x0 h.limit ez ezr h.q.he.2 h.q.hc h.bi d1x1 h.pay.pole.1 un h.q.hL z0x1 d2x1 h.q.hi d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 23 ζ d1x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d1x0 ut h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 24 ζ d1x3 ezr h.q.hv.1 erz h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 25 ζ d1x3 d1x0 h.q.hi re erz h.q.hc h.bi d1x2 h.q.hv.1 ut h.q.hL z0x1 d2x1 d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 26 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 27 ζ d1x3 erz h.q.hi d2x0 h.q.hc h.bi re h.q.he.2 d1x0 ut h.q.hL z0x1 d3x1 h.limit d4x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 28 ζ d1x3 erz ez h.q.hi h.q.hc h.bi vr av d1x0 ut h.q.hL z0x1 d3x1 d2x1 d4x1 z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 2 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 5 ζ h.pay.floor hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 yn d3x1 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 29 ζ d0x0 hz.hw ezr ur h.q.hv.1 h.q.hc h.bi d2x1 erz h.q.hr av h.q.hL z0x1 d3x1 d4x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 30 ζ d0x0 h.limit ez ezr h.q.he.2 h.q.hc h.bi d1x1 h.pay.pole.1 un h.q.hL z0x1 d2x1 h.q.hi d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 31 ζ d1x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d1x0 ut h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 0 ζ d1x3 ezr h.q.hv.1 erz h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 1 ζ d1x3 d1x0 h.q.hi re erz h.q.hc h.bi d1x2 h.q.hv.1 ut h.q.hL z0x1 d2x1 d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 2 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 3 ζ d1x3 erz h.q.hi d2x0 h.q.hc h.bi re h.q.he.2 d1x0 ut h.q.hL z0x1 d3x1 h.limit d4x1 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 4 ζ d1x3 erz ez h.q.hi h.q.hc h.bi vr av d1x0 ut h.q.hL z0x1 d3x1 d2x1 d4x1 z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 4 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 5 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 6 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 7 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases cashZ with d2x0|d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k3 0 kwz d3x0 h.q.hv.1 ez d0x0)
      ·rcases splitMultiple53 hb0 (by decide) (-3) with d4x0|d4x0
       ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1,d5x2⟩|⟨d5x0,d5x1,d5x2⟩|⟨d5x0,d5x1⟩
        ·exact False.elim (WidePrice73.f3 fg73k2 3 d5x0 d4x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 3 d5x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 8 ζ h.q.hK h.q.he.2 kwz ut h.q.hc h.bi uk h.pay.pos d1x0 h.q.hi h.q.hL z0x1 d0x1 d5x1 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases h.zeros60 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f2 fg73k1 0 d6x0 d5x0 d7x0)
          ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1⟩
           ·exact False.elim (WidePrice73.f3 fg73k2 2 d8x0 d0x0)
           ·exact False.elim (WidePrice73.f3 fg73k2 2 d8x0 d0x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 9 ζ d7x0 d5x0 d3x0 d1x0 h.q.hc h.b0 h.so h.q.hi h.pay.pos h.q.hL z0x1 d0x1 h.q.he.2 d8x1 d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1⟩
           ·exact False.elim (WidePrice73.f3 fg73k2 2 d8x0 d0x0)
           ·exact False.elim (WidePrice73.f3 fg73k2 2 d8x0 d0x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 6 ζ d5x0 ay d3x0 d1x0 h.q.hc h.b0 h.so h.q.hi h.pay.pos d6x1 ut h.q.hL z0x1 d0x1 d7x0 d8x1 d4x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1⟩
            ·exact False.elim (WidePrice73.f3 fg73k2 2 d9x0 d0x0)
            ·exact False.elim (WidePrice73.f3 fg73k2 2 d9x0 d0x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 10 ζ h.so d8x0 h.q.hc h.b0 d3x0 ez h.pay.pos d5x0 ut h.q.hv.1 h.q.hL z0x1 d0x1 d9x1 d4x0
           ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1,d9x2⟩|⟨d9x0,d9x1⟩
            ·exact False.elim (WidePrice73.f3 fg73k2 2 d9x0 d0x0)
            ·exact False.elim (WidePrice73.f3 fg73k2 2 d9x0 d0x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 11 ζ d1x0 ez d3x0 h.q.hc h.bi d8x0 h.pay.pos d5x0 ut h.q.hi h.q.hL z0x1 d0x1 d9x1
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 5 ζ ez h.q.hi h.so d6x1 h.q.hc h.b0 d6x2 h.pay.floor d5x0 ut h.q.he.2 h.q.hL z0x1 d0x1 d7x1 d0x0
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 6 ζ d6x3 ez h.so d6x1 h.q.hc h.b0 d6x2 d5x0 ut h.q.hi h.q.hL z0x1 d0x1 h.q.he.2 d7x1 d0x0
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 5 ζ ez h.q.hi h.so d6x1 h.q.hc h.b0 d6x2 h.pay.floor d5x0 ut h.q.he.2 h.q.hL z0x1 d0x1 d7x1 d0x0
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 7 ζ h.q.hi d1x0 h.so d6x1 h.q.hc h.b0 d6x3 d6x2 d5x0 ut h.q.hL z0x1 d0x1 h.q.he.2 d7x1 d0x0
         ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1,d7x2⟩|⟨d7x0,d7x1⟩
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact False.elim (WidePrice73.f3 fg73k2 2 d7x0 d0x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 8 ζ h.q.he.2 ez h.so d6x1 h.q.hc h.b0 d6x3 d6x2 d5x0 ut h.q.hL z0x1 d0x1 h.q.hi d7x1 d0x0
        ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x1 d6x0)
         ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
          ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x1 d7x0)
          ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1,d8x2⟩|⟨d8x0,d8x1⟩
           ·exact False.elim (WidePrice73.f3 fg73k2 2 d8x0 d0x0)
           ·exact False.elim (WidePrice73.f3 fg73k2 2 d8x0 d0x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 9 ζ h.q.he.2 d7x1 d3x0 h.q.hi h.q.hc h.bi d5x4 h.pay.pos av d1x0 um h.q.hL z0x1 d0x1 d8x1 d0x0
     ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f3 fg73k2 4 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 4 d3x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 12 ζ h.q.hK h.q.he.2 kwz ut h.q.hc h.bi h.q.hi uk h.pay.pos d1x0 h.q.hL z0x1 d0x1 d3x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 13 ζ h.q.hK h.q.he.2 kwz ut h.q.hc h.bi h.q.hi uk h.pay.pos d1x0 h.q.hL z0x1 d0x1 d0x0 d2x1
     ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 d0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 5 d2x0 d0x0)
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 d0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 2 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 14 ζ ut ez kwz h.q.hi h.q.hc h.bi kz h.pay.pos uv h.q.hL z0x1 d0x1 d1x0 d2x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 10 ζ h.q.hi d0x0 ie h.q.he.2 h.q.hc h.bi uk h.pay.pos ut h.q.hL z0x1 d1x1 h.q.hK jetCost hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 11 ζ h.so d1x0 ie h.q.hi h.q.hc h.b0 d0x0 h.pay.pos uv ut h.q.hL z0x1 d1x2 h.q.he.1 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 7 ζ z0x0 d0x0 h.q.he.1 h.so h.q.ha h.q.hc h.b0 h.q.hi av h.pay.pos h.q.hv.1 ut h.q.hL z0x1 d1x1 jetCost hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 8 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d1x2 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 12 ζ h.so z0x0 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pos uv ut h.q.hL z0x1 d1x2 h.q.he.1 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 9 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 10 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 9 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d1x2 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 9 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 10 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 11 d1x0 z0x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x1 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 13 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg uv ut d1x1 z0x2 d2x2 h.q.he.1 jetCost z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d1x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 14 d2x1 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 14 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg uv ut h.q.hL z0x2 d2x1 h.q.he.1 jetCost d1x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 11 d1x0 z0x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x1 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 10 ζ h.pay.pos h.so d0x0 av h.q.hv.1 h.q.hi h.q.hc h.b0 h.q.he.1 hg h.pay.pole.1 un d1x1 z0x2 d2x2 jetCost d1x0
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d1x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 7 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 14 d2x1 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 11 ζ h.pay.floor d0x0 av ie h.q.hi hw h.bi her cm h.q.he.2 h.pay.pole.1 un h.q.hL z0x2 d2x1 jetCost d1x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 15 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 16 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 17 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 12 ζ hw h.pay.floor ie av h.q.hi h.q.hc h.bi d0x0 hg h.q.hv.2 uv ut h.q.hL z0x2 d1x1 jetCost z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 15 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 16 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 17 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 13 ζ h.pay.floor d0x0 av ie her h.q.he.2 h.bi hw cm h.q.hi h.pay.pole.1 un h.q.hL z0x2 d1x1 jetCost z0x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 18 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 19 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 20 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 14 ζ hw h.pay.floor ie av h.q.hi h.q.hc h.bi d0x0 hg h.q.hv.2 uv ut h.q.hL z0x1 d1x1 jetCost z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 18 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 19 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 20 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 15 ζ z0x0 h.pay.floor ie h.pay.pole.1 hw her h.q.he.2 h.bi av cm d0x0 h.q.hi un h.q.hL z0x1 d1x1 jetCost
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k14 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos av ut wax0 wax1 d3x1 lmu hg d4x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 16 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pos uv ut wax0 wax1 d4x1 lmu h.q.he.1 hg d5x1
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 1 d5x0 d1x1 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k14 1 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos av ut wax3 wax0 d4x3 d3x3 d2x0 hg wax1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 17 ζ h.so hk h.q.hi h.q.hc h.b0 ie h.pay.pos uv ut wax3 wax0 d5x3 d4x3 d3x0 h.q.he.1 hg wax1
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 d5x0 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k14 2 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos av ut d4x3 d0x0 d3x3 lmu hg wax3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 18 ζ h.so hk h.q.hi wax0 h.q.hc h.b0 ie h.pay.pos uv ut d5x3 d0x0 d4x3 lmu h.q.he.1 hg wax3
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 3 d1x1 d5x0 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k14 3 ζ hk h.q.he.1 h.so ie d0x0 g0x0 h.b0 h.pay.pole.1 h.q.hi h.pay.pos av ut h.q.hr d4x2 d3x2 lmu cm wax2
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 15 ζ h.so hk h.q.hi g0x0 h.b0 h.q.he.1 h.q.hs h.pay.pos ur ut d4x2 d3x2 wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 h.q.hv.1 cm h.pay.pos av ut y2 y hL lmu3 d2x0 y3 d1x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 1 ζ cm hk d2x0 h.q.he.1 d0x0 h.so h.b0 h.pay.pole.1 h.q.hv.1 h.q.hi h.q.ha y h.pay.pos lmu3 lmu y2 av y3 d1x0 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 2 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 h.pay.pole.1 un h.q.hi ie y2 h.pay.pos lmu3 h.q.hr y av y3 d2x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 3 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 h.pay.pole.1 ut h.q.hi ie y2 h.pay.pos h.q.hr y d2x0 av y3 lmu3 g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 4 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi h.q.hv.1 h.pay.pole.1 h.q.ha h.pay.pos lmu2 y y2 d3x0 av y3 lmu3 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 5 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.pay.pole.1 h.q.hv.1 h.q.hi h.q.ha y h.pay.pos lmu2 lmu3 y2 av y3 d3x0 g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 6 ζ cm hk d0x0 h.q.he.1 d3x0 h.so h.b0 h.pay.pole.1 un h.q.hi ie y2 h.pay.pos lmu d1x0 y av y3 d2x0 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k15 0 ζ h.so hk h.q.hi d0x0 ie h.b0 cm h.pay.pos uv ut y2 d1x0 y lmu3 d3x0 h.q.he.1 y3 d2x0 g0x0
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 7 ζ d1x0 h.q.he.1 lmu2 h.q.ha d2x0 h.q.hi h.b0 h.q.hv.1 cm h.pay.pos av ut h.so y y2 d3x0 y3 hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 8 ζ cm d1x0 d3x0 h.q.he.1 d2x0 h.so h.b0 h.pay.pole.1 lmu2 h.q.hi h.q.ha h.q.hv.1 h.pay.pos y y2 av y3 hk g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k16 9 ζ cm h.q.hr d2x0 h.q.he.1 d3x0 h.so h.b0 h.pay.pole.1 lmu h.q.hi ie un h.pay.pos y y2 av y3 hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k15 1 ζ h.so d1x0 h.q.hi h.q.hv.1 h.b0 h.q.he.1 cm h.pay.pos ut hk y2 rv y d3x0 ur y3 d2x0 g0x0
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
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k5 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k5 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 19 ζ hw h.q.hv.1 ut av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos wax1 wax2 d0x2 d1x2 wax0
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    obtain ⟨d1x0,d1x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with d2x0|d2x0
    ·rcases step53 k (69) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f8 fg73k5 5 d3x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·rcases step53 i (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k6 0 d4x0 high.eq la h.q.hv.1 h.q.ha h.b0 h.q.he.2 hg d2x0 wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 20 ζ ie high.eq la h.q.ha d4x0 h.q.hc d3x0 h.q.hv.2 hg h.pay.pos av ut h.q.hL wax1 d1x1 wax0 d0x1
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 d4x0 d3x0 d5x0)
       ·rcases step53 k (70) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 16 ζ d3x0 d5x0 d6x0 d2x0 g0x0 cm h.so h.q.hv.1 h.pay.pos h.b0 h.q.hL wax1 d1x1 ie wax0 d0x1
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 17 ζ d6x0 d2x0 h.so h.b0 h.q.hi d3x0 g0x0 d5x0 h.pay.pos cm h.q.hL wax1 d1x1 ie wax0 d0x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 21 ζ d2x0 high.eq h.q.hi d4x0 g0x0 h.bi wax0 h.pay.pos ie h.q.he.1 ut h.q.hL wax1 d1x1 d3x0 cm d0x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 22 ζ wax0 d4x1 h.so ie h.q.hc h.b0 high.eq hg h.pay.pos h.q.hi ut h.q.hL wax1 d1x1 h.q.he.1 d3x0 d0x1
      ·exact False.elim (WidePrice73.f9 fg73k6 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d4x2 hg h.q.hv.1 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 23 ζ hg h.so high.eq d3x2 uv h.q.hc h.b0 wax0 h.q.he.1 h.q.hi d3x1 h.q.hv.1 h.q.hL wax1 d1x1 h.pay.pos d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 24 ζ h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.q.hv.1 h.pay.pos d0x3 av h.pay.pole.1 un wax1 wax3 d1x3 hg wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases step53 r (89) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 25 ζ h.q.hv.1 h.so d2x0 h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg ie av ut h.q.hL wax2 d0x2 d1x2 wax0
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (83) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f7 fg73k4 0 d6x0 h.b0 ie d2x0 h.q.hv.1 d5x0 h.so wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 18 ζ d6x0 h.pay.pos h.q.hv.1 d5x0 g0x0 h.b0 cm d2x0 h.so d3x0 ut h.q.hL wax2 d0x2 d1x2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k10 19 ζ h.q.he.1 h.q.hi d2x0 d3x0 g0x0 h.bi d4x0 cm h.pay.pos d5x0 ut h.q.hL wax2 d0x2 d1x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 26 ζ ie high.eq h.q.hi h.so d4x1 h.pay.pos h.q.hc d4x0 h.b0 hg d3x0 ut h.q.hL wax2 d0x2 d1x2 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 27 ζ h.q.hi high.eq h.so d3x2 uv h.q.hc h.q.he.1 hg h.b0 d3x1 h.q.hv.1 h.q.hL wax2 d0x2 h.pay.pos d1x2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 28 ζ h.q.hv.1 h.q.ha h.q.he.2 high.w2 lm h.q.hc h.bi h.pay.floor d1x1 h.q.hv.2 d4x0 av wax1 wax2 d2x2 d3x2 wax0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 29 ζ h.q.hv.1 cm high.eq d8x0 ie d4x0 g0x0 h.bi lm d1x1 d7x0 d6x0 wax1 wax2 d2x2 d3x2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 30 ζ d7x0 h.q.hi h.q.he.1 wax0 cm high.eq g0x0 h.bi d5x0 d1x1 d8x0 d6x0 wax1 wax2 d2x2 d4x0 d3x2
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 31 ζ h.q.hv.1 d4x0 d8x0 cm lm g0x0 h.bi ie d1x1 d6x0 h.pay.floor wax1 wax2 d2x2 high.eq d3x2 wax0
          ·rcases step53 T (174) with d9x0|d9x0
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 0 ζ d8x0 d10x0 cm h.q.he.1 d4x0 d5x0 g0x0 h.bi high.eq d1x1 d6x0 wax1 wax2 d2x2 h.q.hi d3x2 wax0
            ·exact False.elim (WidePrice73.f2 fg73k1 4 d9x0 d10x0 un)
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f2 fg73k1 5 d6x0 d10x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 1 ζ d8x0 d6x0 cm d4x0 h.q.he.1 h.q.hi g0x0 h.bi d5x0 h.pay.floor d10x0 wax1 wax2 d2x2 high.eq d3x2 wax0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·rcases step53 T (180) with d8x0|d8x0
          ·rcases splitGap53 h.modT (by decide) (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 2 ζ high.eq cm d6x2 ie d7x0 g0x0 h.bi d9x0 d1x1 lm um wax1 wax2 d2x2 d5x0 d3x2 wax0
           ·exact False.elim (WidePrice73.f2 fg73k1 6 d9x0 d6x0 d8x0)
          ·rcases step53 r (86) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f6 fg73k3 1 h.q.hv.1 ie lm d6x2 hg d4x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 3 ζ d9x0 high.eq cm d7x0 d8x0 lm g0x0 h.bi d1x1 d5x0 h.pay.floor wax1 wax2 d2x2 uv d3x2 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 4 ζ h.pay.floor cm high.eq high.w5 h.q.hi g0x0 h.bi ie d1x1 h.q.he.1 um wax1 wax2 d2x2 d7x0 d3x2 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d5x4 d0x0)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f9 fg73k6 2 d0x3 h.q.hv.1 h.q.hv.2 d0x1 d3x0 high.eq g0x0 h.q.he.2 d2x0 wax0)
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 5 ζ av d0x2 d2x0 h.q.ha high.eq h.q.hc h.bi hg d3x0 h.q.hv.2 h.pay.pole.1 h.q.hv.1 wax1 wax2 d1x2 d4x2 wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·obtain ⟨d5x0,d5x1,d5x2,_⟩:=jetCell
        exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 6 ζ d0x3 high.eq d3x0 d4x0 ie g0x0 h.bi d0x1 cm d0x0 ut wax1 wax2 d1x2 d2x0 d5x2 wax0
       ·obtain ⟨d5x0,d5x1,d5x2,_⟩:=jetCell
        exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 7 ζ high.eq h.q.he.1 d3x0 d2x0 g0x0 h.bi cm d4x0 h.q.hi d0x0 ut wax1 wax2 d1x2 d0x1 d5x2 wax0
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 8 ζ d0x3 high.eq high.w2 d3x0 h.q.hi g0x0 h.bi ie cm uv ut wax1 wax2 d1x2 d3x1 d4x2 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k3 2 hg lm d1x0 h.q.he.2 d0x1 h.q.ha d3x0)
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 9 ζ d0x3 high.eq d3x0 h.q.hi g0x0 h.bi cm d0x1 d1x0 d0x0 ut wax1 wax2 d2x2 lm d4x2 wax0
     ·exact False.elim (WidePrice73.f6 fg73k3 3 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 10 ζ d0x3 h.q.hv.1 cm high.eq lm d0x1 g0x0 h.bi h.q.he.1 d0x0 ut wax1 wax2 d1x2 ie d2x2 wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 11 ζ d0x3 h.q.he.1 h.q.hv.1 d0x1 high.eq g0x0 h.bi cm lm d0x0 ut wax1 wax2 d1x2 ie d2x2 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 12 ζ h.pay.floor cm high.eq ie h.q.hi g0x0 h.bi lm d1x1 high.w2 h.q.he.1 av h.q.hL y7 d2x1 d3x1 wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 13 ζ d0x3 high.eq h.q.hi h.q.hv.1 lm h.q.he.1 g0x0 h.bi cm d0x0 ut h.q.hL y7 d1x1 high.w2 d2x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 14 ζ d0x3 cm h.q.ha lm g0x0 h.bi h.q.hi d0x1 d1x0 d0x0 ut h.q.hL y7 d2x1 high.eq d3x1 wax0
      ·exact False.elim (WidePrice73.f6 fg73k3 3 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 15 ζ d0x3 h.q.hv.1 h.q.he.1 high.eq lm g0x0 h.bi d0x1 cm d0x0 ut h.q.hL y7 d1x1 ie d2x1 wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 16 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 h.bi high.eq lm d0x0 ut h.q.hL y7 d1x1 ie d2x1 wax0
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 17 ζ h.pay.floor cm h.q.he.1 ie high.eq g0x0 h.bi h.q.hi d1x1 high.w2 lm av h.q.hL wax1 d2x1 d3x1 ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 18 ζ d0x3 high.eq h.q.hv.1 lm h.q.he.1 g0x0 h.bi cm h.q.hi high.w2 d0x0 ut h.q.hL wax1 d1x1 d2x1 ge8
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 19 ζ d0x3 h.q.hi cm h.q.ha g0x0 h.bi lm d0x1 d1x0 d0x0 ut h.q.hL wax1 d2x1 high.eq d3x1 ge8
      ·exact False.elim (WidePrice73.f6 fg73k3 4 high.w2 d0x2 h.q.hi h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 20 ζ d0x3 lm h.q.he.1 high.eq d0x1 g0x0 h.bi h.q.hv.1 cm d0x0 ut h.q.hL wax1 d1x1 ie d2x1 ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 21 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 h.bi high.eq lm d0x0 ut h.q.hL wax1 d1x1 ie d2x1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 22 ζ av high.eq la g0x1 h.q.hi d0x0 h.b0 h.q.he.1 h.so h.pay.pos h.q.hv.1 ut h.q.hL y y2 y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 23 ζ h.so h.q.hi av g0x1 high.eq h.q.he.1 h.b0 h.pay.pos g0x0 h.q.hv.1 h.pay.pole.1 un d0x1 y y2 y3 d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 24 ζ h.pay.floor g0x1 high.w2 ie high.eq g0x0 h.bi lm d2x1 h.q.hi h.q.he.1 av h.q.hL y y2 y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 25 ζ d1x3 h.q.he.1 h.q.hi g0x1 lm high.eq h.q.hv.1 h.bi g0x0 d1x0 ut h.q.hL y y2 high.w2 y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 26 ζ d1x3 g0x1 g0x0 high.w5 high.w2 h.q.hi h.bi ie d1x0 uv ut h.q.hL y y2 high.eq y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 27 ζ d1x3 lm h.q.hv.1 high.eq d1x1 g0x0 h.bi g0x1 ie h.q.he.1 d1x0 ut h.q.hL y y2 y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 28 ζ d1x3 g0x1 h.q.he.1 d1x1 ie high.eq g0x0 h.bi h.q.hv.1 lm d1x0 ut h.q.hL y y2 y3 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 29 ζ av g0x1 la d0x0 h.q.hi high.eq h.b0 h.q.he.1 h.so h.pay.pos h.q.hv.1 ut h.q.hL y y2 y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 30 ζ h.pay.pos g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 h.q.hv.1 h.q.ha h.pay.pole.1 h.so d0x1 y y2 y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k12 31 ζ d0x0 g0x0 h.q.hi lm high.eq ie h.pay.floor h.bi h.q.he.1 cm high.w2 av ut h.q.hL y y2 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k13 0 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.q.hL y y2 y3 g0x0
