import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def tc6a89afd679r0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def tc6a89afd679r1:FQ.R:=.ge (.v 0) (.k 1)
private noncomputable def tc6a89afd679r2:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def tc6a89afd679r3:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul (32) (.v 1)))
private noncomputable def tc6a89afd679r4:FQ.R:=.lt (.v 0) (.k 34)
private noncomputable def tc6a89afd679r5:FQ.R:=.ge (.v 1) (.k 2)
private noncomputable def tc6a89afd679r6:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul (32) (.v 1))))
private noncomputable def tc6a89afd679r7:FQ.R:=.ge (.v 0) (.k 34)
private noncomputable def tc6a89afd679r8:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def tc6a89afd679r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def tc6a89afd679r10:FQ.R:=.le (.k 0) (.sub (.neg (.v 0)) (.v 1))
private noncomputable def tc6a89afd679r11:FQ.R:=.ge (.v 1) (.k 1)
private noncomputable def tc6a89afd679r12:FQ.R:=.le (.k 0) (.sub (.mul (4) (.v 0)) (.mul (8) (.v 1)))
private noncomputable def tc6a89afd679r13:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def tc6a89afd679r14:FQ.R:=.ge (.v 1) (.k 0)
private noncomputable def tc6a89afd679r15:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def tc6a89afd679r16:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 1)) (.mul (2) (.v 2))))
private noncomputable def tc6a89afd679r17:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def tc6a89afd679r18:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def tc6a89afd679r19:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def tc6a89afd679r20:FQ.R:=.ge (.v 0) (.k 8)
private noncomputable def tc6a89afd679r21:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def tc6a89afd679r22:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 3))))
private noncomputable def tc6a89afd679r23:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def tc6a89afd679r24:FQ.R:=.ge (.sub (.v 1) (.mul (3) (.v 0))) (.k 34)
private noncomputable def tc6a89afd679r25:FQ.R:=.lt (.v 3) (.k 17)
private noncomputable def tc6a89afd679r26:FQ.R:=.eq (.v 0) (.mul (32) (.v 1))
private noncomputable def tc6a89afd679r27:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul (2) (.v 3)))
private noncomputable def tc6a89afd679r28:FQ.R:=.lt (.sub (.v 2) (.v 0)) (.neg (.k 26))
private noncomputable def tc6a89afd679r29:FQ.R:=.ge (.sub (.v 3) (.mul (16) (.v 1))) (.neg (.k 13))
private noncomputable def tc6a89afd679r30:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def tc6a89afd679r31:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 2)) (.v 3)) (.mul (4) (.v 1))) (.mul (3) (.v 4))) (.v 0))
private noncomputable def tc6a89afd679r32:FQ.R:=.ge (.v 3) (.k 41)
private noncomputable def tc6a89afd679r33:FQ.R:=.lt (.v 2) (.k 21)
private noncomputable def tc6a89afd679r34:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def tc6a89afd679r35:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def tc6a89afd679r36:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 4)) (.mul (3) (.v 0))) (.k 6))
private noncomputable def tc6a89afd679r37:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def tc6a89afd679r38:FQ.R:=.le (.k 0) (.add (.sub (.k 5) (.add (.add (.sub (.v 3) (.v 0)) (.v 4)) (.v 1))) (.mul (8) (.v 5)))
private noncomputable def tc6a89afd679r39:FQ.R:=.le (.k 0) (.add (.sub (.mul (2) (.v 3)) (.v 0)) (.mul (2) (.v 4)))
private noncomputable def tc6a89afd679r40:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def tc6a89afd679r41:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def tc6a89afd679r42:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.add (.sub (.v 0) (.v 1)) (.v 2)) (.v 3))) (.mul (4) (.v 4)))
private noncomputable def tc6a89afd679r43:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 0) (.v 1)) (.v 2)) (.v 3)) (.mul (8) (.v 5)))
private noncomputable def tc6a89afd679r44:FQ.R:=.ge (.v 5) (.k 0)
private noncomputable def tc6a89afd679r45:FQ.R:=.lt (.v 4) (.k 0)
private noncomputable def tc6a89afd679r46:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 0) (.v 1)) (.v 2)) (.v 3)) (.mul (4) (.v 4)))
private noncomputable def tc6a89afd679r47:FQ.R:=.le (.k 0) (.add (.sub (.k 5) (.add (.add (.sub (.v 0) (.v 1)) (.v 2)) (.v 3))) (.mul (8) (.v 5)))
private noncomputable def tc6a89afd679r48:FQ.R:=.ge (.v 4) (.k 8)
private noncomputable def tc6a89afd679r49:FQ.R:=.lt (.v 5) (.k 4)
private noncomputable def tc6a89afd679r50:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.add (.sub (.v 3) (.v 0)) (.v 4)) (.v 1))) (.mul (4) (.v 5)))
private noncomputable def tc6a89afd679r51:FQ.R:=.ge (.v 4) (.k 41)
private noncomputable def tc6a89afd679r52:FQ.R:=.ge (.v 3) (.k 21)
private noncomputable def tc6a89afd679r53:FQ.R:=.lt (.v 2) (.k 13)
private noncomputable def tc6a89afd679r54:FQ.R:=.lt (.v 5) (.k 10)
private noncomputable def tc6a89afd679r55:FQ.R:=.ge (.v 4) (.k 10)
private noncomputable def tc6a89afd679r56:FQ.R:=.lt (.v 5) (.k 5)
private noncomputable def tc6a89afd679r57:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 2)) (.v 3)) (.mul (3) (.v 4))) (.mul (4) (.v 1))) (.v 0)) (.mul (3) (.v 5)))
private noncomputable def tc6a89afd679r58:FQ.R:=.ge (.sub (.v 3) (.mul (3) (.v 5))) (.k 34)
private noncomputable def tc6a89afd679r59:FQ.R:=.lt (.sub (.add (.v 2) (.v 4)) (.mul (2) (.v 5))) (.k 12)
private noncomputable def tc6a89afd679r60:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def tc6a89afd679r61:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.k 1)) (.v 4))
private noncomputable def tc6a89afd679r62:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.v 2)) (.mul (8) (.v 5)))
private noncomputable def tc6a89afd679r63:FQ.R:=.ge (.sub (.v 5) (.mul (4) (.v 1))) (.k 0)
private noncomputable def tc6a89afd679r64:FQ.R:=.lt (.sub (.v 3) (.v 0)) (.neg (.k 3))
private noncomputable def tc6a89afd679r65:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 0) (.k 2)) (.add (.add (.sub (.v 1) (.v 2)) (.v 3)) (.v 4))) (.mul (4) (.v 5))) (.v 4))
private noncomputable def tc6a89afd679r66:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul (2) (.add (.add (.sub (.v 1) (.v 2)) (.v 3)) (.v 4)))) (.mul (8) (.v 5)))
private noncomputable def tc6a89afd679r67:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def tc6a89afd679r68:FQ.R:=.lt (.v 6) (.k 0)
private noncomputable def tc6a89afd679r69:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 1)) (.v 2)) (.mul (4) (.v 3))) (.mul (3) (.v 4))) (.v 0)) (.mul (4) (.v 5))) (.mul (2) (.v 6)))
private noncomputable def tc6a89afd679r70:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def tc6a89afd679r71:FQ.R:=.ge (.v 2) (.k 25)
private noncomputable def tc6a89afd679r72:FQ.R:=.lt (.sub (.add (.v 1) (.v 4)) (.mul (2) (.v 5))) (.k 13)
private noncomputable def tc6a89afd679r73:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def tc6a89afd679r74:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 0)) (.mul (3) (.v 2))) (.k 10))
private noncomputable def tc6a89afd679r75:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 3)) (.v 4)) (.mul (4) (.v 5))) (.mul (3) (.v 0))) (.v 6))
private noncomputable def tc6a89afd679r76:FQ.R:=.lt (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 3)) (.v 4)) (.mul (3) (.v 2))) (.mul (3) (.v 0))) (.v 6)) (.mul (4) (.v 5))) (.k 1)
private noncomputable def tc6a89afd679r77:FQ.R:=.lt (.v 1) (.k 8)
private noncomputable def tc6a89afd679r78:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def tc6a89afd679r79:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 3) (.v 4)) (.v 5)))
private noncomputable def tc6a89afd679r80:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.v 0)) (.mul (3) (.v 6))) (.k 6))
private noncomputable def tc6a89afd679r81:FQ.R:=.ge (.v 3) (.k 3)
private noncomputable def tc6a89afd679r82:FQ.R:=.lt (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 3)) (.v 5)) (.mul (3) (.v 6))) (.mul (3) (.v 0))) (.v 1)) (.mul (4) (.v 2))) (.k 1)
private noncomputable def tc6a89afd679r83:FQ.R:=.lt (.v 4) (.k 8)
private noncomputable def tc6a89afd679r84:FQ.R:=.le (.k 0) (.add (.sub (.k 5) (.add (.add (.sub (.v 4) (.v 1)) (.v 5)) (.v 2))) (.mul (8) (.v 6)))
private noncomputable def tc6a89afd679r85:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 4) (.v 0)) (.mul (2) (.v 7))) (.mul (2) (.v 5)))
private noncomputable def tc6a89afd679r86:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def tc6a89afd679r87:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def tc6a89afd679r88:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def tc6a89afd679r89:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 1) (.mul (3) (.v 2))) (.v 2)) (.mul (2) (.v 3))) (.v 4))
private noncomputable def tc6a89afd679r90:FQ.R:=.le (.k 0) (.sub (.sub (.mul (2) (.v 2)) (.v 5)) (.v 6))
private noncomputable def tc6a89afd679r91:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 6))
private noncomputable def tc6a89afd679r92:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 5)) (.v 1)) (.mul (3) (.v 6))) (.mul (4) (.v 7))) (.v 0)) (.mul (3) (.v 2)))
private noncomputable def tc6a89afd679r93:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 5)) (.v 1)) (.mul (3) (.v 6))) (.mul (4) (.v 7))) (.v 0)) (.mul (4) (.v 2))) (.mul (2) (.v 3)))
private noncomputable def tc6a89afd679r94:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 6)) (.mul (3) (.v 2))) (.k 2))
private noncomputable def tc6a89afd679r95:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def tc6a89afd679r96:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def tc6a89afd679r97:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 0)) (.v 6))
private noncomputable def tc6a89afd679r98:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def tc6a89afd679r99:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def tc6a89afd679r100:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (4) (.v 4))) (.mul (3) (.v 7))) (.v 3))
private noncomputable def tc6a89afd679r101:FQ.R:=.lt (.v 5) (.k 3)
private noncomputable def tc6a89afd679r102:FQ.R:=.ge (.v 2) (.k 3)
private noncomputable def tc6a89afd679r103:FQ.R:=.le (.k 0) (.sub (.sub (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def tc6a89afd679r104:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 3))
private noncomputable def tc6a89afd679r105:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 2)) (.v 6)) (.mul (3) (.v 3))) (.mul (4) (.v 4))) (.v 0)) (.mul (3) (.v 1)))
private noncomputable def tc6a89afd679r106:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def tc6a89afd679r107:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 7)) (.mul (2) (.v 8))) (.mul (3) (.v 1))) (.v 6)) (.v 3))
private noncomputable def tc6a89afd679r108:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 8) (.v 7)) (.v 5)) (.k 1))
private noncomputable def tc6a89afd679r109:FQ.R:=.le (.k 0) (.sub (.v 5) (.mul (32) (.v 6)))
private noncomputable def tc6a89afd679r110:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 4))
private noncomputable def tc6a89afd679r111:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 8) (.mul (2) (.v 5))) (.v 0)) (.v 1))
private noncomputable def tc6a89afd679r112:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 1))) (.mul (2) (.v 2))) (.mul (5) (.v 7))) (.k 2)) (.mul (5) (.v 8)))
private noncomputable def tc6a89afd679r113:FQ.R:=.lt (.v 3) (.k 12)
private noncomputable def tc6a89afd679r114:FQ.R:=.ge (.v 6) (.k 2)
private noncomputable def tc6a89afd679r115:FQ.R:=.lt (.v 3) (.k 13)
private noncomputable def tc6a89afd679r116:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 3)) (.mul (2) (.v 4)))
private noncomputable def tc6a89afd679r117:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 2)) (.v 6))
private noncomputable def tc6a89afd679r118:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def tc6a89afd679r119:FQ.R:=.ge (.v 4) (.k 18)
private noncomputable def tc6a89afd679r120:FQ.R:=.lt (.v 6) (.k 25)
private noncomputable def tc6a89afd679r121:FQ.R:=.ge (.sub (.add (.v 5) (.v 0)) (.mul (2) (.v 8))) (.k 12)
private noncomputable def tc6a89afd679r122:FQ.R:=.lt (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 8))) (.mul (3) (.v 0))) (.v 1)) (.mul (4) (.v 7))) (.k 1)
private noncomputable def tc6a89afd679r123:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul (2) (.add (.add (.sub (.v 5) (.v 0)) (.v 6)) (.v 1)))) (.mul (8) (.v 7)))
private noncomputable def tc6a89afd679r124:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 9))
private noncomputable def tc6a89afd679r125:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (4) (.v 9))) (.mul (3) (.v 8))) (.v 3))
private noncomputable def tc6a89afd679r126:FQ.R:=.ge (.v 2) (.k 12)
private noncomputable def tc6a89afd679r127:FQ.R:=.ge (.v 7) (.k 9)
private noncomputable def tc6a89afd679r128:FQ.R:=.ge (.v 9) (.k 1)
private noncomputable def tc6a89afd679r129:FQ.R:=.lt (.v 5) (.k 22)
private noncomputable def tc6a89afd679r130:FQ.R:=.le (.k 0) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def tc6a89afd679r131:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 7))
private noncomputable def tc6a89afd679r132:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 8)) (.v 2)) (.mul (3) (.v 0))) (.mul (4) (.v 7))) (.v 1)) (.mul (4) (.v 6))) (.mul (2) (.v 5)))
private noncomputable def tc6a89afd679r133:FQ.R:=.lt (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 8)) (.v 9)) (.mul (3) (.v 6))) (.mul (3) (.v 0))) (.v 1)) (.mul (4) (.v 7))) (.k 1)
private noncomputable def tc6a89afd679r134:FQ.R:=.lt (.sub (.v 9) (.v 6)) (.k 5)
private noncomputable def tc6a89afd679r135:FQ.R:=.ge (.v 4) (.k 4)
private noncomputable def tc6a89afd679r136:FQ.R:=.le (.k 0) (.add (.sub (.k 5) (.add (.add (.sub (.v 5) (.v 1)) (.v 6)) (.v 2))) (.mul (8) (.v 7)))
private noncomputable def tc6a89afd679r137:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def tc6a89afd679r138:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 32))
private noncomputable def tc6a89afd679r139:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 8))
private noncomputable def tc6a89afd679r140:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul (2) (.v 9))) (.v 0)) (.v 1))
private noncomputable def tc6a89afd679r141:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (4) (.v 8))) (.mul (3) (.v 10))) (.v 4))
private noncomputable def tc6a89afd679r142:FQ.R:=.lt (.v 7) (.k 5)
private noncomputable def tc6a89afd679r143:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.sub (.add (.add (.sub (.sub (.add (.sub (.sub (.sub (.add (.mul (359) (.v 0)) (.mul (122) (.v 1))) (.mul (43) (.v 2))) (.mul (68) (.v 3))) (.mul (219) (.v 4))) (.mul (662) (.v 5))) (.mul (160) (.v 6))) (.mul (578) (.v 7))) (.mul (79) (.v 8))) (.mul (140) (.v 9))) (.mul (1003) (.v 10))))
private noncomputable def tc6a89afd679r144:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 7))) (.mul (3) (.v 5))) (.v 6)) (.mul (3) (.v 10)))
private noncomputable def tc6a89afd679r145:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def tc6a89afd679r146:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def tc6a89afd679r147:FQ.R:=.le (.k 0) (.add (.v 9) (.k 2))
private noncomputable def tc6a89afd679r148:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def tc6a89afd679r149:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tc6a89afd679r150:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.k 1)) (.mul (2) (.v 3)))
private noncomputable def tc6a89afd679r151:FQ.R:=.ge (.v 7) (.k 1)
private noncomputable def tc6a89afd679r152:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def tc6a89afd679r153:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 7))
private noncomputable def tc6a89afd679r154:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul (2) (.v 0)) (.k 2)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def tc6a89afd679r155:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 32))
private noncomputable def tc6a89afd679r156:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def tc6a89afd679r157:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 5)) (.v 2))
private noncomputable def tc6a89afd679r158:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.v 8) (.k 1)) (.mul (2) (.v 4))) (.v 3)) (.v 1)) (.mul (4) (.v 10)))
private noncomputable def tc6a89afd679r159:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 8)) (.k 8))
private noncomputable def tc6a89afd679r160:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 4)) (.mul (2) (.v 2)))
private noncomputable def tc6a89afd679r161:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 7))) (.mul (3) (.v 5))) (.v 6))
private noncomputable def tc6a89afd679r162:FQ.R:=.ge (.sub (.v 8) (.v 4)) (.neg (.k 26))
private noncomputable def tc6a89afd679r163:FQ.R:=.ge (.sub (.add (.v 0) (.v 5)) (.mul (2) (.v 10))) (.k 12)
private noncomputable def tc6a89afd679r164:FQ.R:=.lt (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (3) (.v 10))) (.mul (3) (.v 5))) (.v 6)) (.mul (4) (.v 7))) (.k 1)
private noncomputable def tc6a89afd679r165:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 0)) (.v 1)) (.mul (3) (.v 5))) (.mul (4) (.v 7))) (.v 6)) (.mul (3) (.v 10)))
private noncomputable def tc6a89afd679r166:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def tc6a89afd679r167:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 5)) (.mul (3) (.v 7)))
private noncomputable def tc6a89afd679r168:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 5)) (.mul (3) (.v 10))) (.k 2))
private noncomputable def tc6a89afd679r169:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 9) (.mul (2) (.v 8))) (.v 4)) (.mul (2) (.v 2)))
private noncomputable def tc6a89afd679r170:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 4))
private noncomputable def tc6a89afd679r171:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 5))
private noncomputable def tc6a89afd679r172:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 6)) (.v 7)) (.mul (3) (.v 5))) (.mul (4) (.v 3))) (.v 2)) (.mul (3) (.v 8)))
private noncomputable def tc6a89afd679r173:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (2) (.v 0))) (.mul (3) (.v 8))) (.v 7)) (.v 5))
private noncomputable def tc6a89afd679r174:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 1) (.v 9)) (.v 4)) (.mul (8) (.v 10)))
private noncomputable def tc6a89afd679r175:FQ.R:=.lt (.sub (.v 10) (.mul (4) (.v 1))) (.k 0)
private noncomputable def tc6a89afd679r176:FQ.R:=.lt (.sub (.add (.v 6) (.v 5)) (.mul (2) (.v 8))) (.k 5)
private noncomputable def tc6a89afd679r177:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 5)) (.mul (3) (.v 10))) (.k 6))
private noncomputable def tc6a89afd679r178:FQ.R:=.ge (.sub (.v 8) (.v 4)) (.neg (.k 3))
private noncomputable def tc6a89afd679r179:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.v 3))
private noncomputable def tc6a89afd679r180:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def tc6a89afd679r181:FQ.R:=.lt (.sub (.v 3) (.v 10)) (.k 5)
private noncomputable def tc6a89afd679r182:FQ.R:=.le (.k 0) (.sub (.sub (.mul (2) (.v 10)) (.v 0)) (.v 5))
private noncomputable def tc6a89afd679r183:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (2) (.v 8)) (.k 2)) (.mul (2) (.v 4))) (.v 1)) (.v 5)) (.mul (3) (.v 10)))
private noncomputable def tc6a89afd679r184:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (38) (.v 0)) (.mul (24) (.v 1))) (.mul (10) (.v 2))) (.mul (6) (.v 3))) (.mul (32) (.v 4))) (.mul (75) (.v 5))) (.mul (75) (.v 6))) (.mul (13) (.v 7))) (.mul (5) (.v 8))) (.mul (75) (.v 9))) (.mul (15) (.v 10))))
private noncomputable def tc6a89afd679r185:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 6))) (.mul (3) (.v 5))) (.v 11)) (.mul (3) (.v 9)))
private noncomputable def tc6a89afd679r186:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def tc6a89afd679r187:FQ.R:=.le (.k 0) (.add (.v 8) (.k 2))
private noncomputable def tc6a89afd679r188:FQ.R:=.le (.k 0) (.add (.v 10) (.k 5))
private noncomputable def tc6a89afd679r189:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def tc6a89afd679r190:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 1)) (.mul (2) (.v 4)))
private noncomputable def tc6a89afd679r191:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (2) (.v 7)) (.k 2)) (.mul (2) (.v 4))) (.v 1)) (.v 5)) (.mul (3) (.v 9)))
private noncomputable def tc6a89afd679r192:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 6))) (.mul (3) (.v 5))) (.v 11))
private noncomputable def tc6a89afd679r193:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul (3) (.v 10)))
private noncomputable def tc6a89afd679r194:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 5)) (.mul (2) (.v 10))) (.k 1))
private noncomputable def tc6a89afd679r195:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 8) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 11))) (.v 2))
private noncomputable def tc6a89afd679r196:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 8) (.k 2)) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 11))) (.v 2))
private noncomputable def tc6a89afd679r197:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul (2) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2)))) (.mul (8) (.v 11)))
private noncomputable def tc6a89afd679r198:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.v 3))
private noncomputable def tc6a89afd679r199:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def tc6a89afd679r200:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def tc6a89afd679r201:FQ.R:=.le (.k 0) (.add (.v 8) (.k 1))
private noncomputable def tc6a89afd679r202:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def tc6a89afd679r203:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def tc6a89afd679r204:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 8) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tc6a89afd679r205:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 11)))
private noncomputable def tc6a89afd679r206:FQ.R:=.le (.k 0) (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def tc6a89afd679r207:FQ.R:=.lt (.v 11) (.k 0)
private noncomputable def tc6a89afd679r208:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r209:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 5)) (.v 4)) (.v 8))
private noncomputable def tc6a89afd679r210:FQ.R:=.ge (.v 11) (.k 1)
private noncomputable def tc6a89afd679r211:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 7))) (.mul (3) (.v 5))) (.v 6)) (.mul (4) (.v 10))) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r212:FQ.R:=.le (.k 0) (.sub (.mul (2) (.v 11)) (.v 10))
private noncomputable def tc6a89afd679r213:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 1) (.mul (3) (.v 10))) (.v 10)) (.mul (2) (.v 11))) (.v 2))
private noncomputable def tc6a89afd679r214:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 0)) (.v 1)) (.mul (3) (.v 5))) (.mul (4) (.v 7))) (.v 6)) (.mul (4) (.v 10))) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r215:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 5)) (.mul (3) (.v 10))) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r216:FQ.R:=.le (.k 0) (.sub (.sub (.v 10) (.mul (2) (.v 11))) (.k 1))
private noncomputable def tc6a89afd679r217:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.k 1)) (.v 11))
private noncomputable def tc6a89afd679r218:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.mul (2) (.v 4))) (.mul (3) (.v 10))) (.v 1)) (.v 5))
private noncomputable def tc6a89afd679r219:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 5)) (.mul (3) (.v 10))) (.k 18))
private noncomputable def tc6a89afd679r220:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def tc6a89afd679r221:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 4)) (.k 8))
private noncomputable def tc6a89afd679r222:FQ.R:=.ge (.sub (.add (.v 0) (.v 5)) (.mul (2) (.v 10))) (.k 5)
private noncomputable def tc6a89afd679r223:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 4)) (.k 2))
private noncomputable def tc6a89afd679r224:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 2))
private noncomputable def tc6a89afd679r225:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 11))))
private noncomputable def tc6a89afd679r226:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def tc6a89afd679r227:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 4)) (.k 4))
private noncomputable def tc6a89afd679r228:FQ.R:=.ge (.v 11) (.k 3)
private noncomputable def tc6a89afd679r229:FQ.R:=.ge (.v 0) (.k 3)
private noncomputable def tc6a89afd679r230:FQ.R:=.ge (.sub (.v 3) (.v 10)) (.k 5)
private noncomputable def tc6a89afd679r231:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def tc6a89afd679r232:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r233:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.v 1) (.mul (3) (.v 10))) (.v 2)) (.v 10)) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r234:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 5)) (.mul (2) (.v 10)))
private noncomputable def tc6a89afd679r235:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 5)) (.mul (2) (.v 4))) (.mul (3) (.v 10)))
private noncomputable def tc6a89afd679r236:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul (3) (.v 9)))
private noncomputable def tc6a89afd679r237:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 12)))
private noncomputable def tc6a89afd679r238:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 7) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 12))) (.v 2))
private noncomputable def tc6a89afd679r239:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 6))
private noncomputable def tc6a89afd679r240:FQ.R:=.lt (.v 12) (.neg (.k 1))
private noncomputable def tc6a89afd679r241:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def tc6a89afd679r242:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul (2) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2)))) (.mul (8) (.v 12)))
private noncomputable def tc6a89afd679r243:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 12))) (.k 4))
private noncomputable def tc6a89afd679r244:FQ.R:=.ge (.v 11) (.k 2)
private noncomputable def tc6a89afd679r245:FQ.R:=.ge (.v 12) (.neg (.k 1))
private noncomputable def tc6a89afd679r246:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 5)) (.mul (2) (.v 9)))
private noncomputable def tc6a89afd679r247:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 5)) (.k 3))
private noncomputable def tc6a89afd679r248:FQ.R:=.le (.k 0) (.add (.sub (.k 5) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 11)))
private noncomputable def tc6a89afd679r249:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 7) (.k 2)) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 12))) (.v 2))
private noncomputable def tc6a89afd679r250:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 2))
private noncomputable def tc6a89afd679r251:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 2))
private noncomputable def tc6a89afd679r252:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul (2) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2)))) (.mul (8) (.v 11)))
private noncomputable def tc6a89afd679r253:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 12)))
private noncomputable def tc6a89afd679r254:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def tc6a89afd679r255:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 7) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tc6a89afd679r256:FQ.R:=.ge (.v 12) (.k 0)
private noncomputable def tc6a89afd679r257:FQ.R:=.lt (.v 8) (.k 0)
private noncomputable def tc6a89afd679r258:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def tc6a89afd679r259:FQ.R:=.ge (.v 11) (.k 0)
private noncomputable def tc6a89afd679r260:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 7) (.k 2)) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 11))) (.v 2))
private noncomputable def tc6a89afd679r261:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 7) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 11))) (.v 2))
private noncomputable def tc6a89afd679r262:FQ.R:=.ge (.v 8) (.k 0)
private noncomputable def tc6a89afd679r263:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 5)) (.mul (3) (.v 9))) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r264:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.v 0)) (.v 1)) (.v 3))
private noncomputable def tc6a89afd679r265:FQ.R:=.ge (.v 12) (.k 1)
private noncomputable def tc6a89afd679r266:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def tc6a89afd679r267:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 5)) (.mul (3) (.v 6)))
private noncomputable def tc6a89afd679r268:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 4)) (.mul (2) (.v 2)))
private noncomputable def tc6a89afd679r269:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.k 1)) (.v 12))
private noncomputable def tc6a89afd679r270:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (2) (.v 4))) (.mul (3) (.v 9))) (.v 1)) (.v 5))
private noncomputable def tc6a89afd679r271:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.k 5)) (.v 12))
private noncomputable def tc6a89afd679r272:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 12)) (.v 2)) (.k 3))
private noncomputable def tc6a89afd679r273:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul (2) (.v 7))) (.v 4)) (.mul (2) (.v 2)))
private noncomputable def tc6a89afd679r274:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 5)) (.v 4)) (.v 7))
private noncomputable def tc6a89afd679r275:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 0)) (.v 1)) (.mul (3) (.v 5))) (.mul (4) (.v 6))) (.v 11)) (.mul (3) (.v 9)))
private noncomputable def tc6a89afd679r276:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 12)) (.v 2)) (.k 1))
private noncomputable def tc6a89afd679r277:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.v 2)) (.v 4)) (.k 4))
private noncomputable def tc6a89afd679r278:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 9)) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r279:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def tc6a89afd679r280:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 6))) (.mul (3) (.v 5))) (.v 12)) (.mul (4) (.v 9))) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r281:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 1) (.mul (3) (.v 9))) (.v 9)) (.mul (2) (.v 11))) (.v 2))
private noncomputable def tc6a89afd679r282:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 0)) (.v 1)) (.mul (3) (.v 5))) (.mul (4) (.v 6))) (.v 12)) (.mul (4) (.v 9))) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r283:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.v 2)) (.v 4)) (.k 0))
private noncomputable def tc6a89afd679r284:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 5)) (.mul (2) (.v 9))) (.k 1))
private noncomputable def tc6a89afd679r285:FQ.R:=.le (.k 0) (.sub (.sub (.mul (2) (.v 9)) (.v 0)) (.v 5))
private noncomputable def tc6a89afd679r286:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 5)) (.mul (2) (.v 4))) (.mul (3) (.v 9)))
private noncomputable def tc6a89afd679r287:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def tc6a89afd679r288:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul (4) (.v 9)))
private noncomputable def tc6a89afd679r289:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul (2) (.v 4))) (.v 11)) (.v 1))
private noncomputable def tc6a89afd679r290:FQ.R:=.lt (.v 3) (.k 41)
private noncomputable def tc6a89afd679r291:FQ.R:=.ge (.v 12) (.k 9)
private noncomputable def tc6a89afd679r292:FQ.R:=.ge (.v 4) (.k 33)
private noncomputable def tc6a89afd679r293:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 4))
private noncomputable def tc6a89afd679r294:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 8) (.k 2)) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 12))) (.v 2))
private noncomputable def tc6a89afd679r295:FQ.R:=.lt (.v 12) (.k 1)
private noncomputable def tc6a89afd679r296:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 8) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 12))) (.v 2))
private noncomputable def tc6a89afd679r297:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul (2) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2)))) (.mul (8) (.v 12)))
private noncomputable def tc6a89afd679r298:FQ.R:=.ge (.v 3) (.k 1)
private noncomputable def tc6a89afd679r299:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul (4) (.v 10)))
private noncomputable def tc6a89afd679r300:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 0) (.v 11)) (.mul (2) (.v 4))) (.mul (2) (.v 3)))
private noncomputable def tc6a89afd679r301:FQ.R:=.lt (.v 12) (.k 0)
private noncomputable def tc6a89afd679r302:FQ.R:=.le (.k 0) (.add (.neg (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 12)))
private noncomputable def tc6a89afd679r303:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.k 1)) (.v 12))
private noncomputable def tc6a89afd679r304:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.v 12) (.v 11)) (.mul (2) (.v 4))) (.v 3)) (.v 1))
private noncomputable def tc6a89afd679r305:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (2) (.v 4))) (.mul (3) (.v 10))) (.v 1)) (.v 5))
private noncomputable def tc6a89afd679r306:FQ.R:=.lt (.sub (.v 1) (.mul (3) (.v 10))) (.k 34)
private noncomputable def tc6a89afd679r307:FQ.R:=.le (.k 0) (.add (.v 9) (.mul (2) (.v 2)))
private noncomputable def tc6a89afd679r308:FQ.R:=.ge (.sub (.v 1) (.mul (3) (.v 10))) (.k 34)
private noncomputable def tc6a89afd679r309:FQ.R:=.ge (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (3) (.v 10))) (.mul (3) (.v 5))) (.v 6)) (.mul (4) (.v 7))) (.k 1)
private noncomputable def tc6a89afd679r310:FQ.R:=.le (.k 0) (.sub (.v 8) (.mul (2) (.v 11)))
private noncomputable def tc6a89afd679r311:FQ.R:=.le (.k 0) (.sub (.mul (2) (.v 11)) (.v 12))
private noncomputable def tc6a89afd679r312:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 12)) (.k 2))
private noncomputable def tc6a89afd679r313:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.v 1)) (.v 11)) (.mul (2) (.v 4)))
private noncomputable def tc6a89afd679r314:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 1) (.mul (2) (.v 4))) (.mul (2) (.v 5))) (.mul (2) (.v 3))) (.v 2))
private noncomputable def tc6a89afd679r315:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.mul (8) (.v 1)) (.mul (8) (.v 4))) (.mul (10) (.v 5))) (.k 4)) (.mul (10) (.v 3))) (.mul (4) (.v 2)))
private noncomputable def tc6a89afd679r316:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 1))) (.mul (2) (.v 2))) (.mul (5) (.v 5))) (.k 2)) (.mul (5) (.v 3)))
private noncomputable def tc6a89afd679r317:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 6))) (.mul (3) (.v 5))) (.v 12)) (.mul (3) (.v 9)))
private noncomputable def tc6a89afd679r318:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 13)))
private noncomputable def tc6a89afd679r319:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 7) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 13))) (.v 2))
private noncomputable def tc6a89afd679r320:FQ.R:=.le (.k 0) (.add (.v 0) (.v 5))
private noncomputable def tc6a89afd679r321:FQ.R:=.lt (.v 13) (.neg (.k 1))
private noncomputable def tc6a89afd679r322:FQ.R:=.le (.k 0) (.add (.sub (.k 5) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 12)))
private noncomputable def tc6a89afd679r323:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 7) (.k 2)) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 13))) (.v 2))
private noncomputable def tc6a89afd679r324:FQ.R:=.ge (.v 6) (.k 1)
private noncomputable def tc6a89afd679r325:FQ.R:=.le (.k 0) (.add (.sub (.k 5) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 13)))
private noncomputable def tc6a89afd679r326:FQ.R:=.lt (.v 13) (.k 0)
private noncomputable def tc6a89afd679r327:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 13)))
private noncomputable def tc6a89afd679r328:FQ.R:=.ge (.v 13) (.k 0)
private noncomputable def tc6a89afd679r329:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.k 1)) (.v 13))
private noncomputable def tc6a89afd679r330:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.v 13) (.v 11)) (.mul (2) (.v 4))) (.v 3)) (.v 1))
private noncomputable def tc6a89afd679r331:FQ.R:=.le (.k 0) (.add (.v 10) (.v 2))
private noncomputable def tc6a89afd679r332:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.k 5)) (.v 13))
private noncomputable def tc6a89afd679r333:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 6))) (.mul (3) (.v 5))) (.v 11)) (.mul (4) (.v 9))) (.mul (2) (.v 12)))
private noncomputable def tc6a89afd679r334:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 1) (.mul (3) (.v 9))) (.v 9)) (.mul (2) (.v 12))) (.v 2))
private noncomputable def tc6a89afd679r335:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 0)) (.v 1)) (.mul (3) (.v 5))) (.mul (4) (.v 6))) (.v 11)) (.mul (4) (.v 9))) (.mul (2) (.v 12)))
private noncomputable def tc6a89afd679r336:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 13)) (.mul (2) (.v 4))) (.mul (3) (.v 9))) (.v 1)) (.v 5))
private noncomputable def tc6a89afd679r337:FQ.R:=.le (.k 0) (.add (.v 7) (.k 1))
private noncomputable def tc6a89afd679r338:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul (2) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2)))) (.mul (8) (.v 13)))
private noncomputable def tc6a89afd679r339:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.v 7) (.k 1)) (.v 11)) (.mul (2) (.v 4))) (.v 3)) (.v 1))
private noncomputable def tc6a89afd679r340:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 0)) (.v 3)) (.mul (4) (.v 6))) (.mul (3) (.v 5))) (.v 12))
private noncomputable def tc6a89afd679r341:FQ.R:=.lt (.v 13) (.k 8)
private noncomputable def tc6a89afd679r342:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 12))))
private noncomputable def tc6a89afd679r343:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2)) (.mul (4) (.v 13)))
private noncomputable def tc6a89afd679r344:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 13))) (.k 4))
private noncomputable def tc6a89afd679r345:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 6))) (.v 3))
private noncomputable def tc6a89afd679r346:FQ.R:=.ge (.v 13) (.k 11)
private noncomputable def tc6a89afd679r347:FQ.R:=.lt (.v 12) (.k 11)
private noncomputable def tc6a89afd679r348:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 12)))
private noncomputable def tc6a89afd679r349:FQ.R:=.ge (.v 12) (.k 12)
private noncomputable def tc6a89afd679r350:FQ.R:=.ge (.v 13) (.k 9)
private noncomputable def tc6a89afd679r351:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (32) (.v 13))))
private noncomputable def tc6a89afd679r352:FQ.R:=.lt (.v 13) (.k 2)
private noncomputable def tc6a89afd679r353:FQ.R:=.ge (.v 7) (.k 0)
private noncomputable def tc6a89afd679r354:FQ.R:=.ge (.v 0) (.k 22)
private noncomputable def tc6a89afd679r355:FQ.R:=.lt (.v 13) (.k 21)
private noncomputable def tc6a89afd679r356:FQ.R:=.ge (.v 3) (.k 85)
private noncomputable def tc6a89afd679r357:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 5))
private noncomputable def tc6a89afd679r358:FQ.R:=.lt (.v 1) (.k 43)
private noncomputable def tc6a89afd679r359:FQ.R:=.ge (.v 13) (.k 21)
private noncomputable def tc6a89afd679r360:FQ.R:=.ge (.v 1) (.k 43)
private noncomputable def tc6a89afd679r361:FQ.R:=.lt (.v 0) (.k 43)
private noncomputable def tc6a89afd679r362:FQ.R:=.ge (.v 0) (.k 43)
private noncomputable def tc6a89afd679r363:FQ.R:=.lt (.v 3) (.k 86)
private noncomputable def tc6a89afd679r364:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 13)))
private noncomputable def tc6a89afd679r365:FQ.R:=.le (.k 0) (.sub (.mul (2) (.v 12)) (.v 10))
private noncomputable def tc6a89afd679r366:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 1) (.mul (3) (.v 10))) (.v 10)) (.mul (2) (.v 12))) (.v 2))
private noncomputable def tc6a89afd679r367:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.k 1)) (.v 13))
private noncomputable def tc6a89afd679r368:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 13)) (.mul (2) (.v 4))) (.mul (3) (.v 10))) (.v 1)) (.v 5))
private noncomputable def tc6a89afd679r369:FQ.R:=.ge (.v 12) (.k 18)
private noncomputable def tc6a89afd679r370:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.sub (.add (.add (.sub (.sub (.add (.sub (.sub (.sub (.add (.mul (359) (.v 2)) (.mul (122) (.v 3))) (.mul (43) (.v 4))) (.mul (68) (.v 5))) (.mul (219) (.v 0))) (.mul (662) (.v 6))) (.mul (160) (.v 7))) (.mul (578) (.v 8))) (.mul (79) (.v 9))) (.mul (140) (.v 10))) (.mul (1003) (.v 11))))
private noncomputable def tc6a89afd679r371:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 7))
private noncomputable def tc6a89afd679r372:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul (4) (.v 11)))
private noncomputable def tc6a89afd679r373:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 2)) (.v 5)) (.mul (4) (.v 8))) (.mul (3) (.v 6))) (.v 7)) (.mul (3) (.v 11)))
private noncomputable def tc6a89afd679r374:FQ.R:=.le (.k 0) (.add (.v 10) (.k 2))
private noncomputable def tc6a89afd679r375:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def tc6a89afd679r376:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def tc6a89afd679r377:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def tc6a89afd679r378:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.k 1)) (.v 13))
private noncomputable def tc6a89afd679r379:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.v 13) (.v 12)) (.mul (2) (.v 0))) (.v 5)) (.v 3))
private noncomputable def tc6a89afd679r380:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul (2) (.v 2)) (.v 5)) (.mul (4) (.v 8))) (.mul (3) (.v 6))) (.v 7))
private noncomputable def tc6a89afd679r381:FQ.R:=.ge (.sub (.add (.v 2) (.v 6)) (.mul (2) (.v 11))) (.k 13)
private noncomputable def tc6a89afd679r382:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def tc6a89afd679r383:FQ.R:=.ge (.v 12) (.k 17)
private noncomputable def tc6a89afd679r384:FQ.R:=.le (.k 0) (.sub (.v 8) (.mul (2) (.v 12)))
private noncomputable def tc6a89afd679r385:FQ.R:=.le (.k 0) (.sub (.mul (2) (.v 12)) (.v 13))
private noncomputable def tc6a89afd679r386:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 13)) (.k 2))
private noncomputable def tc6a89afd679r387:FQ.R:=.lt (.v 13) (.k 6)
private noncomputable def tc6a89afd679r388:FQ.R:=.le (.k 0) (.sub (.mul (4) (.v 12)) (.mul (8) (.v 13)))
private noncomputable def tc6a89afd679r389:FQ.R:=.ge (.v 13) (.k 6)
private noncomputable def tc6a89afd679r390:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 14)))
private noncomputable def tc6a89afd679r391:FQ.R:=.ge (.v 14) (.k 0)
private noncomputable def tc6a89afd679r392:FQ.R:=.le (.k 0) (.sub (.v 9) (.mul (2) (.v 12)))
private noncomputable def tc6a89afd679r393:FQ.R:=.ge (.v 14) (.k 5)
private noncomputable def tc6a89afd679r394:FQ.R:=.lt (.v 13) (.k 11)
private noncomputable def tc6a89afd679r395:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (32) (.v 14))))
private noncomputable def tc6a89afd679r396:FQ.R:=.lt (.v 14) (.k 2)
private noncomputable def tc6a89afd679r397:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def tc6a89afd679r398:FQ.R:=.lt (.v 3) (.k 44)
private noncomputable def tc6a89afd679r399:FQ.R:=.ge (.v 12) (.k 11)
private noncomputable def tc6a89afd679r400:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 13))))
private noncomputable def tc6a89afd679r401:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 7) (.k 2)) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 14))) (.v 2))
private noncomputable def tc6a89afd679r402:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul (2) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2)))) (.mul (8) (.v 14)))
private noncomputable def tc6a89afd679r403:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 14))) (.k 4))
private noncomputable def tc6a89afd679r404:FQ.R:=.lt (.v 13) (.k 12)
private noncomputable def tc6a89afd679r405:FQ.R:=.ge (.v 14) (.k 4)
private noncomputable def tc6a89afd679r406:FQ.R:=.lt (.v 13) (.k 9)
private noncomputable def tc6a89afd679r407:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul (2) (.v 13)))
private noncomputable def tc6a89afd679r408:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 7) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (4) (.v 14))) (.v 2))
private noncomputable def tc6a89afd679r409:FQ.R:=.ge (.v 13) (.k 12)
private noncomputable def tc6a89afd679r410:FQ.R:=.ge (.v 14) (.k 9)
private noncomputable def tc6a89afd679r411:FQ.R:=.lt (.v 4) (.k 33)
private noncomputable def tc6a89afd679r412:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul (32) (.v 14)))
private noncomputable def tc6a89afd679r413:FQ.R:=.ge (.v 14) (.k 2)
private noncomputable def tc6a89afd679r414:FQ.R:=.lt (.v 0) (.k 21)
private noncomputable def tc6a89afd679r415:FQ.R:=.ge (.v 0) (.k 21)
private noncomputable def tc6a89afd679r416:FQ.R:=.ge (.v 13) (.k 13)
private noncomputable def tc6a89afd679r417:FQ.R:=.lt (.v 4) (.k 34)
private noncomputable def tc6a89afd679r418:FQ.R:=.lt (.v 3) (.k 85)
private noncomputable def tc6a89afd679r419:FQ.R:=.lt (.v 14) (.k 3)
private noncomputable def tc6a89afd679r420:FQ.R:=.ge (.v 3) (.k 86)
private noncomputable def tc6a89afd679r421:FQ.R:=.ge (.v 14) (.k 3)
private noncomputable def tc6a89afd679r422:FQ.R:=.le (.k 0) (.add (.sub (.v 10) (.v 9)) (.k 8))
private noncomputable def tc6a89afd679r423:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 7) (.v 13)) (.v 4)) (.mul (8) (.v 14)))
private noncomputable def tc6a89afd679r424:FQ.R:=.lt (.sub (.v 14) (.mul (4) (.v 1))) (.neg (.k 4))
private noncomputable def tc6a89afd679r425:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul (2) (.v 13)))
private noncomputable def tc6a89afd679r426:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.k 1)) (.v 14))
private noncomputable def tc6a89afd679r427:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.v 14) (.v 12)) (.mul (2) (.v 0))) (.v 5)) (.v 3))
private noncomputable def tc6a89afd679r428:FQ.R:=.ge (.v 13) (.k 1)
private noncomputable def tc6a89afd679r429:FQ.R:=.ge (.sub (.add (.v 2) (.v 6)) (.mul (2) (.v 11))) (.k 12)
private noncomputable def tc6a89afd679r430:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 2)) (.v 3)) (.mul (3) (.v 6))) (.mul (4) (.v 8))) (.v 7)) (.mul (3) (.v 11)))
private noncomputable def tc6a89afd679r431:FQ.R:=.lt (.sub (.add (.v 2) (.v 6)) (.mul (2) (.v 11))) (.k 13)
private noncomputable def tc6a89afd679r432:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.v 4)) (.mul (8) (.v 14)))
private noncomputable def tc6a89afd679r433:FQ.R:=.ge (.sub (.v 14) (.mul (4) (.v 1))) (.neg (.k 4))
private noncomputable def tc6a89afd679r434:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.sub (.mul (2) (.v 2)) (.v 5)) (.mul (4) (.v 8))) (.mul (3) (.v 6))) (.v 7)) (.mul (4) (.v 11))) (.mul (2) (.v 12)))
private noncomputable def tc6a89afd679r435:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.mul (2) (.v 12))) (.k 1))
private noncomputable def tc6a89afd679r436:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.sub (.mul (3) (.v 2)) (.v 3)) (.mul (3) (.v 6))) (.mul (4) (.v 8))) (.v 7)) (.mul (4) (.v 11))) (.mul (2) (.v 12)))
private noncomputable def tc6a89afd679r437:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 10) (.mul (2) (.v 9))) (.v 0)) (.mul (2) (.v 4)))
private noncomputable def tc6a89afd679r438:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul (2) (.v 13)) (.mul (2) (.v 0))) (.mul (3) (.v 11))) (.v 3)) (.v 6))
private noncomputable def tc6a89afd679r439:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul (2) (.v 9)) (.k 2)) (.mul (2) (.v 0))) (.v 3)) (.v 6)) (.mul (3) (.v 11)))
private noncomputable def tc6a89afd679r440:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 1) (.v 13)) (.v 4)) (.mul (8) (.v 14)))
private noncomputable def tc6a89afd679r441:FQ.R:=.lt (.sub (.v 14) (.mul (4) (.v 1))) (.k 0)
private noncomputable def tc6a89afd679r442:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.v 6)) (.mul (3) (.v 11))) (.k 6))
private noncomputable def tc6a89afd679r443:FQ.R:=.ge (.sub (.v 14) (.mul (4) (.v 1))) (.k 0)
private noncomputable def tc6a89afd679r444:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (32) (.v 15))))
private noncomputable def tc6a89afd679r445:FQ.R:=.lt (.v 12) (.k 12)
private noncomputable def tc6a89afd679r446:FQ.R:=.lt (.v 15) (.k 2)
private noncomputable def tc6a89afd679r447:FQ.R:=.ge (.v 3) (.k 44)
private noncomputable def tc6a89afd679r448:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 4)) (.mul (2) (.v 13))))
private noncomputable def tc6a89afd679r449:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 14)) (.mul (2) (.v 15)))
private noncomputable def tc6a89afd679r450:FQ.R:=.lt (.sub (.v 15) (.mul (16) (.v 1))) (.neg (.k 13))
private noncomputable def tc6a89afd679r451:FQ.R:=.lt (.v 13) (.k 18)
private noncomputable def tc6a89afd679r452:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.add (.add (.sub (.v 0) (.v 1)) (.v 3)) (.v 2))) (.mul (8) (.v 15)))
private noncomputable def tc6a89afd679r453:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul (32) (.v 16))))
private noncomputable def tc6a89afd679r454:FQ.R:=.ge (.v 15) (.k 4)
private noncomputable def tc6a89afd679r455:FQ.R:=.ge (.v 5) (.k 1)
private noncomputable def tc6a89afd679r456:FQ.R:=.lt (.v 16) (.k 2)
@[reducible] private noncomputable def tc6a89afd679c0:List FQ.C:=[⟨[tc6a89afd679r0,tc6a89afd679r1],[1,1]⟩,⟨[tc6a89afd679r0,tc6a89afd679r2],[1,1]⟩,⟨[tc6a89afd679r2,tc6a89afd679r0],[1,1]⟩]
private theorem tc6a89afd679k0:FQ.allOk 1 tc6a89afd679c0=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c1:List FQ.C:=[⟨[tc6a89afd679r3,tc6a89afd679r4,tc6a89afd679r5],[1,1,32]⟩,⟨[tc6a89afd679r6,tc6a89afd679r7,tc6a89afd679r8],[1,1,32]⟩,⟨[tc6a89afd679r9,tc6a89afd679r10,tc6a89afd679r11],[1,1,1]⟩,⟨[tc6a89afd679r12,tc6a89afd679r13,tc6a89afd679r14],[1,4,8]⟩,⟨[tc6a89afd679r15,tc6a89afd679r0,tc6a89afd679r11],[1,1,2]⟩]
private theorem tc6a89afd679k1:FQ.allOk 2 tc6a89afd679c1=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c2:List FQ.C:=[⟨[tc6a89afd679r16,tc6a89afd679r17,tc6a89afd679r18,tc6a89afd679r19],[1,1,1,2]⟩,⟨[tc6a89afd679r16,tc6a89afd679r18,tc6a89afd679r20,tc6a89afd679r21],[1,1,1,2]⟩]
private theorem tc6a89afd679k2:FQ.allOk 3 tc6a89afd679c2=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c3:List FQ.C:=[⟨[tc6a89afd679r9,tc6a89afd679r22,tc6a89afd679r23,tc6a89afd679r24,tc6a89afd679r25],[3,1,1,1,2]⟩,⟨[tc6a89afd679r26,tc6a89afd679r27,tc6a89afd679r28,tc6a89afd679r29],[1,1,1,2]⟩]
private theorem tc6a89afd679k3:FQ.allOk 4 tc6a89afd679c3=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c4:List FQ.C:=[⟨[tc6a89afd679r9,tc6a89afd679r30,tc6a89afd679r31,tc6a89afd679r32,tc6a89afd679r33,tc6a89afd679r34],[1,4,1,1,2,3]⟩,⟨[tc6a89afd679r9,tc6a89afd679r22,tc6a89afd679r35,tc6a89afd679r23,tc6a89afd679r36,tc6a89afd679r37],[3,1,1,1,1,2]⟩]
private theorem tc6a89afd679k4:FQ.allOk 5 tc6a89afd679c4=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c5:List FQ.C:=[⟨[tc6a89afd679r16,tc6a89afd679r38,tc6a89afd679r39,tc6a89afd679r30,tc6a89afd679r40,tc6a89afd679r41],[1,2,1,1,16,2]⟩,⟨[tc6a89afd679r42,tc6a89afd679r43,tc6a89afd679r44,tc6a89afd679r45],[1,1,8,4]⟩,⟨[tc6a89afd679r46,tc6a89afd679r47,tc6a89afd679r48,tc6a89afd679r49],[1,1,4,8]⟩,⟨[tc6a89afd679r16,tc6a89afd679r50,tc6a89afd679r51,tc6a89afd679r52,tc6a89afd679r53,tc6a89afd679r54],[1,1,1,1,2,4]⟩,⟨[tc6a89afd679r46,tc6a89afd679r47,tc6a89afd679r55,tc6a89afd679r56],[1,1,4,8]⟩,⟨[tc6a89afd679r9,tc6a89afd679r30,tc6a89afd679r57,tc6a89afd679r58,tc6a89afd679r59],[1,4,1,1,3]⟩,⟨[tc6a89afd679r26,tc6a89afd679r60,tc6a89afd679r61,tc6a89afd679r62,tc6a89afd679r63,tc6a89afd679r64],[1,1,1,1,8,1]⟩]
private theorem tc6a89afd679k5:FQ.allOk 6 tc6a89afd679c5=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c6:List FQ.C:=[⟨[tc6a89afd679r65,tc6a89afd679r66,tc6a89afd679r67,tc6a89afd679r68,tc6a89afd679r13],[2,1,2,1,2]⟩,⟨[tc6a89afd679r9,tc6a89afd679r69,tc6a89afd679r70,tc6a89afd679r35,tc6a89afd679r71,tc6a89afd679r72,tc6a89afd679r73],[1,1,4,1,1,2,2]⟩,⟨[tc6a89afd679r0,tc6a89afd679r74,tc6a89afd679r75,tc6a89afd679r76,tc6a89afd679r77],[1,1,1,1,1]⟩,⟨[tc6a89afd679r9,tc6a89afd679r78,tc6a89afd679r60,tc6a89afd679r79,tc6a89afd679r80,tc6a89afd679r81,tc6a89afd679r82,tc6a89afd679r83],[1,1,4,1,1,3,1,2]⟩]
private theorem tc6a89afd679k6:FQ.allOk 7 tc6a89afd679c6=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c7:List FQ.C:=[⟨[tc6a89afd679r9,tc6a89afd679r22,tc6a89afd679r84,tc6a89afd679r85,tc6a89afd679r86,tc6a89afd679r68,tc6a89afd679r87,tc6a89afd679r88],[1,1,1,1,2,8,1,2]⟩,⟨[tc6a89afd679r9,tc6a89afd679r89,tc6a89afd679r90,tc6a89afd679r86,tc6a89afd679r91,tc6a89afd679r92,tc6a89afd679r93,tc6a89afd679r94],[2,1,6,8,1,1,1,1]⟩,⟨[tc6a89afd679r95,tc6a89afd679r70,tc6a89afd679r96,tc6a89afd679r97,tc6a89afd679r98,tc6a89afd679r99,tc6a89afd679r100,tc6a89afd679r101,tc6a89afd679r102],[1,1,4,1,1,3,1,3,2]⟩]
private theorem tc6a89afd679k7:FQ.allOk 8 tc6a89afd679c7=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c8:List FQ.C:=[⟨[tc6a89afd679r9,tc6a89afd679r103,tc6a89afd679r96,tc6a89afd679r104,tc6a89afd679r105,tc6a89afd679r106,tc6a89afd679r107,tc6a89afd679r108],[1,3,4,1,1,1,1,2]⟩,⟨[tc6a89afd679r9,tc6a89afd679r22,tc6a89afd679r96,tc6a89afd679r109,tc6a89afd679r110,tc6a89afd679r111,tc6a89afd679r112,tc6a89afd679r23,tc6a89afd679r113,tc6a89afd679r114],[5,9,5,6,5,5,1,7,18,192]⟩,⟨[tc6a89afd679r9,tc6a89afd679r22,tc6a89afd679r96,tc6a89afd679r109,tc6a89afd679r110,tc6a89afd679r111,tc6a89afd679r112,tc6a89afd679r23,tc6a89afd679r115,tc6a89afd679r114],[5,9,5,6,5,5,1,7,18,192]⟩,⟨[tc6a89afd679r9,tc6a89afd679r78,tc6a89afd679r116,tc6a89afd679r117,tc6a89afd679r99,tc6a89afd679r118,tc6a89afd679r119,tc6a89afd679r120,tc6a89afd679r121,tc6a89afd679r122],[1,2,1,1,8,1,2,3,3,2]⟩]
private theorem tc6a89afd679k8:FQ.allOk 9 tc6a89afd679c8=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c9:List FQ.C:=[⟨[tc6a89afd679r95,tc6a89afd679r70,tc6a89afd679r123,tc6a89afd679r124,tc6a89afd679r125,tc6a89afd679r126,tc6a89afd679r127,tc6a89afd679r45,tc6a89afd679r128,tc6a89afd679r129],[2,2,1,6,2,4,8,1,14,6]⟩,⟨[tc6a89afd679r9,tc6a89afd679r78,tc6a89afd679r116,tc6a89afd679r130,tc6a89afd679r131,tc6a89afd679r118,tc6a89afd679r132,tc6a89afd679r133,tc6a89afd679r134,tc6a89afd679r135,tc6a89afd679r87],[6,1,2,4,4,2,2,3,3,4,12]⟩]
private theorem tc6a89afd679k9:FQ.allOk 10 tc6a89afd679c9=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c10:List FQ.C:=[⟨[tc6a89afd679r9,tc6a89afd679r22,tc6a89afd679r96,tc6a89afd679r136,tc6a89afd679r137,tc6a89afd679r138,tc6a89afd679r139,tc6a89afd679r140,tc6a89afd679r23,tc6a89afd679r141,tc6a89afd679r113,tc6a89afd679r142],[3,5,1,2,7,6,3,3,3,1,10,16]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r146,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r149,tc6a89afd679r150,tc6a89afd679r60,tc6a89afd679r151],[1,143,173,13,484,140,219,43,79,92,43,114]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r146,tc6a89afd679r147,tc6a89afd679r153,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r149,tc6a89afd679r154,tc6a89afd679r60],[3,678,53,427,1728,420,26,657,359,237,230,129]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r156,tc6a89afd679r157,tc6a89afd679r158,tc6a89afd679r159,tc6a89afd679r160,tc6a89afd679r23],[2,237,358,38,276,233,11,13,233,75,205,483]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r156,tc6a89afd679r99,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r161,tc6a89afd679r162,tc6a89afd679r163,tc6a89afd679r164],[3,63,642,366,2382,420,129,13,657,1767,175]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r165,tc6a89afd679r166,tc6a89afd679r167,tc6a89afd679r168,tc6a89afd679r169,tc6a89afd679r170,tc6a89afd679r161],[15,315,291,1007,1089,3555,78,2919,2100,5385,13]⟩,⟨[tc6a89afd679r26,tc6a89afd679r166,tc6a89afd679r70,tc6a89afd679r171,tc6a89afd679r172,tc6a89afd679r96,tc6a89afd679r173,tc6a89afd679r174,tc6a89afd679r175,tc6a89afd679r176],[-2,1,4,1,1,1,1,2,16,3]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r153,tc6a89afd679r165,tc6a89afd679r166,tc6a89afd679r169,tc6a89afd679r177,tc6a89afd679r161,tc6a89afd679r178],[3,89,53,191,26,223,711,420,589,13,1077]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r155,tc6a89afd679r179,tc6a89afd679r180,tc6a89afd679r159,tc6a89afd679r169,tc6a89afd679r158,tc6a89afd679r161,tc6a89afd679r181,tc6a89afd679r77],[6,1278,93,1993,420,1100,161,679,1993,867,1954,841]⟩,⟨[tc6a89afd679r143,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r182,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r165,tc6a89afd679r158,tc6a89afd679r159,tc6a89afd679r169,tc6a89afd679r23,tc6a89afd679r161],[3,896,768,1758,3258,705,339,705,372,48,33,13]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r165,tc6a89afd679r60,tc6a89afd679r159,tc6a89afd679r183,tc6a89afd679r158,tc6a89afd679r161],[21,1854,2900,150,1902,1563,519,903,2940,1518,1563,91]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r165,tc6a89afd679r158,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r183,tc6a89afd679r161],[21,1854,2900,150,1902,1563,519,1563,2940,903,1518,91]⟩]
private theorem tc6a89afd679k10:FQ.allOk 11 tc6a89afd679c10=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c11:List FQ.C:=[⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r155,tc6a89afd679r189,tc6a89afd679r190,tc6a89afd679r191,tc6a89afd679r23,tc6a89afd679r192],[2,23,37,38,2,10,30,23,9,26,13,20,1]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r193,tc6a89afd679r194,tc6a89afd679r195,tc6a89afd679r196,tc6a89afd679r197,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r99,tc6a89afd679r199],[2,150,320,190,718,36,122,43,237,438,136,1156,82]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r193,tc6a89afd679r194,tc6a89afd679r195,tc6a89afd679r196,tc6a89afd679r197,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r99,tc6a89afd679r11,tc6a89afd679r200],[2,286,320,190,718,36,122,43,237,438,1156,54,136]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r194,tc6a89afd679r146,tc6a89afd679r201,tc6a89afd679r196,tc6a89afd679r197,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r99,tc6a89afd679r11],[2,150,320,718,570,72,86,43,237,438,136,1156,108]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r194,tc6a89afd679r146,tc6a89afd679r195,tc6a89afd679r196,tc6a89afd679r197,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r202,tc6a89afd679r203],[2,286,320,718,570,36,122,43,237,438,244,136,1156]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r146,tc6a89afd679r196,tc6a89afd679r197,tc6a89afd679r147,tc6a89afd679r153,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r204,tc6a89afd679r23],[3,678,53,427,1728,14,7,413,26,657,589,223,115]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r193,tc6a89afd679r194,tc6a89afd679r99,tc6a89afd679r195,tc6a89afd679r196,tc6a89afd679r197,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r202],[2,286,320,190,718,1156,36,122,43,237,438,54,136]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r182,tc6a89afd679r146,tc6a89afd679r205,tc6a89afd679r195,tc6a89afd679r147,tc6a89afd679r206,tc6a89afd679r35,tc6a89afd679r166,tc6a89afd679r207],[2,439,31,289,13,1165,799,158,280,397,438,397,2564]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r208,tc6a89afd679r146,tc6a89afd679r209,tc6a89afd679r165,tc6a89afd679r167,tc6a89afd679r160,tc6a89afd679r23,tc6a89afd679r210],[5,683,97,340,578,2906,395,363,26,700,1037,1156]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r145,tc6a89afd679r211,tc6a89afd679r212,tc6a89afd679r213,tc6a89afd679r182,tc6a89afd679r86,tc6a89afd679r157,tc6a89afd679r214,tc6a89afd679r170,tc6a89afd679r160],[2,470,205,136,108,633,734,944,13,389,158,280]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r215,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r146,tc6a89afd679r156,tc6a89afd679r209,tc6a89afd679r99,tc6a89afd679r157,tc6a89afd679r160],[1,21,135,29,25,54,870,43,79,478,323,140]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r146,tc6a89afd679r209,tc6a89afd679r148,tc6a89afd679r167,tc6a89afd679r214,tc6a89afd679r160,tc6a89afd679r23],[5,683,97,340,703,2906,395,578,26,363,700,1615]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r165,tc6a89afd679r60,tc6a89afd679r159,tc6a89afd679r217,tc6a89afd679r218,tc6a89afd679r158,tc6a89afd679r161],[21,1854,2900,150,1902,1563,519,903,2940,3036,1518,1563,91]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r99,tc6a89afd679r165,tc6a89afd679r60,tc6a89afd679r159,tc6a89afd679r217,tc6a89afd679r218,tc6a89afd679r219,tc6a89afd679r161],[6,126,106,382,52,446,258,840,1314,657,521,26]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r220,tc6a89afd679r99,tc6a89afd679r156,tc6a89afd679r159,tc6a89afd679r169,tc6a89afd679r217,tc6a89afd679r218,tc6a89afd679r221,tc6a89afd679r222],[2,42,320,26,1156,136,237,43,216,108,265,854]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r165,tc6a89afd679r166,tc6a89afd679r167,tc6a89afd679r169,tc6a89afd679r218,tc6a89afd679r223,tc6a89afd679r224,tc6a89afd679r161],[15,315,291,1007,1089,3555,78,2100,2919,5385,5838,13]⟩,⟨[tc6a89afd679r143,tc6a89afd679r152,tc6a89afd679r225,tc6a89afd679r194,tc6a89afd679r153,tc6a89afd679r156,tc6a89afd679r209,tc6a89afd679r157,tc6a89afd679r180,tc6a89afd679r168,tc6a89afd679r169,tc6a89afd679r226],[2,320,1198,121,1156,136,718,733,9,588,280,2396]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r165,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r217,tc6a89afd679r218,tc6a89afd679r158,tc6a89afd679r161],[21,1854,2900,150,1902,1563,519,2940,903,3036,1518,1563,91]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r208,tc6a89afd679r146,tc6a89afd679r153,tc6a89afd679r165,tc6a89afd679r180,tc6a89afd679r169,tc6a89afd679r227,tc6a89afd679r228],[3,678,53,204,589,1728,26,223,1300,420,1077,1178]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r86,tc6a89afd679r165,tc6a89afd679r180,tc6a89afd679r169,tc6a89afd679r217,tc6a89afd679r218,tc6a89afd679r229,tc6a89afd679r230],[2,55,25,180,24,115,474,280,718,359,13,44]⟩,⟨[tc6a89afd679r143,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r153,tc6a89afd679r165,tc6a89afd679r180,tc6a89afd679r231,tc6a89afd679r169,tc6a89afd679r217,tc6a89afd679r218,tc6a89afd679r177,tc6a89afd679r161],[6,106,382,52,446,1422,178,840,2154,1077,101,26]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r208,tc6a89afd679r146,tc6a89afd679r165,tc6a89afd679r167,tc6a89afd679r180,tc6a89afd679r169,tc6a89afd679r223,tc6a89afd679r210],[5,1078,97,340,973,2906,363,26,2158,700,1795,1946]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r232,tc6a89afd679r233,tc6a89afd679r194,tc6a89afd679r165,tc6a89afd679r166,tc6a89afd679r167,tc6a89afd679r170,tc6a89afd679r169],[8,1717,163,544,1549,1549,13,573,347,52,2872,1120]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r165,tc6a89afd679r158,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r217,tc6a89afd679r218,tc6a89afd679r161],[21,1854,2900,150,1902,1563,519,1563,2940,903,3036,1518,91]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r232,tc6a89afd679r233,tc6a89afd679r209,tc6a89afd679r165,tc6a89afd679r166,tc6a89afd679r167,tc6a89afd679r170,tc6a89afd679r169],[15,3221,291,1020,2906,2906,13,1089,649,78,5372,2100]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r220,tc6a89afd679r145,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r155,tc6a89afd679r156,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r158],[5,586,65,108,908,908,742,506,83,21,194,215,589]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r99,tc6a89afd679r166,tc6a89afd679r214,tc6a89afd679r168,tc6a89afd679r169,tc6a89afd679r170,tc6a89afd679r161],[3,63,53,191,414,26,711,223,589,420,1077,13]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r99,tc6a89afd679r209,tc6a89afd679r180,tc6a89afd679r214,tc6a89afd679r168,tc6a89afd679r169,tc6a89afd679r183],[3,63,53,204,427,26,13,711,223,44,420,532]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r180,tc6a89afd679r209,tc6a89afd679r167,tc6a89afd679r214,tc6a89afd679r168,tc6a89afd679r169,tc6a89afd679r183],[15,315,291,1020,2109,3555,13,78,1089,220,2100,2686]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r233,tc6a89afd679r209,tc6a89afd679r166,tc6a89afd679r167,tc6a89afd679r214,tc6a89afd679r170,tc6a89afd679r169],[15,3221,291,1020,5015,2906,13,649,78,1089,5372,2100]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r234,tc6a89afd679r144,tc6a89afd679r195,tc6a89afd679r196,tc6a89afd679r197,tc6a89afd679r147,tc6a89afd679r155,tc6a89afd679r153,tc6a89afd679r235,tc6a89afd679r161],[6,1962,552,1338,382,108,366,129,711,150,1836,732,26]⟩]
private theorem tc6a89afd679k11:FQ.allOk 12 tc6a89afd679c11=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c12:List FQ.C:=[⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r237,tc6a89afd679r238,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r206,tc6a89afd679r35,tc6a89afd679r239,tc6a89afd679r166,tc6a89afd679r240],[3,142,31,44,44,147,39,15,45,67,96,49,39,432]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r208,tc6a89afd679r241,tc6a89afd679r238,tc6a89afd679r242,tc6a89afd679r243,tc6a89afd679r35,tc6a89afd679r166,tc6a89afd679r200,tc6a89afd679r244,tc6a89afd679r245,tc6a89afd679r73],[1,75,62,75,13,5,15,32,1,44,124,152,75]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r246,tc6a89afd679r236,tc6a89afd679r247,tc6a89afd679r248,tc6a89afd679r238,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r35,tc6a89afd679r207,tc6a89afd679r73],[2,62,21,36,67,12,9,17,4,6,30,64,96,150]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r246,tc6a89afd679r236,tc6a89afd679r250,tc6a89afd679r248,tc6a89afd679r238,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r35,tc6a89afd679r207,tc6a89afd679r73],[2,62,88,36,134,12,9,17,4,6,30,64,96,150]⟩,⟨[tc6a89afd679r184,tc6a89afd679r236,tc6a89afd679r251,tc6a89afd679r252,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r254,tc6a89afd679r255,tc6a89afd679r256,tc6a89afd679r257,tc6a89afd679r258,tc6a89afd679r199,tc6a89afd679r259],[2,50,132,41,30,64,150,150,26,240,31,62,146,328]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r251,tc6a89afd679r241,tc6a89afd679r260,tc6a89afd679r252,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r254,tc6a89afd679r255,tc6a89afd679r256,tc6a89afd679r1],[1,51,3,15,66,10,5,15,32,24,75,3,120,20]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r251,tc6a89afd679r241,tc6a89afd679r247,tc6a89afd679r261,tc6a89afd679r260,tc6a89afd679r252,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r254,tc6a89afd679r256],[2,62,6,30,132,46,3,23,10,30,64,42,150,240]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r241,tc6a89afd679r247,tc6a89afd679r260,tc6a89afd679r252,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r202,tc6a89afd679r239,tc6a89afd679r23,tc6a89afd679r256,tc6a89afd679r257],[2,254,150,46,26,13,30,64,78,42,150,24,240,3]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r251,tc6a89afd679r186,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r255,tc6a89afd679r192,tc6a89afd679r256,tc6a89afd679r262,tc6a89afd679r258],[4,14,47,53,100,75,60,128,61,52,22,480,20,110]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r251,tc6a89afd679r241,tc6a89afd679r260,tc6a89afd679r252,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r254,tc6a89afd679r255,tc6a89afd679r256,tc6a89afd679r262,tc6a89afd679r1],[2,96,36,150,14,7,30,64,54,150,12,240,3,34]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r241,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r202,tc6a89afd679r239,tc6a89afd679r255,tc6a89afd679r23,tc6a89afd679r256,tc6a89afd679r262],[1,115,5,5,60,15,32,52,29,55,13,25,120,5]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r263,tc6a89afd679r254,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r202,tc6a89afd679r255,tc6a89afd679r23,tc6a89afd679r256,tc6a89afd679r262,tc6a89afd679r226],[1,65,15,10,75,15,32,37,34,13,25,120,5,20]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r251,tc6a89afd679r241,tc6a89afd679r205,tc6a89afd679r187,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r254,tc6a89afd679r264,tc6a89afd679r256,tc6a89afd679r1,tc6a89afd679r226],[1,74,18,75,7,5,15,32,1,75,13,120,43,28]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r246,tc6a89afd679r236,tc6a89afd679r254,tc6a89afd679r260,tc6a89afd679r252,tc6a89afd679r253,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r202,tc6a89afd679r264,tc6a89afd679r23,tc6a89afd679r256],[3,147,78,23,225,30,15,45,96,85,54,9,45,360]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r251,tc6a89afd679r186,tc6a89afd679r242,tc6a89afd679r243,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r239,tc6a89afd679r264,tc6a89afd679r23,tc6a89afd679r265],[1,54,12,13,19,13,5,15,32,5,23,13,16,100]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r266,tc6a89afd679r186,tc6a89afd679r155,tc6a89afd679r179,tc6a89afd679r166,tc6a89afd679r267,tc6a89afd679r268,tc6a89afd679r269,tc6a89afd679r270,tc6a89afd679r271,tc6a89afd679r272,tc6a89afd679r192],[5,8,66,57,5,27,54,49,25,65,147,75,154,57]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r266,tc6a89afd679r186,tc6a89afd679r239,tc6a89afd679r155,tc6a89afd679r179,tc6a89afd679r166,tc6a89afd679r273,tc6a89afd679r269,tc6a89afd679r270,tc6a89afd679r271,tc6a89afd679r272,tc6a89afd679r192],[3,44,69,44,49,3,26,82,15,69,98,45,82,44]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r155,tc6a89afd679r274,tc6a89afd679r275,tc6a89afd679r267,tc6a89afd679r268,tc6a89afd679r269,tc6a89afd679r270,tc6a89afd679r276,tc6a89afd679r277,tc6a89afd679r192],[5,8,5,57,5,54,27,49,25,11,93,175,75,25]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r251,tc6a89afd679r278,tc6a89afd679r279,tc6a89afd679r280,tc6a89afd679r281,tc6a89afd679r155,tc6a89afd679r274,tc6a89afd679r267,tc6a89afd679r282,tc6a89afd679r23,tc6a89afd679r268,tc6a89afd679r283],[5,90,14,11,57,30,68,5,65,49,27,93,25,75]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r266,tc6a89afd679r186,tc6a89afd679r284,tc6a89afd679r155,tc6a89afd679r254,tc6a89afd679r156,tc6a89afd679r273,tc6a89afd679r269,tc6a89afd679r270,tc6a89afd679r276,tc6a89afd679r277,tc6a89afd679r192],[1,12,64,1,41,1,71,5,5,23,19,15,15,1]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r266,tc6a89afd679r186,tc6a89afd679r155,tc6a89afd679r180,tc6a89afd679r179,tc6a89afd679r267,tc6a89afd679r273,tc6a89afd679r269,tc6a89afd679r270,tc6a89afd679r276,tc6a89afd679r277,tc6a89afd679r192],[5,8,66,57,5,104,27,49,25,115,147,179,75,57]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r251,tc6a89afd679r263,tc6a89afd679r279,tc6a89afd679r280,tc6a89afd679r281,tc6a89afd679r285,tc6a89afd679r155,tc6a89afd679r274,tc6a89afd679r157,tc6a89afd679r282,tc6a89afd679r268,tc6a89afd679r283],[12,216,22,38,225,72,263,320,12,156,135,153,60,180]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r246,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r238,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r188,tc6a89afd679r155,tc6a89afd679r190,tc6a89afd679r286,tc6a89afd679r192],[12,84,6,161,225,18,138,60,180,192,153,135,64]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r246,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r238,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r188,tc6a89afd679r155,tc6a89afd679r239,tc6a89afd679r287],[6,358,156,10,36,36,9,69,30,90,76,306,134]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r238,tc6a89afd679r242,tc6a89afd679r243,tc6a89afd679r254,tc6a89afd679r289,tc6a89afd679r23,tc6a89afd679r290,tc6a89afd679r291,tc6a89afd679r292],[4,300,173,75,52,20,60,300,248,244,424,608,368]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r232,tc6a89afd679r233,tc6a89afd679r194,tc6a89afd679r293,tc6a89afd679r237,tc6a89afd679r201,tc6a89afd679r294,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r99,tc6a89afd679r295],[3,225,480,149,149,1281,13,130,163,74,420,657,1734,816]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r213,tc6a89afd679r233,tc6a89afd679r201,tc6a89afd679r296,tc6a89afd679r297,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r99,tc6a89afd679r265],[12,2582,238,1682,2006,324,726,222,361,1319,2628,78,208,3776]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r212,tc6a89afd679r213,tc6a89afd679r194,tc6a89afd679r180,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r99],[2,273,197,123,108,231,472,303,158,79,201,438,13,664]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r233,tc6a89afd679r194,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r99,tc6a89afd679r298,tc6a89afd679r295],[1,100,122,38,117,79,326,79,18,122,219,426,13,172]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r213,tc6a89afd679r233,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r147,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r99,tc6a89afd679r265],[12,2582,238,1682,1170,1421,909,948,946,734,2628,78,208,3776]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r186,tc6a89afd679r299,tc6a89afd679r234,tc6a89afd679r144,tc6a89afd679r237,tc6a89afd679r296,tc6a89afd679r147,tc6a89afd679r300,tc6a89afd679r35,tc6a89afd679r301],[4,481,62,13,384,371,578,804,316,560,397,82,1952]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r234,tc6a89afd679r193,tc6a89afd679r215,tc6a89afd679r213,tc6a89afd679r99,tc6a89afd679r296,tc6a89afd679r297,tc6a89afd679r302,tc6a89afd679r206,tc6a89afd679r35,tc6a89afd679r301],[3,225,480,1145,13,136,136,1734,237,420,1307,13,657,920]⟩]
private theorem tc6a89afd679k12:FQ.allOk 13 tc6a89afd679c12=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c13:List FQ.C:=[⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r251,tc6a89afd679r215,tc6a89afd679r145,tc6a89afd679r211,tc6a89afd679r213,tc6a89afd679r182,tc6a89afd679r86,tc6a89afd679r296,tc6a89afd679r297,tc6a89afd679r35,tc6a89afd679r256],[3,705,13,149,801,1281,1430,2711,3390,237,420,657,4308]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r156,tc6a89afd679r157,tc6a89afd679r159,tc6a89afd679r160,tc6a89afd679r23,tc6a89afd679r303,tc6a89afd679r304],[2,237,233,358,38,276,233,11,13,75,205,483,233,233]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r212,tc6a89afd679r213,tc6a89afd679r194,tc6a89afd679r156,tc6a89afd679r209,tc6a89afd679r99,tc6a89afd679r160,tc6a89afd679r23,tc6a89afd679r303,tc6a89afd679r305],[3,100,480,37,37,1281,204,13,1734,420,932,224,112]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r215,tc6a89afd679r216,tc6a89afd679r213,tc6a89afd679r99,tc6a89afd679r156,tc6a89afd679r209,tc6a89afd679r160,tc6a89afd679r23,tc6a89afd679r303,tc6a89afd679r305],[3,100,480,1281,1244,37,1734,204,13,420,932,224,112]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r156,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r303,tc6a89afd679r304,tc6a89afd679r306],[12,192,39,2589,2584,664,3400,2628,860,1680,516,2628,2628,2024]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r165,tc6a89afd679r307,tc6a89afd679r60,tc6a89afd679r159,tc6a89afd679r303,tc6a89afd679r304,tc6a89afd679r308],[12,1506,39,1275,2130,226,1648,16,1314,3144,366,1314,1314,166]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r299,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r156,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r303,tc6a89afd679r304,tc6a89afd679r163,tc6a89afd679r309],[4,502,13,425,20,328,438,50,122,172,438,438,166,660]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r165,tc6a89afd679r166,tc6a89afd679r167,tc6a89afd679r169,tc6a89afd679r310,tc6a89afd679r305,tc6a89afd679r311,tc6a89afd679r312,tc6a89afd679r161],[15,315,291,1007,1089,3555,78,2100,5385,2919,5385,453,13]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r144,tc6a89afd679r232,tc6a89afd679r99,tc6a89afd679r165,tc6a89afd679r180,tc6a89afd679r169,tc6a89afd679r303,tc6a89afd679r305,tc6a89afd679r177,tc6a89afd679r210],[6,126,106,408,78,52,446,1422,840,2154,1077,101,156]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r208,tc6a89afd679r153,tc6a89afd679r179,tc6a89afd679r180,tc6a89afd679r169,tc6a89afd679r303,tc6a89afd679r305,tc6a89afd679r177,tc6a89afd679r309,tc6a89afd679r228],[6,204,106,26,52,446,1448,840,2154,1077,75,854,52]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r208,tc6a89afd679r194,tc6a89afd679r99,tc6a89afd679r156,tc6a89afd679r180,tc6a89afd679r169,tc6a89afd679r303,tc6a89afd679r305,tc6a89afd679r223,tc6a89afd679r210],[3,76,480,13,1281,1734,204,724,420,298,149,779,26]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r155,tc6a89afd679r165,tc6a89afd679r60,tc6a89afd679r159,tc6a89afd679r303,tc6a89afd679r304,tc6a89afd679r183,tc6a89afd679r161],[21,1854,1563,2900,150,1902,1563,519,903,2940,1563,1563,1518,91]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r220,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r99,tc6a89afd679r166,tc6a89afd679r214,tc6a89afd679r169,tc6a89afd679r305,tc6a89afd679r223,tc6a89afd679r312],[3,63,53,39,204,427,26,711,223,420,589,1077,1178]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r296,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r198,tc6a89afd679r155,tc6a89afd679r313,tc6a89afd679r161],[12,1419,1401,2144,234,216,732,258,1680,1422,63,174,1401,10]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r296,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r314,tc6a89afd679r155,tc6a89afd679r189,tc6a89afd679r313],[32,3804,3716,5744,624,613,1915,651,4480,3829,74,390,114,3716]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r296,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r315,tc6a89afd679r155,tc6a89afd679r189,tc6a89afd679r313],[80,9510,9290,14360,1560,1514,4806,1646,11200,9554,37,938,174,9290]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r296,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r86,tc6a89afd679r302,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r316,tc6a89afd679r161],[18,2118,2112,3202,351,345,1077,2520,2520,4308,198,2112,21,29]⟩]
private theorem tc6a89afd679k13:FQ.allOk 13 tc6a89afd679c13=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c14:List FQ.C:=[⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r318,tc6a89afd679r319,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r300,tc6a89afd679r96,tc6a89afd679r166,tc6a89afd679r320,tc6a89afd679r321],[16,202,219,75,300,300,592,208,80,240,294,76,16,98,1536]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r241,tc6a89afd679r322,tc6a89afd679r319,tc6a89afd679r323,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r35,tc6a89afd679r150,tc6a89afd679r166,tc6a89afd679r301,tc6a89afd679r324],[10,114,212,212,114,240,65,65,50,150,320,196,140,1920,98]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r322,tc6a89afd679r319,tc6a89afd679r323,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r35,tc6a89afd679r239,tc6a89afd679r154,tc6a89afd679r166,tc6a89afd679r301],[6,284,62,88,88,216,39,39,30,90,192,98,134,156,1728]⟩,⟨[tc6a89afd679r184,tc6a89afd679r246,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r237,tc6a89afd679r325,tc6a89afd679r238,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r35,tc6a89afd679r239,tc6a89afd679r166,tc6a89afd679r320,tc6a89afd679r326,tc6a89afd679r298],[10,111,176,176,130,240,130,50,150,320,46,10,157,1920,356]⟩,⟨[tc6a89afd679r184,tc6a89afd679r185,tc6a89afd679r251,tc6a89afd679r186,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r327,tc6a89afd679r35,tc6a89afd679r255,tc6a89afd679r328,tc6a89afd679r258,tc6a89afd679r11],[2,50,32,50,18,9,50,1,30,64,8,240,62,54]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r241,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r327,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r202,tc6a89afd679r239,tc6a89afd679r255,tc6a89afd679r23,tc6a89afd679r328],[1,80,10,10,45,10,5,15,32,42,14,35,3,15,120]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r254,tc6a89afd679r247,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r327,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r23,tc6a89afd679r328,tc6a89afd679r257],[2,62,43,7,7,122,32,26,13,30,64,35,24,240,3]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r250,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r327,tc6a89afd679r188,tc6a89afd679r243,tc6a89afd679r35,tc6a89afd679r239,tc6a89afd679r23,tc6a89afd679r328],[3,142,98,44,44,201,39,15,26,10,9,96,49,17,208]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r246,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r251,tc6a89afd679r186,tc6a89afd679r238,tc6a89afd679r242,tc6a89afd679r327,tc6a89afd679r35,tc6a89afd679r264,tc6a89afd679r328,tc6a89afd679r258,tc6a89afd679r256],[8,87,63,8,150,286,150,3,40,120,256,101,960,161,332]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r247,tc6a89afd679r237,tc6a89afd679r187,tc6a89afd679r327,tc6a89afd679r35,tc6a89afd679r254,tc6a89afd679r264,tc6a89afd679r23,tc6a89afd679r328,tc6a89afd679r295],[2,62,43,7,7,67,9,10,30,64,122,26,41,240,36]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r250,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r187,tc6a89afd679r327,tc6a89afd679r35,tc6a89afd679r254,tc6a89afd679r264,tc6a89afd679r23,tc6a89afd679r328],[3,93,98,44,44,201,20,10,5,45,96,49,19,55,360]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r241,tc6a89afd679r249,tc6a89afd679r242,tc6a89afd679r187,tc6a89afd679r327,tc6a89afd679r35,tc6a89afd679r148,tc6a89afd679r239,tc6a89afd679r264,tc6a89afd679r23,tc6a89afd679r328],[3,142,44,44,93,20,10,5,45,96,98,49,19,55,360]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r155,tc6a89afd679r156,tc6a89afd679r23,tc6a89afd679r329,tc6a89afd679r330,tc6a89afd679r331,tc6a89afd679r332],[20,228,335,57,424,424,196,100,144,88,368,260,392,168,132]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r333,tc6a89afd679r334,tc6a89afd679r155,tc6a89afd679r274,tc6a89afd679r275,tc6a89afd679r267,tc6a89afd679r335,tc6a89afd679r23,tc6a89afd679r273,tc6a89afd679r329,tc6a89afd679r336,tc6a89afd679r283],[5,58,57,30,50,5,79,7,49,20,25,25,36,18,75]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r186,tc6a89afd679r333,tc6a89afd679r334,tc6a89afd679r285,tc6a89afd679r155,tc6a89afd679r274,tc6a89afd679r157,tc6a89afd679r335,tc6a89afd679r273,tc6a89afd679r329,tc6a89afd679r336,tc6a89afd679r283],[16,137,71,300,25,229,207,16,350,11,204,80,18,9,240]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r188,tc6a89afd679r155,tc6a89afd679r189,tc6a89afd679r190,tc6a89afd679r313],[2,36,9,38,38,6,20,10,2,30,10,22,17,9]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r155,tc6a89afd679r189,tc6a89afd679r190,tc6a89afd679r339,tc6a89afd679r23],[4,72,18,76,76,34,17,4,3,60,20,44,34,18,6]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r340,tc6a89afd679r341],[20,228,17,375,424,148,112,12,196,88,300,144,392,424,352]⟩,⟨[tc6a89afd679r184,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r342,tc6a89afd679r343,tc6a89afd679r337,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r344,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r345,tc6a89afd679r23,tc6a89afd679r346,tc6a89afd679r347],[4,49,75,476,52,52,20,900,60,120,124,300,668,608,952]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r348,tc6a89afd679r319,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r344,tc6a89afd679r155,tc6a89afd679r254,tc6a89afd679r289,tc6a89afd679r349,tc6a89afd679r290,tc6a89afd679r350,tc6a89afd679r257],[8,600,150,346,33,71,111,120,44,600,150,692,502,1216,71]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r348,tc6a89afd679r186,tc6a89afd679r241,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r351,tc6a89afd679r180,tc6a89afd679r239,tc6a89afd679r352,tc6a89afd679r349,tc6a89afd679r353,tc6a89afd679r354],[1,108,6,24,6,57,5,15,32,14,51,1024,48,13,26]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r323,tc6a89afd679r188,tc6a89afd679r344,tc6a89afd679r180,tc6a89afd679r289,tc6a89afd679r290,tc6a89afd679r350,tc6a89afd679r262,tc6a89afd679r292],[16,300,317,75,300,300,208,24,216,40,392,196,32,80,272]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r318,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r289,tc6a89afd679r340,tc6a89afd679r355,tc6a89afd679r356],[3,18,48,11,69,18,33,6,51,15,45,48,58,96,27]⟩,⟨[tc6a89afd679r184,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r188,tc6a89afd679r344,tc6a89afd679r357,tc6a89afd679r289,tc6a89afd679r345,tc6a89afd679r340,tc6a89afd679r358,tc6a89afd679r356],[3,48,11,57,39,15,255,36,9,9,48,63,46,102,54]⟩,⟨[tc6a89afd679r184,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r188,tc6a89afd679r344,tc6a89afd679r289,tc6a89afd679r340,tc6a89afd679r359,tc6a89afd679r360,tc6a89afd679r361],[3,48,11,75,39,15,75,27,18,48,64,36,33,45]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r188,tc6a89afd679r289,tc6a89afd679r360,tc6a89afd679r362,tc6a89afd679r363,tc6a89afd679r73],[3,192,48,11,11,9,30,15,45,48,24,92,55,181]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r188,tc6a89afd679r289,tc6a89afd679r345,tc6a89afd679r340,tc6a89afd679r324,tc6a89afd679r356],[3,42,48,11,57,9,30,15,45,48,12,46,51,3]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r234,tc6a89afd679r193,tc6a89afd679r232,tc6a89afd679r233,tc6a89afd679r99,tc6a89afd679r296,tc6a89afd679r294,tc6a89afd679r147,tc6a89afd679r364,tc6a89afd679r206,tc6a89afd679r35,tc6a89afd679r326],[6,450,960,2562,96,202,202,3468,237,237,840,460,26,1314,3680]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r208,tc6a89afd679r365,tc6a89afd679r366,tc6a89afd679r194,tc6a89afd679r99,tc6a89afd679r156,tc6a89afd679r160,tc6a89afd679r23,tc6a89afd679r367,tc6a89afd679r368,tc6a89afd679r210],[6,213,960,26,61,61,2562,3468,408,840,1851,474,237,52]⟩,⟨[tc6a89afd679r143,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r348,tc6a89afd679r145,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r156,tc6a89afd679r231,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r367,tc6a89afd679r330,tc6a89afd679r369,tc6a89afd679r163],[6,657,1016,26,56,596,657,49,753,183,232,657,657,52,171]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r145,tc6a89afd679r371,tc6a89afd679r372,tc6a89afd679r373,tc6a89afd679r374,tc6a89afd679r375,tc6a89afd679r376,tc6a89afd679r377,tc6a89afd679r378,tc6a89afd679r379,tc6a89afd679r380,tc6a89afd679r381,tc6a89afd679r8],[183,3,300,168,237,299,420,129,486,129,237,237,13,582,5856]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r348,tc6a89afd679r145,tc6a89afd679r147,tc6a89afd679r155,tc6a89afd679r156,tc6a89afd679r382,tc6a89afd679r159,tc6a89afd679r23,tc6a89afd679r367,tc6a89afd679r330,tc6a89afd679r383],[15,1797,1728,2711,65,311,1557,171,37,2174,543,580,1728,1728,130]⟩]
private theorem tc6a89afd679k14:FQ.allOk 14 tc6a89afd679c14=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c15:List FQ.C:=[⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r152,tc6a89afd679r220,tc6a89afd679r211,tc6a89afd679r216,tc6a89afd679r99,tc6a89afd679r166,tc6a89afd679r214,tc6a89afd679r169,tc6a89afd679r384,tc6a89afd679r368,tc6a89afd679r385,tc6a89afd679r386],[3,63,53,39,204,427,26,711,223,420,1077,589,1077,101]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r201,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r364,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r387],[20,2344,65,2291,3632,432,804,776,388,2968,2412,84,332,2356,672]⟩,⟨[tc6a89afd679r143,tc6a89afd679r106,tc6a89afd679r299,tc6a89afd679r144,tc6a89afd679r145,tc6a89afd679r201,tc6a89afd679r294,tc6a89afd679r297,tc6a89afd679r86,tc6a89afd679r147,tc6a89afd679r388,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r316,tc6a89afd679r389],[70,8256,8194,12478,1278,2606,2924,1549,9452,8251,174,538,8194,130,1392]⟩]
private theorem tc6a89afd679k15:FQ.allOk 14 tc6a89afd679c15=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c16:List FQ.C:=[⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r186,tc6a89afd679r333,tc6a89afd679r247,tc6a89afd679r319,tc6a89afd679r323,tc6a89afd679r390,tc6a89afd679r344,tc6a89afd679r35,tc6a89afd679r198,tc6a89afd679r254,tc6a89afd679r391,tc6a89afd679r262,tc6a89afd679r295],[4,124,84,12,12,118,1,51,10,50,128,22,252,80,20,24]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r263,tc6a89afd679r279,tc6a89afd679r280,tc6a89afd679r250,tc6a89afd679r323,tc6a89afd679r390,tc6a89afd679r344,tc6a89afd679r35,tc6a89afd679r254,tc6a89afd679r255,tc6a89afd679r391,tc6a89afd679r262,tc6a89afd679r226],[2,62,54,34,18,18,186,25,5,25,64,78,1,40,10,104]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r236,tc6a89afd679r185,tc6a89afd679r392,tc6a89afd679r186,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r390,tc6a89afd679r344,tc6a89afd679r35,tc6a89afd679r239,tc6a89afd679r23,tc6a89afd679r391,tc6a89afd679r262,tc6a89afd679r265],[3,142,98,44,201,44,39,10,26,19,96,49,17,208,5,402]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r318,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r390,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r393,tc6a89afd679r394],[20,228,335,57,424,424,276,148,112,196,100,300,144,392,2400,1552]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r185,tc6a89afd679r348,tc6a89afd679r186,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r344,tc6a89afd679r395,tc6a89afd679r345,tc6a89afd679r396,tc6a89afd679r397,tc6a89afd679r398,tc6a89afd679r346,tc6a89afd679r399],[8,304,73,196,73,62,42,40,120,256,77,8192,381,56,632,392]⟩,⟨[tc6a89afd679r184,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r400,tc6a89afd679r279,tc6a89afd679r401,tc6a89afd679r402,tc6a89afd679r145,tc6a89afd679r188,tc6a89afd679r403,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r316,tc6a89afd679r23,tc6a89afd679r404,tc6a89afd679r128],[5,155,95,107,95,65,25,5,60,15,78,155,18,56,214,530]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r318,tc6a89afd679r319,tc6a89afd679r323,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r390,tc6a89afd679r155,tc6a89afd679r289,tc6a89afd679r405,tc6a89afd679r406],[20,228,335,57,424,424,276,74,186,196,100,300,144,392,2400,1552]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r407,tc6a89afd679r279,tc6a89afd679r408,tc6a89afd679r401,tc6a89afd679r403,tc6a89afd679r254,tc6a89afd679r289,tc6a89afd679r409,tc6a89afd679r290,tc6a89afd679r410,tc6a89afd679r262,tc6a89afd679r411],[11,492,123,111,337,111,87,56,165,381,123,674,274,784,55,106]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r407,tc6a89afd679r279,tc6a89afd679r402,tc6a89afd679r403,tc6a89afd679r289,tc6a89afd679r23,tc6a89afd679r409,tc6a89afd679r290,tc6a89afd679r410,tc6a89afd679r257,tc6a89afd679r353,tc6a89afd679r73],[6,384,96,22,232,22,47,90,96,12,464,294,736,17,78,362]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r279,tc6a89afd679r338,tc6a89afd679r344,tc6a89afd679r412,tc6a89afd679r239,tc6a89afd679r289,tc6a89afd679r23,tc6a89afd679r340,tc6a89afd679r413,tc6a89afd679r290,tc6a89afd679r350,tc6a89afd679r353],[4,418,121,75,26,20,60,264,196,196,140,26,8448,294,400,52]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r407,tc6a89afd679r279,tc6a89afd679r401,tc6a89afd679r403,tc6a89afd679r180,tc6a89afd679r239,tc6a89afd679r289,tc6a89afd679r409,tc6a89afd679r410,tc6a89afd679r262,tc6a89afd679r411],[4,96,19,21,72,64,72,52,60,68,12,40,128,32,20,48]⟩,⟨[tc6a89afd679r184,tc6a89afd679r186,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r188,tc6a89afd679r344,tc6a89afd679r412,tc6a89afd679r357,tc6a89afd679r239,tc6a89afd679r289,tc6a89afd679r340,tc6a89afd679r414,tc6a89afd679r413],[1,24,25,30,13,5,57,12,3,16,3,12,24,5,22,512]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r318,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r187,tc6a89afd679r390,tc6a89afd679r289,tc6a89afd679r340,tc6a89afd679r405,tc6a89afd679r32,tc6a89afd679r415,tc6a89afd679r406],[12,225,192,44,225,252,132,24,60,180,192,181,1440,57,102,1104]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r407,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r408,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r289,tc6a89afd679r166,tc6a89afd679r32,tc6a89afd679r410,tc6a89afd679r416,tc6a89afd679r417],[16,300,75,300,317,300,200,8,80,240,75,141,121,32,634,362]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r188,tc6a89afd679r412,tc6a89afd679r289,tc6a89afd679r413,tc6a89afd679r418],[2,36,39,9,38,38,6,20,10,2,30,32,48,1024,22]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r188,tc6a89afd679r395,tc6a89afd679r289,tc6a89afd679r360,tc6a89afd679r419,tc6a89afd679r420],[2,36,9,38,38,6,20,10,2,30,46,9,39,1472,17]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r186,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r145,tc6a89afd679r187,tc6a89afd679r188,tc6a89afd679r412,tc6a89afd679r289,tc6a89afd679r316,tc6a89afd679r421],[18,214,263,81,342,342,98,136,68,18,22,270,24,344,22,768]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r145,tc6a89afd679r372,tc6a89afd679r373,tc6a89afd679r86,tc6a89afd679r137,tc6a89afd679r374,tc6a89afd679r375,tc6a89afd679r422,tc6a89afd679r377,tc6a89afd679r378,tc6a89afd679r379,tc6a89afd679r423,tc6a89afd679r380,tc6a89afd679r424],[-249,15,1758,1767,2659,324,2226,1767,63,333,396,1518,1767,249,65,1992]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r145,tc6a89afd679r371,tc6a89afd679r372,tc6a89afd679r373,tc6a89afd679r425,tc6a89afd679r374,tc6a89afd679r375,tc6a89afd679r376,tc6a89afd679r377,tc6a89afd679r426,tc6a89afd679r427,tc6a89afd679r428,tc6a89afd679r8,tc6a89afd679r429],[61,1,100,56,79,104,13,140,43,162,43,79,79,26,1952,194]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r145,tc6a89afd679r372,tc6a89afd679r373,tc6a89afd679r425,tc6a89afd679r86,tc6a89afd679r137,tc6a89afd679r430,tc6a89afd679r422,tc6a89afd679r377,tc6a89afd679r426,tc6a89afd679r427,tc6a89afd679r431,tc6a89afd679r428,tc6a89afd679r5],[-219,1,16,219,287,13,224,958,97,140,43,219,219,506,26,7008]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r145,tc6a89afd679r372,tc6a89afd679r373,tc6a89afd679r86,tc6a89afd679r137,tc6a89afd679r375,tc6a89afd679r422,tc6a89afd679r377,tc6a89afd679r378,tc6a89afd679r379,tc6a89afd679r432,tc6a89afd679r380,tc6a89afd679r433,tc6a89afd679r5],[-249,15,1758,1767,2659,324,2226,63,2100,2163,3285,1767,1518,65,12144,56544]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r145,tc6a89afd679r371,tc6a89afd679r186,tc6a89afd679r434,tc6a89afd679r435,tc6a89afd679r376,tc6a89afd679r96,tc6a89afd679r436,tc6a89afd679r437,tc6a89afd679r438,tc6a89afd679r439,tc6a89afd679r440,tc6a89afd679r441],[-202,6,126,106,78,408,854,52,1624,446,840,101,1077,202,1616]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r145,tc6a89afd679r371,tc6a89afd679r186,tc6a89afd679r434,tc6a89afd679r435,tc6a89afd679r376,tc6a89afd679r35,tc6a89afd679r436,tc6a89afd679r437,tc6a89afd679r378,tc6a89afd679r442,tc6a89afd679r432,tc6a89afd679r443],[1077,3,63,53,39,204,427,26,366,223,420,1077,589,1077,8616]⟩]
private theorem tc6a89afd679k16:FQ.allOk 15 tc6a89afd679c16=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c17:List FQ.C:=[⟨[tc6a89afd679r184,tc6a89afd679r185,tc6a89afd679r342,tc6a89afd679r186,tc6a89afd679r319,tc6a89afd679r323,tc6a89afd679r338,tc6a89afd679r390,tc6a89afd679r344,tc6a89afd679r444,tc6a89afd679r345,tc6a89afd679r316,tc6a89afd679r445,tc6a89afd679r393,tc6a89afd679r446,tc6a89afd679r397,tc6a89afd679r447],[24,295,20,295,17,295,120,322,38,1376,155,152,40,2576,44032,915,744]⟩,⟨[tc6a89afd679r184,tc6a89afd679r106,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r407,tc6a89afd679r279,tc6a89afd679r337,tc6a89afd679r187,tc6a89afd679r390,tc6a89afd679r188,tc6a89afd679r444,tc6a89afd679r239,tc6a89afd679r289,tc6a89afd679r166,tc6a89afd679r409,tc6a89afd679r393,tc6a89afd679r446],[15,493,93,251,335,251,195,75,68,157,294,121,93,117,670,544,9408]⟩,⟨[tc6a89afd679r26,tc6a89afd679r370,tc6a89afd679r371,tc6a89afd679r279,tc6a89afd679r372,tc6a89afd679r448,tc6a89afd679r374,tc6a89afd679r375,tc6a89afd679r376,tc6a89afd679r377,tc6a89afd679r426,tc6a89afd679r449,tc6a89afd679r427,tc6a89afd679r380,tc6a89afd679r450,tc6a89afd679r451,tc6a89afd679r429],[-244,4,380,301,259,644,560,572,1272,816,316,244,560,260,488,1288,1488]⟩]
private theorem tc6a89afd679k17:FQ.allOk 16 tc6a89afd679c17=true:=by decide +kernel
@[reducible] private noncomputable def tc6a89afd679c18:List FQ.C:=[⟨[tc6a89afd679r184,tc6a89afd679r288,tc6a89afd679r317,tc6a89afd679r407,tc6a89afd679r279,tc6a89afd679r401,tc6a89afd679r402,tc6a89afd679r452,tc6a89afd679r188,tc6a89afd679r403,tc6a89afd679r453,tc6a89afd679r357,tc6a89afd679r239,tc6a89afd679r289,tc6a89afd679r454,tc6a89afd679r409,tc6a89afd679r455,tc6a89afd679r456],[15,93,251,335,251,195,75,68,112,45,294,312,121,93,544,670,805,9408]⟩]
private theorem tc6a89afd679k18:FQ.allOk 17 tc6a89afd679c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y zh : ℤ}
theorem cost4round71 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (site:g=0 → i+v>0 → e=0)
 (zr:Z5.Round71 false (e+u) (zh+(e+u)))
 (sn:u=0 → 0<n → 0<g → Z5.Round71 false (e+n) (zh+e)) :
 75*c ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.Round71] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h23 : 0 ≤ -c ∨ 0 ≤ k+i-3 ∨ 0 ≤ c-2 := by clear * - ck;omega
  have h25 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 ≤ (k-r+w+e)-8*((k-r+w+e)/8) ∧ 0 ≤ 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 ≤ zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h34 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by clear * - shift;omega
  have h36 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h37 : 0 ≤ r+i-w := by clear * - wi;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h41 : 0 ≤ D+k-r+w ∨ 0 ≤ D-k+r-w := by clear * - zl;omega
  have h42 : 0 ≤ -v ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-k-2*w ∨ 0 ≤ 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases lt_or_ge ((k-r+w+e)/8) (0) with hh0|hh0
  ·rcases lt_or_ge w (1) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (2) with hh2|hh2
    ·rcases h34 with h34|h34
     ·exact False.elim (FQ.f8 tc6a89afd679k7 0 h10 h16.2 h26.2 h34 h36.1 hh0 hh1 hh2)
     ·exact False.elim (FQ.f6 tc6a89afd679k5 0 h16.2 h26.2 h34 h5 hh0 hh2)
    ·rcases lt_or_ge ((k-r+w+e)/4) (-1) with hh3|hh3
     ·rcases h34 with h34|h34
      ·exact False.elim (FQ.f14 tc6a89afd679k14 0 bad h0 h10 h12 h15 h2 h25.2 h28.1 h30 h32 h34 h36.1 h5 h8 hh3)
      ·exact False.elim (FQ.f13 tc6a89afd679k12 0 bad h0 h14 h15 h2 h25.2 h28.1 h30 h32 h34 h36.2 h4 h5 hh3)
     ·rcases lt_or_ge v (1) with hh4|hh4
      ·rcases h23 with h23|h23|h23
       ·exact False.elim (FQ.f13 tc6a89afd679k12 1 bad h0 h16.1 h23 h28.1 h29 h33 h36.2 h5 hh1 hh2 hh3 hh4)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 2 bad h0 h13 h14 h23 h26.2 h28.1 h28.2 h29 h30 h32 h36.2 hh0 hh4)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 3 bad h0 h13 h14 h23 h26.2 h28.1 h28.2 h29 h30 h32 h36.2 hh0 hh4)
      ·rcases h42 with h42|h42|h42
       ·exact False.elim (FQ.f1 tc6a89afd679k0 0 h42 hh4)
       ·rcases h22 with h22|h22
        ·exact False.elim (FQ.f14 tc6a89afd679k14 1 bad h0 h15 h2 h22 h26.2 h28.1 h28.2 h30 h32 h36.2 h42.1 h5 hh0 hh4)
        ·exact False.elim (FQ.f1 tc6a89afd679k0 0 h22 hh4)
       ·exact False.elim (FQ.f14 tc6a89afd679k14 2 bad h0 h14 h15 h2 h26.2 h28.1 h28.2 h30 h32 h36.2 h4 h42 h5 hh0)
   ·exact False.elim (FQ.f14 tc6a89afd679k14 3 bad h13 h15 h2 h25.2 h26.2 h28.1 h30 h32 h36.2 h4 h5 h8 hh0 hh1)
  ·rcases h41 with h41|h41
   ·rcases lt_or_ge y (0) with hh2|hh2
    ·rcases h23 with h23|h23|h23
     ·rcases h39 with h39|h39
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge r (1) with hh6|hh6
        ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh7|hh7
         ·exact False.elim (FQ.f6 tc6a89afd679k5 1 h25.2 h26.1 hh0 hh7)
         ·exact False.elim (FQ.f13 tc6a89afd679k12 4 bad h14 h17 h29 h31 h36.2 h37 h39 h41 hh0 hh2 hh5 hh6 hh7)
        ·exact False.elim (FQ.f14 tc6a89afd679k14 4 bad h15 h17 h2 h28.2 h29 h3 h30 h31 h36.2 h41 hh0 hh5 hh6)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 5 bad h0 h14 h17 h23 h28.2 h29 h31 h36.2 h37 h39 h41 hh0 hh5)
      ·exact False.elim (FQ.f14 tc6a89afd679k14 5 bad h0 h15 h2 h23 h28.2 h29 h31 h36.2 h39.1 h39.2 h4 h41 h6 hh0)
     ·rcases h22 with h22|h22
      ·rcases h39 with h39|h39
       ·exact False.elim (FQ.f13 tc6a89afd679k12 6 bad h0 h14 h17 h22 h23 h28.1 h28.2 h29 h31 h36.2 h37 h39 hh0)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 7 bad h0 h22 h23 h28.2 h29 h31 h36.2 h39.1 h39.2 h4 h6 hh0 hh2)
      ·exact False.elim (FQ.f14 tc6a89afd679k14 6 bad h0 h14 h15 h2 h22 h23 h28.2 h29 h31 h36.2 h37 h6 hh0 hh2)
     ·exact False.elim (FQ.f14 tc6a89afd679k14 7 bad h0 h14 h15 h2 h23 h28.2 h29 h31 h32 h33 h36.2 h4 h6 hh0)
    ·rcases lt_or_ge (c/2) (1) with hh3|hh3
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·exact False.elim (FQ.f13 tc6a89afd679k12 8 bad h0 h14 h15 h17 h2 h31 h36.2 h37 h41 h9 hh0 hh2 hh5)
      ·rcases h39 with h39|h39
       ·rcases h23 with h23|h23|h23
        ·exact False.elim (FQ.f13 tc6a89afd679k12 9 bad h0 h17 h23 h28.2 h29 h31 h36.2 h37 h39 h41 hh0 hh2 hh5)
        ·exact False.elim (FQ.f15 tc6a89afd679k16 0 bad h0 h14 h2 h21 h23 h28.1 h28.2 h31 h33 h36.2 h37 h39 hh0 hh2 hh3)
        ·exact False.elim (FQ.f15 tc6a89afd679k16 1 bad h0 h14 h19 h2 h21 h23 h28.2 h31 h33 h36.2 h39 h41 hh0 hh2 hh3)
       ·rcases h22 with h22|h22
        ·exact False.elim (FQ.f13 tc6a89afd679k12 10 bad h0 h15 h2 h22 h31 h36.2 h39.1 h39.2 h4 h41 h6 hh0 hh2)
        ·exact False.elim (FQ.f13 tc6a89afd679k12 11 bad h0 h14 h19 h22 h31 h36.2 h39.1 h39.2 h41 h6 hh0 hh2 hh3)
     ·exact False.elim (FQ.f15 tc6a89afd679k16 2 bad h0 h14 h15 h18.1 h2 h28.2 h29 h31 h33 h36.2 h4 h6 hh0 hh2 hh3)
   ·rcases lt_or_ge k (1) with hh2|hh2
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
     ·exact False.elim (FQ.f6 tc6a89afd679k5 1 h25.2 h26.1 hh0 hh4)
     ·exact False.elim (FQ.f14 tc6a89afd679k14 8 bad h0 h13 h14 h15 h17 h2 h28.1 h29 h31 h36.2 h41 hh0 hh2 hh4)
    ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh4|hh4
     ·rcases h39 with h39|h39
      ·rcases h23 with h23|h23|h23
       ·exact False.elim (FQ.f13 tc6a89afd679k12 12 bad h0 h17 h23 h25.2 h30 h31 h36.2 h37 h39 h41 hh0 hh2 hh4)
       ·exact False.elim (FQ.f14 tc6a89afd679k14 9 bad h0 h14 h15 h2 h23 h25.2 h30 h31 h36.2 h39 h41 h6 hh0 hh4)
       ·exact False.elim (FQ.f14 tc6a89afd679k14 10 bad h0 h14 h15 h2 h23 h28.2 h29 h30 h31 h36.2 h39 h41 h6 hh0)
      ·rcases h22 with h22|h22
       ·exact False.elim (FQ.f14 tc6a89afd679k14 11 bad h0 h15 h2 h22 h28.2 h29 h30 h31 h36.2 h39.1 h4 h41 h6 hh0)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 13 bad h0 h13 h14 h22 h28.2 h29 h31 h36.2 h39.1 h39.2 h41 h6 hh0)
     ·exact False.elim (FQ.f13 tc6a89afd679k12 14 bad h0 h14 h15 h17 h2 h29 h33 h36.2 h37 h4 h41 h6 hh4)
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
     75*c ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.Round71] at sn
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases hp:a+2*g≤w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ c := by clear * - cn;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h42 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h45 : 0 ≤ e-i := by clear * - no ge;omega
  have h46 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h47 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h49 : 0 ≤ 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h57 : 0 ≤ 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h60 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h62 : 0 ≤ D+1-n := by clear * - near;omega
  have h65 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h74 : 0 ≤ zh+e := by clear * - zr un en eu;omega
  have h75 : 0 ≤ zh+5-n := by clear * - sn;omega
  have h76 : 0 ≤ g-n-e-1 ∨ 0 ≤ zh+e-g+0 := by clear * - sn gd;omega
  have h77 : 0 ≤ g-n-e-3 ∨ 0 ≤ zh+e-g+4 := by clear * - sn gd;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases h65 with h65|h65
  ·exact False.elim (FQ.f14 tc6a89afd679k14 12 bad h0 h10 h12 h15 h2 h3 h36 h42 h46.2 h6 h62 h65 h74 h75)
  ·rcases h26 with h26|h26
   ·rcases h77 with h77|h77
    ·rcases h60 with h60|h60
     ·exact False.elim (FQ.f13 tc6a89afd679k12 15 bad h0 h11 h2 h42 h46.1 h5 h51 h60 h62 h65 h75 h77 h9)
     ·exact False.elim (FQ.f13 tc6a89afd679k12 16 bad h0 h11 h2 h4 h42 h46.1 h5 h60 h62 h65 h75 h77 h9)
    ·rcases h60 with h60|h60
     ·rcases h76 with h76|h76
      ·exact False.elim (FQ.f13 tc6a89afd679k12 17 bad h0 h15 h2 h42 h47 h49 h51 h60 h62 h65 h76 h77 h9)
      ·exact False.elim (FQ.f13 tc6a89afd679k12 18 bad h0 h17 h18.2 h2 h21 h24 h42 h47 h51 h57 h6 h60 h76)
     ·rcases h76 with h76|h76
      ·rcases h44 with h44|h44
       ·exact False.elim (FQ.f13 tc6a89afd679k12 19 bad h0 h11 h2 h26 h42 h44 h46.2 h60 h62 h65 h76 h77 h9)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 20 bad h0 h11 h2 h42 h44 h46.1 h51 h60 h62 h65 h76 h77 h9)
      ·exact False.elim (FQ.f14 tc6a89afd679k14 13 bad h0 h2 h21 h24 h42 h47 h49 h51 h57 h6 h60 h62 h65 h76)
   ·rcases h76 with h76|h76
    ·exact False.elim (FQ.f9 tc6a89afd679k8 0 h2 h26 h3 h45 h49 h5 h65 h76)
    ·rcases h60 with h60|h60
     ·exact False.elim (FQ.f13 tc6a89afd679k12 21 bad h0 h17 h19 h2 h21 h24 h26 h42 h47 h50 h57 h60 h76)
     ·exact False.elim (FQ.f14 tc6a89afd679k14 14 bad h0 h15 h2 h21 h24 h26 h42 h47 h50 h57 h60 h62 h65 h76)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h36 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h40 : 0 ≤ r-g := by clear * - gr;omega
  have h41 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  have h46 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ D+1-a-2*g+w+r ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases h41 with h41|h41
  ·rcases h46 with h46|h46|h46|h46
   ·exact False.elim (FQ.f13 tc6a89afd679k12 22 bad h0 h13 h15 h2 h28.1 h28.2 h29 h32 h36 h41 h46 h9)
   ·exact False.elim (FQ.f14 tc6a89afd679k14 15 bad h0 h12 h15 h2 h27 h28.2 h29 h3 h32 h36 h40 h41 h46)
   ·exact False.elim (FQ.f14 tc6a89afd679k14 16 bad h0 h12 h15 h2 h28.2 h29 h3 h30 h32 h36 h40 h41 h46 h6)
   ·exact False.elim (FQ.f12 tc6a89afd679k11 0 bad h0 h15 h2 h3 h30 h32 h36 h40 h41 h46 h6 h9)
  ·exact False.elim (FQ.f13 tc6a89afd679k12 23 bad h0 h13 h14 h15 h2 h28.1 h28.2 h29 h32 h36 h4 h41)
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h22 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h25 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 ≤ (k-r+w+e)-8*((k-r+w+e)/8) ∧ 0 ≤ 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 ≤ zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h36 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h37 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h38 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h39 : 0 ≤ e-i := by clear * - no ge;omega
  have h40 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h42 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases lt_or_ge ((k-r+w+e)/4) (8) with hh0|hh0
  ·exact False.elim (FQ.f14 tc6a89afd679k14 17 bad h0 h10 h12 h2 h27 h28.2 h29 h3 h30 h32 h36 h40.1 h9 hh0)
  ·rcases lt_or_ge ((k-r+w+e)/8) (4) with hh1|hh1
   ·exact False.elim (FQ.f6 tc6a89afd679k5 2 h25.1 h26.2 hh0 hh1)
   ·rcases lt_or_ge ((r-e)/2) (12) with hh2|hh2
    ·rcases lt_or_ge ((k-r+w+e)/8) (5) with hh3|hh3
     ·exact False.elim (FQ.f11 tc6a89afd679k10 0 h10 h16.2 h2 h26.2 h3 h36 h4 h40.1 h6 h9 hh2 hh3)
     ·rcases lt_or_ge g (34) with hh4|hh4
      ·rcases lt_or_ge (g/32) (2) with hh5|hh5
       ·rcases lt_or_ge c (1) with hh6|hh6
        ·rcases lt_or_ge w (44) with hh7|hh7
         ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh8|hh8
          ·exact False.elim (FQ.f15 tc6a89afd679k16 3 bad h0 h10 h12 h15 h2 h25.2 h27 h28.2 h3 h30 h31 h36 h40.1 hh3 hh8)
          ·rcases lt_or_ge ((r-e)/2) (11) with hh9|hh9
           ·exact False.elim (FQ.f14 tc6a89afd679k14 18 bad h10 h12 h16.2 h25.1 h27 h29 h3 h33 h36 h40.1 h41 h6 hh8 hh9)
           ·exact False.elim (FQ.f15 tc6a89afd679k16 4 bad h0 h15 h16.1 h2 h27 h28.2 h29 h33 h37.2 h41 hh5 hh6 hh7 hh8 hh9)
         ·exact False.elim (FQ.f16 tc6a89afd679k17 0 bad h15 h16.2 h2 h28.1 h28.2 h29 h31 h33 h37.2 h41 h42 hh2 hh3 hh5 hh6 hh7)
        ·exact False.elim (FQ.f15 tc6a89afd679k16 5 bad h12 h15 h16.2 h2 h28.2 h29 h3 h32 h33 h36 h40.1 h42 h6 hh2 hh6)
       ·exact False.elim (FQ.f2 tc6a89afd679k1 0 h37.1 hh4 hh5)
      ·rcases lt_or_ge (g/32) (2) with hh6|hh6
       ·exact False.elim (FQ.f2 tc6a89afd679k1 1 h37.2 hh4 hh6)
       ·exact False.elim (FQ.f9 tc6a89afd679k8 1 h10 h16.2 h3 h37.1 h4 h40.1 h42 h6 hh2 hh6)
    ·rcases lt_or_ge w (41) with hh3|hh3
     ·rcases lt_or_ge ((k-r+w+e)/4) (9) with hh4|hh4
      ·exact False.elim (FQ.f15 tc6a89afd679k16 6 bad h0 h10 h12 h15 h2 h25.2 h28.1 h28.2 h3 h30 h31 h36 h40.1 hh1 hh4)
      ·rcases h38 with h38|h38
       ·rcases lt_or_ge y (0) with hh6|hh6
        ·exact False.elim (FQ.f14 tc6a89afd679k14 19 bad h0 h12 h16.1 h28.1 h28.2 h29 h33 h36 h38 h40.1 hh2 hh3 hh4 hh6)
        ·rcases lt_or_ge g (33) with hh7|hh7
         ·exact False.elim (FQ.f15 tc6a89afd679k16 7 bad h0 h12 h15 h16.1 h2 h28.1 h28.2 h33 h38 h40.1 hh2 hh3 hh4 hh6 hh7)
         ·exact False.elim (FQ.f13 tc6a89afd679k12 24 bad h0 h10 h12 h28.1 h29 h33 h38 h40.1 h6 hh3 hh4 hh7)
       ·rcases lt_or_ge y (0) with hh6|hh6
        ·rcases lt_or_ge D (0) with hh7|hh7
         ·exact False.elim (FQ.f7 tc6a89afd679k6 0 h28.2 h29 h38 hh6 hh7)
         ·rcases lt_or_ge v (1) with hh8|hh8
          ·exact False.elim (FQ.f15 tc6a89afd679k16 8 bad h0 h12 h15 h16.1 h2 h29 h33 h40.1 h6 hh2 hh3 hh4 hh6 hh7 hh8)
          ·rcases lt_or_ge k (22) with hh9|hh9
           ·exact False.elim (FQ.f10 tc6a89afd679k9 0 h16.1 h2 h29 h4 h9 hh2 hh4 hh6 hh8 hh9)
           ·rcases h22 with h22|h22
            ·rcases lt_or_ge (g/32) (2) with hh11|hh11
             ·exact False.elim (FQ.f14 tc6a89afd679k14 20 bad h0 h15 h16.1 h2 h22 h30 h32 h37.2 h38 h4 hh11 hh2 hh7 hh9)
             ·exact False.elim (FQ.f15 tc6a89afd679k16 9 bad h0 h10 h12 h2 h29 h33 h37.1 h4 h40.1 h6 h9 hh11 hh3 hh4 hh7)
            ·exact False.elim (FQ.f1 tc6a89afd679k0 0 h22 hh8)
        ·rcases lt_or_ge g (33) with hh7|hh7
         ·exact False.elim (FQ.f15 tc6a89afd679k16 10 bad h0 h10 h12 h15 h16.1 h2 h28.2 h33 h38 h4 h40.1 hh2 hh4 hh6 hh7)
         ·exact False.elim (FQ.f14 tc6a89afd679k14 21 bad h0 h10 h12 h15 h2 h28.2 h32 h33 h38 h40.1 hh3 hh4 hh6 hh7)
     ·rcases lt_or_ge k (21) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·exact False.elim (FQ.f5 tc6a89afd679k4 0 h2 h3 h9 hh3 hh4 hh5)
       ·rcases lt_or_ge (g/32) (2) with hh6|hh6
        ·exact False.elim (FQ.f17 tc6a89afd679k18 0 bad h12 h15 h16.1 h2 h28.2 h29 h31 h32 h33 h37.2 h39 h4 h40.1 hh1 hh2 hh5 hh6)
        ·exact False.elim (FQ.f15 tc6a89afd679k16 11 bad h10 h15 h2 h28.2 h29 h3 h32 h33 h37.1 h39 h4 h40.1 h9 hh4 hh6)
      ·rcases lt_or_ge ((k-r+w+e)/4) (9) with hh5|hh5
       ·exact False.elim (FQ.f15 tc6a89afd679k16 12 bad h0 h12 h15 h2 h25.2 h27 h28.2 h30 h31 h40.1 h9 hh1 hh3 hh4 hh5)
       ·rcases lt_or_ge ((r-e)/2) (13) with hh6|hh6
        ·rcases lt_or_ge ((k-r+w+e)/4) (10) with hh7|hh7
         ·exact False.elim (FQ.f6 tc6a89afd679k5 3 h16.2 h25.2 hh3 hh4 hh6 hh7)
         ·rcases lt_or_ge ((k-r+w+e)/8) (5) with hh8|hh8
          ·exact False.elim (FQ.f6 tc6a89afd679k5 4 h25.1 h26.2 hh7 hh8)
          ·rcases lt_or_ge (g/32) (2) with hh9|hh9
           ·exact False.elim (FQ.f16 tc6a89afd679k17 1 bad h0 h12 h15 h16.1 h2 h27 h30 h31 h32 h37.2 h4 h40.1 h5 hh2 hh8 hh9)
           ·exact False.elim (FQ.f9 tc6a89afd679k8 2 h10 h16.2 h3 h37.1 h4 h40.1 h42 h6 hh6 hh9)
        ·rcases lt_or_ge g (34) with hh7|hh7
         ·exact False.elim (FQ.f15 tc6a89afd679k16 13 bad h0 h12 h15 h16.1 h2 h27 h28.1 h30 h32 h40.1 h5 hh3 hh5 hh6 hh7)
         ·rcases lt_or_ge (g/32) (2) with hh8|hh8
          ·exact False.elim (FQ.f2 tc6a89afd679k1 1 h37.2 hh7 hh8)
          ·rcases lt_or_ge w (85) with hh9|hh9
           ·exact False.elim (FQ.f15 tc6a89afd679k16 14 bad h0 h10 h12 h15 h2 h27 h28.2 h29 h3 h32 h37.1 h40.1 hh8 hh9)
           ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh10|hh10
            ·exact False.elim (FQ.f14 tc6a89afd679k14 22 bad h0 h12 h15 h2 h25.2 h27 h28.2 h3 h30 h32 h40.1 h9 hh10 hh9)
            ·rcases lt_or_ge r (43) with hh11|hh11
             ·exact False.elim (FQ.f14 tc6a89afd679k14 23 bad h12 h15 h2 h28.2 h29 h3 h32 h33 h39 h40.1 h41 h9 hh11 hh9)
             ·rcases lt_or_ge k (43) with hh12|hh12
              ·exact False.elim (FQ.f14 tc6a89afd679k14 24 bad h12 h15 h2 h28.2 h29 h3 h32 h33 h40.1 h9 hh10 hh11 hh12)
              ·rcases lt_or_ge (g/32) (3) with hh13|hh13
               ·rcases lt_or_ge w (86) with hh14|hh14
                ·rcases lt_or_ge v (1) with hh15|hh15
                 ·exact False.elim (FQ.f14 tc6a89afd679k14 25 bad h0 h12 h15 h2 h27 h28.2 h29 h32 h40.1 hh11 hh12 hh14 hh15)
                 ·exact False.elim (FQ.f14 tc6a89afd679k14 26 bad h0 h12 h15 h2 h27 h28.2 h29 h32 h40.1 h41 h9 hh15 hh9)
                ·exact False.elim (FQ.f15 tc6a89afd679k16 15 bad h0 h12 h15 h2 h27 h28.2 h29 h3 h32 h37.2 h40.1 hh11 hh13 hh14)
               ·exact False.elim (FQ.f15 tc6a89afd679k16 16 bad h0 h10 h12 h15 h2 h27 h28.2 h29 h3 h30 h32 h37.1 h40.1 h42 hh13)
theorem cost8round71 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (site:g=0 → i+v>0 → e=0)
 (zr:Z5.Round71 true (e+u) (zh+(e+u)))
 (sn:u=0 → 0<n → 0<g → Z5.Round71 true (e+n) (zh+e)) :
 1003*c ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.Round71] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ 2*(c/2)-c ∨ 0 ≤ c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 ≤ r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h28 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h30 : 0 ≤ -c ∨ 0 ≤ r-4 ∨ 0 ≤ e-1 := by clear * - cr er en eu;omega
  have h31 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h33 : 0 ≤ D+1 := by clear * - lo;omega
  have h34 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h35 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h37 : 0 ≤ -(k-r+w+e)+4*((k-r+w+e)/4) ∨ 0 ≤ 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h38 : 0 ≤ 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) ∧ 0 ≤ 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h39 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by clear * - shift;omega
  have h41 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h42 : 0 ≤ r+i-w := by clear * - wi;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h46 : 0 ≤ D+k-r+w ∨ 0 ≤ D-k+r-w := by clear * - zl;omega
  have h47 : 0 ≤ -v ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-k-2*w ∨ 0 ≤ 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  have h49 : 0 ≤ -i-v ∨ 0 ≤ -e := by clear * - site g0 ii vn;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h26 with h26|h26
  ·rcases h44 with h44|h44
   ·rcases lt_or_ge (r) (1) with hh3|hh3
    ·exact False.elim (FQ.f12 tc6a89afd679k11 1 bad h0 h1 h14 h26 h34.1 h34.2 h35 h36 h41.2 h42 h44 hh3)
    ·rcases lt_or_ge (w) (1) with hh4|hh4
     ·exact False.elim (FQ.f12 tc6a89afd679k11 2 bad h0 h1 h14 h26 h34.1 h34.2 h35 h36 h41.2 h44 hh3 hh4)
     ·rcases h22 with h22|h22
      ·rcases h30 with h30|h30|h30
       ·exact False.elim (FQ.f12 tc6a89afd679k11 3 bad h0 h1 h26 h30 h33 h34.2 h35 h36 h41.2 h42 h44 hh3)
       ·rcases lt_or_ge (((k-r+w+e)/4)) (1) with hh7|hh7
        ·exact False.elim (FQ.f13 tc6a89afd679k12 25 bad h0 h1 h18.1 h25 h26 h30 h31.2 h33 h34.2 h36 h41.2 h44 hh7)
        ·exact False.elim (FQ.f13 tc6a89afd679k12 26 bad h0 h1 h21 h24 h25 h33 h34.1 h35 h36 h41.2 h42 h44 hh7)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 27 bad h0 h1 h21 h22 h24 h26 h30 h34.2 h35 h36 h41.2 h42 h44)
      ·rcases lt_or_ge (((k-r+w+e)/4)) (1) with hh6|hh6
       ·exact False.elim (FQ.f13 tc6a89afd679k12 28 bad h0 h1 h21 h22 h25 h26 h34.2 h35 h36 h41.2 h44 hh4 hh6)
       ·exact False.elim (FQ.f13 tc6a89afd679k12 29 bad h0 h1 h21 h22 h24 h25 h34.2 h35 h36 h41.2 h42 h44 hh6)
   ·rcases h28 with h28|h28
    ·rcases lt_or_ge (v) (1) with hh3|hh3
     ·exact False.elim (FQ.f12 tc6a89afd679k11 4 bad h0 h1 h26 h28 h34.1 h34.2 h35 h36 h41.2 h44.1 h44.2 hh3)
     ·rcases h46 with h46|h46
      ·exact False.elim (FQ.f12 tc6a89afd679k11 5 bad h0 h1 h15 h28 h34.2 h35 h36 h4 h41.2 h44.1 h46 h6)
      ·rcases h49 with h49|h49
       ·exact False.elim (FQ.f2 tc6a89afd679k1 2 h0 h49 hh3)
       ·rcases h47 with h47|h47|h47
        ·exact False.elim (FQ.f1 tc6a89afd679k0 0 h47 hh3)
        ·exact False.elim (FQ.f11 tc6a89afd679k10 1 bad h0 h15 h2 h28 h36 h41.2 h44.1 h46 h47.1 h49 hh3)
        ·exact False.elim (FQ.f11 tc6a89afd679k10 2 bad h0 h1 h15 h28 h36 h4 h41.2 h44.1 h46 h47 h49)
    ·exact False.elim (FQ.f12 tc6a89afd679k11 6 bad h0 h1 h14 h26 h28 h34.1 h34.2 h35 h36 h41.2 h44.1 h44.2)
  ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with hh1|hh1
   ·rcases h39 with h39|h39
    ·exact False.elim (FQ.f13 tc6a89afd679k12 30 bad h0 h1 h10 h12 h13 h15 h31.2 h34.1 h36 h39 h41.2 hh1)
    ·rcases h28 with h28|h28
     ·exact False.elim (FQ.f12 tc6a89afd679k11 7 bad h0 h1 h15 h26 h28 h31.2 h34.1 h36 h39 h41.2 h5 hh1)
     ·rcases lt_or_ge (((k-r+w+e)/8)) (0) with hh4|hh4
      ·rcases h37 with h37|h37
       ·exact False.elim (FQ.f13 tc6a89afd679k12 31 bad h0 h1 h13 h14 h19 h24 h28 h34.1 h35 h37 h39 h41.2 hh1)
       ·exact False.elim (FQ.f14 tc6a89afd679k14 27 bad h0 h1 h13 h14 h18.1 h25 h28 h34.1 h34.2 h36 h37 h39 h41.2 hh4)
      ·exact False.elim (FQ.f2 tc6a89afd679k1 3 h38.1 hh1 hh4)
   ·exact False.elim (FQ.f13 tc6a89afd679k13 0 bad h0 h17 h19 h2 h21 h24 h26 h3 h34.1 h35 h41.2 hh1)
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
     1003*c ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.Round71] at sn
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases hp:a+2*g≤w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have g32:g=32*(g/32):=by clear * - gd;omega
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ c := by clear * - cn;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ 2*(c/2)-c ∨ 0 ≤ c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 ≤ r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h28 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h41 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h42 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h43 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h44 : 0 ≤ e-i := by clear * - no ge;omega
  have h45 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h46 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h47 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h48 : 0 ≤ 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h49 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h50 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h51 : 0 ≤ y+2*e := by clear * - yl un en eu;omega
  have h52 : 0 ≤ -v ∨ 0 ≤ v-1 := by clear * - vn;omega
  have h53 : 0 ≤ -e ∨ 0 ≤ e-1 := by clear * - en;omega
  have h54 : 0 ≤ -i ∨ 0 ≤ i-1 := by clear * - ii;omega
  have h56 : 0 ≤ 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h57 : 0 ≤ r+i-3*c-2 ∨ 0 ≤ D-g ∨ 0 ≤ D+1-2*g+w+r-4*c := by clear * - ch ca near gd;omega
  have h58 : 0 ≤ y-D+8 := by clear * - near;omega
  have h59 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h61 : 0 ≤ D+1-n := by clear * - near;omega
  have h62 : 0 ≤ D-2*(n/2) := by clear * - near;omega
  have h63 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by clear * - np;omega
  have h64 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h65 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h67 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-6 ∨ 0 ≤ D-g+2 := by clear * - ch ca near gd;omega
  have h68 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-10 ∨ 0 ≤ D-g+4 := by clear * - ch ca near gd;omega
  have h70 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-18 ∨ 0 ≤ D-g+8 := by clear * - ch ca near gd;omega
  have h71 : 0 ≤ n+e-8*((n+e)/8) ∧ 0 ≤ 7-n-e+8*((n+e)/8) := by clear * - np;omega
  have h73 : 0 ≤ e-1 ∨ 0 ≤ 2*(n/2)-n ∨ 0 ≤ 1-n-e+8*((n+e)/8) := by clear * - sn en eu;omega
  have h74 : 0 ≤ D-g ∨ 0 ≤ g-n-2 ∨ 0 ≤ e-1 := by clear * - sn gd near en eu;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h59 with h59|h59
  ·rcases h22 with h22|h22
   ·rcases h26 with h26|h26
    ·rcases h47 with h47|h47
     ·rcases h64 with h64|h64
      ·exact False.elim (FQ.f13 tc6a89afd679k13 1 bad h0 h12 h15 h2 h3 h41 h45.2 h49 h58 h59 h6 h61 h64)
      ·exact False.elim (FQ.f13 tc6a89afd679k13 2 bad h0 h1 h22 h24 h26 h45.2 h46 h47 h59 h6 h61 h64)
     ·rcases lt_or_ge (((r-e)/2)) (1) with hh4|hh4
      ·exact False.elim (FQ.f3 tc6a89afd679k2 0 h16.2 h47 h6 hh4)
      ·rcases h28 with h28|h28
       ·exact False.elim (FQ.f12 tc6a89afd679k11 8 bad h0 h1 h15 h16.1 h28 h46 h48 h50 h59 h6 hh4)
       ·rcases h64 with h64|h64
        ·exact False.elim (FQ.f13 tc6a89afd679k13 1 bad h0 h12 h15 h2 h3 h41 h45.2 h49 h58 h59 h6 h61 h64)
        ·exact False.elim (FQ.f14 tc6a89afd679k14 28 bad h0 h1 h16.1 h22 h24 h26 h28 h45.2 h59 h6 h61 h64 hh4)
    ·rcases h57 with h57|h57|h57
     ·exact False.elim (FQ.f8 tc6a89afd679k7 1 h2 h24 h26 h3 h44 h48 h56 h57)
     ·exact False.elim (FQ.f12 tc6a89afd679k11 9 bad h0 h2 h21 h22 h24 h26 h3 h49 h56 h57 h59)
     ·exact False.elim (FQ.f11 tc6a89afd679k10 3 bad h0 h15 h2 h3 h41 h45.2 h49 h57 h58 h59 h6)
   ·rcases h64 with h64|h64
    ·exact False.elim (FQ.f13 tc6a89afd679k13 1 bad h0 h12 h15 h2 h3 h41 h45.2 h49 h58 h59 h6 h61 h64)
    ·rcases h28 with h28|h28
     ·rcases h47 with h47|h47
      ·exact False.elim (FQ.f12 tc6a89afd679k11 10 bad h0 h1 h19 h21 h22 h28 h45.2 h46 h47 h49 h59)
      ·exact False.elim (FQ.f12 tc6a89afd679k11 11 bad h0 h1 h21 h22 h28 h46 h47 h50 h56 h59 h6)
     ·exact False.elim (FQ.f13 tc6a89afd679k13 3 bad h0 h1 h19 h22 h24 h28 h45.2 h46 h59 h6 h61 h64)
  ·rcases h22 with h22|h22
   ·rcases h26 with h26|h26
    ·rcases h64 with h64|h64
     ·rcases lt_or_ge (r-3*c) (34) with hh4|hh4
      ·exact False.elim (FQ.f13 tc6a89afd679k13 4 bad h0 h10 h12 h15 h2 h3 h41 h45.2 h58 h6 h61 h64 hh4)
      ·rcases h53 with h53|h53
       ·exact False.elim (FQ.f13 tc6a89afd679k13 5 bad h0 h10 h12 h15 h2 h3 h48 h51 h53 h58 h61 h64 hh4)
       ·rcases lt_or_ge (((r-e)/2)) (17) with hh6|hh6
        ·exact False.elim (FQ.f4 tc6a89afd679k3 0 h11 h16.2 h6 hh4 hh6)
        ·rcases lt_or_ge (k+i-2*c) (12) with hh7|hh7
         ·exact False.elim (FQ.f6 tc6a89afd679k5 5 h2 h3 h48 hh4 hh7)
         ·rcases lt_or_ge (2*k-w-3*c+3*i-b-4*v) (1) with hh8|hh8
          ·rcases h52 with h52|h52
           ·rcases lt_or_ge ((D-g)) (-26) with hh11|hh11
            ·rcases lt_or_ge (((n/2)-(16*(g/32)))) (-13) with hh12|hh12
             ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (-4) with hh13|hh13
              ·exact False.elim (FQ.f15 tc6a89afd679k16 17 g32 bad h0 h12 h15 h2 h3 h36 h45.2 h58 h6 h61 h64 h71.2 h9 hh13)
              ·rcases lt_or_ge (((r-e)/2)) (18) with hh14|hh14
               ·exact False.elim (FQ.f16 tc6a89afd679k17 2 g32 bad h1 h10 h12 h16.2 h36 h45.2 h52 h6 h61 h63.2 h64 h9 hh12 hh14 hh7)
               ·rcases lt_or_ge (w) (25) with hh15|hh15
                ·exact False.elim (FQ.f9 tc6a89afd679k8 3 h0 h1 h16.1 h45.1 h52 h53 hh14 hh15 hh7 hh8)
                ·rcases lt_or_ge (k+i-2*c) (13) with hh17|hh17
                 ·rcases h54 with h54|h54
                  ·rcases lt_or_ge ((c/2)) (1) with hh19|hh19
                   ·exact False.elim (FQ.f7 tc6a89afd679k6 1 h2 h21 h3 h54 hh15 hh17 hh19)
                   ·rcases lt_or_ge ((g/32)) (2) with hh20|hh20
                    ·exact False.elim (FQ.f15 tc6a89afd679k16 18 g32 bad h0 h1 h12 h15 h18.1 h36 h45.2 h52 h6 h61 h64 hh19 hh20 hh7)
                    ·exact False.elim (FQ.f15 tc6a89afd679k16 19 g32 bad h0 h12 h15 h18.1 h2 h3 h48 h58 h6 h61 h64 hh17 hh19 hh20)
                  ·exact False.elim (FQ.f14 tc6a89afd679k14 29 bad h12 h15 h16.1 h2 h3 h36 h45.2 h54 h58 h6 h61 h64 hh14 hh7)
                 ·rcases lt_or_ge ((g/32)) (2) with hh18|hh18
                  ·exact False.elim (FQ.f14 tc6a89afd679k14 30 g32 bad h0 h1 h12 h15 h36 h45.2 h52 h6 h61 h64 h9 hh17 hh18)
                  ·exact False.elim (FQ.f15 tc6a89afd679k16 20 g32 bad h0 h12 h15 h2 h3 h45.2 h58 h6 h61 h64 h71.1 h9 hh13 hh18)
             ·exact False.elim (FQ.f4 tc6a89afd679k3 1 g32 h62 hh11 hh12)
            ·exact False.elim (FQ.f11 tc6a89afd679k10 4 bad h0 h1 h45.2 h52 h58 h6 h9 hh11 hh7 hh8)
           ·exact False.elim (FQ.f14 tc6a89afd679k14 31 bad h0 h12 h15 h16.1 h2 h36 h41 h45.2 h52 h58 h6 h61 h64 hh6)
          ·exact False.elim (FQ.f13 tc6a89afd679k13 6 bad h0 h10 h12 h2 h3 h36 h45.2 h58 h6 h61 h64 hh7 hh8)
     ·rcases h57 with h57|h57|h57
      ·rcases h53 with h53|h53
       ·rcases h74 with h74|h74|h74
        ·exact False.elim (FQ.f11 tc6a89afd679k10 5 bad h0 h1 h15 h48 h5 h50 h57 h59 h74 h9)
        ·rcases h73 with h73|h73|h73
         ·exact False.elim (FQ.f1 tc6a89afd679k0 1 h53 h73)
         ·exact False.elim (FQ.f13 tc6a89afd679k13 7 bad h0 h1 h15 h48 h5 h50 h59 h62 h64 h73 h74 h9)
         ·rcases h67 with h67|h67|h67
          ·exact False.elim (FQ.f12 tc6a89afd679k11 12 bad h0 h15 h2 h3 h41 h48 h53 h58 h61 h64 h67 h9)
          ·rcases lt_or_ge ((D-g)) (-3) with hh9|hh9
           ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (0) with hh10|hh10
            ·rcases lt_or_ge (k+i-2*c) (5) with hh11|hh11
             ·exact False.elim (FQ.f11 tc6a89afd679k10 6 g32 h2 h3 h44 h48 h5 h64 h73 hh10 hh11)
             ·rcases h43 with h43|h43
              ·rcases h70 with h70|h70|h70
               ·exact False.elim (FQ.f12 tc6a89afd679k11 12 bad h0 h15 h2 h3 h41 h48 h53 h58 h61 h64 h70 h9)
               ·exact False.elim (FQ.f12 tc6a89afd679k11 13 bad h0 h1 h15 h43 h48 h53 h58 h61 h64 h70 h9)
               ·exact False.elim (FQ.f12 tc6a89afd679k11 14 bad h0 h1 h11 h43 h45.2 h58 h59 h61 h64 h70 hh11)
              ·exact False.elim (FQ.f1 tc6a89afd679k0 2 h43 h53)
            ·exact False.elim (FQ.f6 tc6a89afd679k5 6 g32 h53 h61 h71.1 hh10 hh9)
           ·exact False.elim (FQ.f11 tc6a89afd679k10 7 bad h0 h1 h15 h4 h48 h5 h59 h67 h9 hh9)
          ·exact False.elim (FQ.f12 tc6a89afd679k11 15 bad h0 h1 h15 h48 h5 h50 h59 h64 h67 h74 h9)
        ·exact False.elim (FQ.f1 tc6a89afd679k0 1 h53 h74)
       ·rcases lt_or_ge (((r-e)/2)) (1) with hh6|hh6
        ·exact False.elim (FQ.f12 tc6a89afd679k11 16 bad h1 h16.2 h26 h4 h45.2 h46 h49 h53 h57 h59 hh6)
        ·rcases h67 with h67|h67|h67
         ·exact False.elim (FQ.f12 tc6a89afd679k11 17 bad h0 h15 h2 h3 h41 h48 h58 h6 h61 h64 h67 h9)
         ·rcases h54 with h54|h54
          ·rcases lt_or_ge (((r-e)/2)) (3) with hh9|hh9
           ·exact False.elim (FQ.f5 tc6a89afd679k4 1 h11 h16.2 h54 h6 h67 hh9)
           ·rcases lt_or_ge (k) (3) with hh10|hh10
            ·exact False.elim (FQ.f8 tc6a89afd679k7 2 h16.1 h2 h3 h45.1 h53 h54 h9 hh10 hh9)
            ·rcases lt_or_ge (2*k-w-3*c+3*i-b-4*v) (1) with hh13|hh13
             ·rcases lt_or_ge (w-c) (5) with hh14|hh14
              ·rcases lt_or_ge (r) (8) with hh16|hh16
               ·rcases h28 with h28|h28
                ·rcases h68 with h68|h68|h68
                 ·exact False.elim (FQ.f11 tc6a89afd679k10 8 bad h0 h1 h41 h45.1 h53 h58 h59 h68 h9 hh14 hh16)
                 ·exact False.elim (FQ.f7 tc6a89afd679k6 2 h54 h68 h9 hh13 hh16)
                 ·exact False.elim (FQ.f12 tc6a89afd679k11 18 bad h0 h1 h15 h16.1 h28 h4 h48 h53 h59 h68 hh9)
                ·exact False.elim (FQ.f7 tc6a89afd679k6 3 h0 h1 h28 h45.2 h67 hh10 hh13 hh16)
               ·rcases lt_or_ge (((r-e)/2)) (4) with hh17|hh17
                ·exact False.elim (FQ.f3 tc6a89afd679k2 1 h16.2 h6 hh16 hh17)
                ·rcases lt_or_ge ((c/2)) (1) with hh18|hh18
                 ·exact False.elim (FQ.f10 tc6a89afd679k9 1 h0 h1 h16.1 h22 h4 h53 h56 hh13 hh14 hh17 hh18)
                 ·rcases h28 with h28|h28
                  ·exact False.elim (FQ.f2 tc6a89afd679k1 4 h18.1 h28 hh18)
                  ·exact False.elim (FQ.f13 tc6a89afd679k13 8 bad h0 h1 h15 h18.1 h28 h48 h53 h59 h61 h64 h67 hh18)
              ·exact False.elim (FQ.f12 tc6a89afd679k11 19 bad h0 h1 h15 h3 h48 h53 h59 h61 h64 hh10 hh14)
             ·exact False.elim (FQ.f13 tc6a89afd679k13 9 bad h0 h1 h16.1 h4 h45.1 h53 h59 h61 h64 h67 hh13 hh9)
          ·exact False.elim (FQ.f12 tc6a89afd679k11 20 bad h1 h15 h4 h48 h53 h54 h59 h61 h64 h67 h9)
         ·rcases h28 with h28|h28
          ·exact False.elim (FQ.f12 tc6a89afd679k11 21 bad h0 h1 h15 h16.1 h28 h48 h50 h53 h59 h67 hh6)
          ·exact False.elim (FQ.f13 tc6a89afd679k13 10 bad h0 h1 h16.1 h26 h28 h45.2 h53 h59 h61 h64 h67 hh6)
      ·exact False.elim (FQ.f12 tc6a89afd679k11 22 bad h0 h1 h15 h18.1 h25 h26 h48 h5 h50 h57 h59)
      ·exact False.elim (FQ.f12 tc6a89afd679k11 23 bad h0 h15 h2 h3 h41 h48 h57 h58 h6 h61 h64 h9)
    ·rcases h57 with h57|h57|h57
     ·exact False.elim (FQ.f8 tc6a89afd679k7 1 h2 h24 h26 h3 h44 h48 h56 h57)
     ·exact False.elim (FQ.f12 tc6a89afd679k11 24 bad h0 h1 h15 h18.1 h25 h46 h48 h5 h50 h57 h59)
     ·exact False.elim (FQ.f11 tc6a89afd679k10 9 bad h15 h2 h26 h3 h41 h48 h57 h58 h59 h6 h9)
   ·rcases h65 with h65|h65
    ·exact False.elim (FQ.f12 tc6a89afd679k11 25 bad h0 h11 h2 h21 h22 h3 h36 h41 h45.2 h58 h6 h65)
    ·rcases h57 with h57|h57|h57
     ·rcases h43 with h43|h43
      ·rcases h53 with h53|h53
       ·rcases h74 with h74|h74|h74
        ·exact False.elim (FQ.f12 tc6a89afd679k11 26 bad h0 h1 h21 h22 h43 h5 h56 h57 h59 h74 h9)
        ·rcases h64 with h64|h64
         ·exact False.elim (FQ.f13 tc6a89afd679k13 11 bad h0 h12 h15 h2 h3 h41 h48 h53 h58 h61 h64 h65 h9)
         ·rcases h73 with h73|h73|h73
          ·exact False.elim (FQ.f1 tc6a89afd679k0 1 h53 h73)
          ·exact False.elim (FQ.f14 tc6a89afd679k15 0 bad h0 h1 h11 h21 h22 h43 h5 h56 h59 h62 h64 h73 h74)
          ·rcases h67 with h67|h67|h67
           ·exact False.elim (FQ.f11 tc6a89afd679k10 10 bad h0 h15 h2 h3 h41 h48 h53 h58 h65 h67 h9)
           ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (0) with hh10|hh10
            ·exact False.elim (FQ.f15 tc6a89afd679k16 21 g32 bad h0 h1 h11 h21 h22 h43 h5 h56 h59 h64 h65 h73 hh10)
            ·exact False.elim (FQ.f15 tc6a89afd679k16 22 g32 bad h0 h1 h11 h21 h22 h43 h53 h56 h59 h61 h67 h71.1 hh10)
           ·exact False.elim (FQ.f13 tc6a89afd679k13 12 bad h0 h1 h11 h21 h22 h43 h5 h56 h59 h64 h67 h74)
        ·exact False.elim (FQ.f1 tc6a89afd679k0 1 h53 h74)
       ·exact False.elim (FQ.f12 tc6a89afd679k11 27 bad h0 h1 h21 h22 h43 h46 h53 h56 h57 h59 h65)
      ·exact False.elim (FQ.f12 tc6a89afd679k11 28 bad h0 h1 h21 h22 h43 h46 h50 h56 h57 h59 h65)
     ·exact False.elim (FQ.f12 tc6a89afd679k11 29 bad h0 h1 h21 h22 h25 h46 h5 h50 h56 h57 h59)
     ·exact False.elim (FQ.f11 tc6a89afd679k10 11 bad h0 h15 h2 h3 h41 h48 h57 h58 h6 h65 h9)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h34 : 0 ≤ r+i-w ∨ 0 ≤ r+2*g+2*i-2*w-e ∨ 0 ≤ 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h35 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h39 : 0 ≤ r-g := by clear * - gr;omega
  have h44 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g := by clear * - away;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h44 with h44|h44
  ·exact False.elim (FQ.f12 tc6a89afd679k11 30 bad h0 h1 h13 h15 h28.1 h28.2 h29 h30 h35 h4 h44 h9)
  ·rcases h34 with h34|h34|h34
   ·exact False.elim (FQ.f13 tc6a89afd679k13 13 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h30 h34 h35 h44 h9)
   ·exact False.elim (FQ.f13 tc6a89afd679k13 14 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h30 h34 h35 h39 h44)
   ·exact False.elim (FQ.f13 tc6a89afd679k13 15 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h30 h34 h35 h39 h44)
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ -(k-r+w+e)+4*((k-r+w+e)/4) ∨ 0 ≤ 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h32 : 0 ≤ 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) ∧ 0 ≤ 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h35 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h39 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h31 with h31|h31
  ·exact False.elim (FQ.f13 tc6a89afd679k13 16 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h31 h35 h39.1 h41 h9)
  ·rcases lt_or_ge ((k-r+w+e)/8) (6) with hh1|hh1
   ·exact False.elim (FQ.f14 tc6a89afd679k15 1 bad h0 h10 h12 h15 h2 h27 h28.2 h29 h3 h30 h31 h35 h39.1 hh1)
   ·exact False.elim (FQ.f14 tc6a89afd679k15 2 bad h0 h12 h15 h2 h27 h28.2 h29 h3 h30 h32.1 h35 h39.1 h41 hh1)
end ProximityPrize.SubmissionBinaryLower.T60
