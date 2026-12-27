import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fg73r4:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fg73r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r6:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fg73r7:FQ.R:=.le (.v 1) (.mul (2) (.k 64))
private noncomputable def fg73r8:FQ.R:=.le (.v 1) (.mul (3) (.k 64))
private noncomputable def fg73r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.k 99)
private noncomputable def fg73r11:FQ.R:=.le (.mul (4) (.add (.k 24) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.add (.k 23) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def fg73r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r17:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 64))
private noncomputable def fg73r18:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fg73r20:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fg73r22:FQ.R:=.le (.mul (5) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r23:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def fg73r25:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def fg73r26:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def fg73r27:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r28:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def fg73r29:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r30:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def fg73r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 64))
private noncomputable def fg73r32:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r33:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r34:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r35:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r37:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fg73r38:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def fg73r39:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def fg73r40:FQ.R:=.le (.v 5) (.k 42)
private noncomputable def fg73r41:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r42:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r43:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def fg73r44:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r45:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r46:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r47:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fg73r48:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r49:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def fg73r50:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r51:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r52:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r53:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r54:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def fg73r55:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def fg73r56:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def fg73r57:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r58:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r59:FQ.R:=.le (.v 6) (.k 44)
private noncomputable def fg73r60:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r61:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def fg73r62:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def fg73r63:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def fg73r64:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r65:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r66:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fg73r67:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r68:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def fg73r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def fg73r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def fg73r72:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def fg73r73:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r74:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r75:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r76:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fg73r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 64))
private noncomputable def fg73r78:FQ.R:=.le (.v 7) (.k 52)
private noncomputable def fg73r79:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def fg73r81:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 22))
private noncomputable def fg73r82:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fg73r83:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r84:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fg73r85:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def fg73r86:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def fg73r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 64))
private noncomputable def fg73r88:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def fg73r89:FQ.R:=.le (.v 8) (.k 46)
private noncomputable def fg73r90:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def fg73r91:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r92:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def fg73r93:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def fg73r94:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fg73r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r96:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def fg73r97:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def fg73r98:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def fg73r99:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 64))
private noncomputable def fg73r101:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def fg73r102:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def fg73r103:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def fg73r104:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def fg73r105:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def fg73r106:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def fg73r107:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def fg73r108:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fg73r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r110:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def fg73r111:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 21))
private noncomputable def fg73r112:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fg73r113:FQ.R:=.le (.v 9) (.k 99)
private noncomputable def fg73r114:FQ.R:=.le (.v 10) (.k 15)
private noncomputable def fg73r115:FQ.R:=.le (.v 10) (.k 27)
private noncomputable def fg73r116:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 24))
private noncomputable def fg73r117:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r118:FQ.R:=.le (.v 10) (.k 48)
private noncomputable def fg73r119:FQ.R:=.le (.v 9) (.k 84)
private noncomputable def fg73r120:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31311438699) (.sub (.v 0) (.v 1))) (.mul (14875553996) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (4179413535) (.v 3))) (.mul (27221225125) (.sub (.v 4) (.v 5)))) (.mul (-17837169011) (.v 6))) (.mul (-5058393936) (.sub (.v 7) (.v 5)))) (.mul (1591852005) (.v 8))) (.mul (1108141554) (.v 9))) (.mul (1548139129) (.v 10))) (.mul (10) (.v 11))) (.mul (1388165671) (.v 12))) (.mul (719632042) (.v 13))) (.mul (375222774) (.v 14))) (.k 0)
private noncomputable def fg73r121:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r122:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r123:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r124:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r125:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r126:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r128:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r129:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r130:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r131:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r132:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r133:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r134:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r135:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fg73r136:FQ.R:=.le (.mul (0) (.k 64)) (.v 14)
private noncomputable def fg73r137:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fg73r138:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r139:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r140:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r141:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r142:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r143:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r144:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fg73r145:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fg73r146:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r147:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r148:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def fg73r149:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r150:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fg73r151:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fg73r152:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r153:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def fg73r154:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r155:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r156:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def fg73r157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r158:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fg73r159:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r161:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def fg73r162:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r163:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r164:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r165:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r166:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r168:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r169:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r170:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r171:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r172:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r173:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r174:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r175:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r176:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r177:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r178:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r179:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 34))
private noncomputable def fg73r180:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fg73r181:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r182:FQ.R:=.le (.mul (4) (.add (.k 34) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r183:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def fg73r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def fg73r185:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fg73r186:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fg73r187:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r188:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fg73r189:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31311438699) (.sub (.v 0) (.v 1))) (.mul (14875553996) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (4179413535) (.v 3))) (.mul (27221225125) (.sub (.v 4) (.v 5)))) (.mul (-17837169011) (.v 6))) (.mul (-5058393936) (.sub (.v 7) (.v 5)))) (.mul (1591852005) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (1108141554) (.v 9))) (.mul (1548139129) (.v 10))) (.mul (-14280687504) (.v 11))) (.mul (10) (.v 12))) (.mul (1388165671) (.v 13))) (.mul (719632042) (.v 14))) (.mul (375222774) (.v 15))) (.k 0)
private noncomputable def fg73r190:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fg73r191:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r192:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r193:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def fg73r194:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r195:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r196:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r197:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fg73r198:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 49)))
private noncomputable def fg73r199:FQ.R:=.le (.v 7) (.neg (.k 646))
private noncomputable def fg73r200:FQ.R:=.le (.mul (64) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r201:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r202:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r203:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fg73r204:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r205:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fg73r206:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fg73r207:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def fg73r208:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r209:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def fg73r210:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r211:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def fg73r212:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def fg73r213:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fg73r214:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fg73r215:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r216:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 14)
private noncomputable def fg73r217:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r218:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r219:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r220:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def fg73r221:FQ.R:=.le (.mul (9) (.k 64)) (.v 14)
private noncomputable def fg73r222:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def fg73r223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def fg73r224:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fg73r225:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fg73r226:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r227:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fg73r228:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r229:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fg73r230:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def fg73r231:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def fg73r232:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r233:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r234:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r235:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def fg73r236:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r237:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r238:FQ.R:=.le (.v 9) (.k 2509)
private noncomputable def fg73r239:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def fg73r240:FQ.R:=.le (.add (.k 2509) (.k 1)) (.v 9)
private noncomputable def fg73r241:FQ.R:=.le (.add (.neg (.k 646)) (.k 1)) (.v 7)
private noncomputable def fg73r242:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r243:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r244:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r245:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r246:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r247:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fg73r248:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r249:FQ.R:=.le (.mul (5) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r250:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fg73r251:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r252:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def fg73r253:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r254:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fg73r255:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def fg73r256:FQ.R:=.le (.mul (2) (.k 64)) (.v 14)
private noncomputable def fg73r257:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def fg73r258:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def fg73r259:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r260:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def fg73r261:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def fg73r262:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fg73r263:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r264:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def fg73r265:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fg73r266:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r267:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def fg73r268:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fg73r269:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r270:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r271:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fg73r272:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r273:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def fg73r274:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 23))
private noncomputable def fg73r275:FQ.R:=.le (.add (.k 99) (.k 1)) (.v 10)
private noncomputable def fg73r276:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fg73r277:FQ.R:=.le (.mul (4) (.add (.k 23) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r278:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fg73r279:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fg73r280:FQ.R:=.le (.v 10) (.k 96)
private noncomputable def fg73r281:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 9)
private noncomputable def fg73r282:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 10)
private noncomputable def fg73r283:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r284:FQ.R:=.le (.v 9) (.k 48)
private noncomputable def fg73r285:FQ.R:=.le (.v 10) (.k 84)
private noncomputable def fg73r286:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fg73r287:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r288:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fg73r289:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 9)
private noncomputable def fg73r290:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fg73r291:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fg73r292:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def fg73r293:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fg73r294:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r295:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r296:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r297:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r298:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fg73r299:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r300:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fg73r301:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r302:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 64))
private noncomputable def fg73r303:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 64))
private noncomputable def fg73r304:FQ.R:=.le (.mul (11) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r305:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 64))
private noncomputable def fg73r306:FQ.R:=.le (.mul (17) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r307:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r308:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fg73r309:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def fg73r310:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def fg73r311:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fg73r312:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r313:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fg73r314:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def fg73r315:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def fg73r316:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r317:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r318:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def fg73r319:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def fg73r320:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def fg73r321:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r322:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r323:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def fg73r324:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def fg73r325:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:FQ.allOk 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r4,fg73r5,fg73r6],[4,1,1]⟩,⟨[fg73r4,fg73r5,fg73r7],[4,1,1]⟩,⟨[fg73r4,fg73r5,fg73r8],[4,1,1]⟩,⟨[fg73r9,fg73r10,fg73r11],[2,1,1]⟩,⟨[fg73r9,fg73r12,fg73r13],[2,1,1]⟩]
private theorem fg73k1:FQ.allOk 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r14,fg73r15],[1,1]⟩,⟨[fg73r16,fg73r17],[1,-1]⟩,⟨[fg73r16,fg73r18],[1,1]⟩,⟨[fg73r19,fg73r16],[-1,1]⟩,⟨[fg73r19,fg73r17],[1,-1]⟩,⟨[fg73r19,fg73r18],[1,1]⟩,⟨[fg73r20,fg73r21],[1,1]⟩,⟨[fg73r20,fg73r16],[1,1]⟩,⟨[fg73r17,fg73r18],[1,1]⟩,⟨[fg73r18,fg73r16],[1,1]⟩,⟨[fg73r18,fg73r21],[1,1]⟩,⟨[fg73r18,fg73r17],[1,1]⟩,⟨[fg73r22,fg73r16],[1,1]⟩,⟨[fg73r22,fg73r21],[1,1]⟩,⟨[fg73r22,fg73r17],[1,1]⟩,⟨[fg73r23,fg73r16],[1,1]⟩,⟨[fg73r23,fg73r21],[1,1]⟩,⟨[fg73r23,fg73r17],[1,1]⟩]
private theorem fg73k2:FQ.allOk 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r9,fg73r24,fg73r25,fg73r26,fg73r27,fg73r28],[2,2,-1,1,1,4]⟩]
private theorem fg73k3:FQ.allOk 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r29,fg73r24,fg73r30,fg73r31,fg73r32,fg73r33,fg73r34],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r9,fg73r35,fg73r36,fg73r37,fg73r38,fg73r39,fg73r40],[3,2,3,4,1,1,6]⟩,⟨[fg73r29,fg73r41,fg73r42,fg73r37,fg73r43,fg73r44,fg73r45],[5,3,3,4,1,6,3]⟩,⟨[fg73r29,fg73r41,fg73r42,fg73r46,fg73r47,fg73r48,fg73r49],[5,3,3,3,4,1,6]⟩,⟨[fg73r29,fg73r41,fg73r50,fg73r51,fg73r52,fg73r53],[2,1,1,1,-3,1]⟩]
private theorem fg73k4:FQ.allOk 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r9,fg73r54,fg73r37,fg73r55,fg73r56,fg73r57,fg73r58,fg73r59],[3,3,4,3,1,2,3,8]⟩]
private theorem fg73k5:FQ.allOk 7 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r9,fg73r41,fg73r42,fg73r46,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64],[1,51,43,2,2,1,4,1,1]⟩,⟨[fg73r9,fg73r35,fg73r36,fg73r46,fg73r65,fg73r66,fg73r67,fg73r68,fg73r69],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r9,fg73r35,fg73r36,fg73r46,fg73r65,fg73r66,fg73r67,fg73r68,fg73r70],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r9,fg73r35,fg73r36,fg73r46,fg73r65,fg73r66,fg73r68,fg73r71,fg73r72],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r9,fg73r35,fg73r73,fg73r74,fg73r75,fg73r76,fg73r77,fg73r78],[12,8,4,4,12,8,-3,12]⟩]
private theorem fg73k6:FQ.allOk 8 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r29,fg73r41,fg73r42,fg73r46,fg73r60,fg73r66,fg73r79,fg73r80,fg73r81,fg73r82],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[fg73r9,fg73r41,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r82,fg73r89],[14,2,2,12,6,-6,1,6,6,16]⟩,⟨[fg73r9,fg73r90,fg73r91,fg73r92,fg73r93,fg73r94,fg73r95,fg73r96,fg73r97,fg73r98],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[fg73r29,fg73r41,fg73r42,fg73r99,fg73r76,fg73r100,fg73r101,fg73r102,fg73r103,fg73r104],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem fg73k7:FQ.allOk 9 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r9,fg73r41,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110,fg73r111,fg73r112,fg73r113,fg73r114],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[fg73r9,fg73r41,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110,fg73r111,fg73r115,fg73r112,fg73r116],[21,6,21,55,180,140,-30,3,49,3,19,12]⟩,⟨[fg73r9,fg73r41,fg73r105,fg73r106,fg73r107,fg73r117,fg73r108,fg73r109,fg73r110,fg73r118,fg73r119,fg73r97],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem fg73k8:FQ.allOk 11 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r120,fg73r121,fg73r122,fg73r9,fg73r123,fg73r124,fg73r125,fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r131,fg73r132,fg73r133,fg73r134],[1,1591852005,2162829489,1458332990,7221226625,16435884703,10,1108141554,2457829127,1548139129,10762191029,9237807471,4179413535,1388165671,719632042,375222774]⟩,⟨[fg73r120,fg73r121,fg73r122,fg73r9,fg73r123,fg73r124,fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r131,fg73r132,fg73r133,fg73r135,fg73r136],[1,1591852005,2162829489,1458332990,7221226625,16435884703,1108141554,2457829127,1548139129,10762191029,9237807471,4179413535,1388165671,719632042,10,375222774]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r9,fg73r124,fg73r125,fg73r126,fg73r128,fg73r138,fg73r139,fg73r140,fg73r141,fg73r131,fg73r142,fg73r143,fg73r144],[4,6367408020,5552662684,5248337388,65743538812,40,4432566216,6192556516,55760425212,20505786512,71348676044,16445443372,88651324756,18585640621,2878528168,1500891096]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r9,fg73r124,fg73r126,fg73r128,fg73r138,fg73r139,fg73r140,fg73r141,fg73r131,fg73r142,fg73r143,fg73r135,fg73r136],[4,6367408020,5552662684,5248337388,65743538812,4432566216,6192556516,55760425212,20505786512,71348676044,16445443372,88651324756,18585640621,2878528168,40,1500891096]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r9,fg73r124,fg73r125,fg73r126,fg73r128,fg73r138,fg73r139,fg73r140,fg73r141,fg73r131,fg73r143,fg73r145,fg73r146],[4,6367408020,5552662684,5248337388,65743538812,40,4432566216,6192556516,55760425212,20505786512,71348676044,16445443372,88651324756,2878528168,17084749525,1500891096]⟩]
private theorem fg73k9:FQ.allOk 15 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r124,fg73r125,fg73r126,fg73r128,fg73r130,fg73r148,fg73r149,fg73r150,fg73r151,fg73r152,fg73r153],[4,6367408020,5552662684,453184839998,2683868215482,1883452496154,65743538812,40,4432566216,44325662378,480207853664,44325662378,-92830738291,2878528168,1500891096,38133105862,44325662378]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r140,fg73r149,fg73r150,fg73r151,fg73r152,fg73r155,fg73r156],[2,3183704010,2776331342,10673535918,58692997076,22162831298,32871769406,20,51719861562,22162831189,31980532842,-25177636403,1439264084,750445548,19066552931,738761036,62801277102]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r128,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r157,fg73r158],[4,6367408020,5552662684,109660955860,250389349164,114858566596,44325662596,65743538812,40,44325662378,169928216364,-26342244615,2878528168,1500891096,38133105862,2216283108,22162831080]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r140,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r159],[4,6367408020,5552662684,346415093396,272552180244,436,65743538812,40,22162831080,44325662378,137021397676,169928216364,-26342244615,2878528168,1500891096,38133105862,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r160],[4,6367408020,5552662684,76416709240,139575193764,137021397676,44325662596,65743538812,40,22162831080,44325662378,81276892044,-26342244615,2878528168,1500891096,38133105862,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r128,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r161,fg73r162],[4,6367408020,5552662684,142905202480,183900855924,137021397676,11081415976,65743538812,40,44325662378,103439723124,-26342244615,2878528168,1500891096,38133105862,33244246620,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r163],[4,6367408020,5552662684,83804319600,139575193764,137021397676,44325662596,65743538812,40,14775220720,44325662378,81276892044,-26342244615,2878528168,1500891096,38133105862,369380518]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r164],[4,6367408020,5552662684,98579540320,169125635204,137021397676,44325662596,65743538812,40,7387610360,44325662378,96052112764,-26342244615,2878528168,1500891096,38133105862,184690259]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r140,fg73r129,fg73r149,fg73r150,fg73r151,fg73r166,fg73r167,fg73r158],[80,127348160400,111053253680,794997697855,2965586202650,1314870776240,800,123851130320,865956257980,597889168280,1319491376550,-526844892300,57570563360,30017821920,42482054091,1843608069,1292897703420]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r140,fg73r129,fg73r149,fg73r150,fg73r151,fg73r166,fg73r168,fg73r158],[40,63674080200,55526626840,411325909445,1473575060980,657435388120,400,61925565160,377669886920,335816745520,632091567240,-263422446150,28785281680,15008910960,20319223011,1843608069,628012771020]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r140,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r160],[4,6367408020,5552662684,213438106916,139575193764,44325662596,65743538812,40,22162831080,44325662378,137021397676,81276892044,-26342244615,2878528168,1500891096,38133105862,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r128,fg73r140,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r166,fg73r169],[4,6367408020,5552662684,185734568066,117412362684,66488493676,65743538812,40,44325662378,114858566596,81276892044,-26342244615,2878528168,1500891096,38133105862,1108141554,1108141554]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r140,fg73r129,fg73r149,fg73r150,fg73r151,fg73r166,fg73r170,fg73r158],[80,127348160400,111053253680,841087899580,2928714041270,1314870776240,800,123851130320,743049053380,683924211500,1258037774250,-526844892300,57570563360,30017821920,40638446022,614536023,1243734821580]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r140,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r163],[4,6367408020,5552662684,220825717276,139575193764,44325662596,65743538812,40,14775220720,44325662378,137021397676,81276892044,-26342244615,2878528168,1500891096,38133105862,369380518]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r140,fg73r129,fg73r149,fg73r150,fg73r151,fg73r166,fg73r171,fg73r158],[560,891437122800,777372775760,5740126651540,20556306530960,9204095433680,5600,866957912240,5287378416880,4701434437280,8849281941360,-3687914246100,402993943520,210124753440,288156338292,1843608069,8718434471520]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r140,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r164],[4,6367408020,5552662684,235600937996,169125635204,44325662596,65743538812,40,7387610360,44325662378,137021397676,96052112764,-26342244615,2878528168,1500891096,38133105862,184690259]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r128,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r161,fg73r172],[4,6367408020,5552662684,43172462620,183900855924,137021397676,11081415976,65743538812,40,44325662378,103439723124,-26342244615,2878528168,1500891096,38133105862,33244246620,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r140,fg73r129,fg73r149,fg73r150,fg73r151,fg73r173,fg73r167,fg73r158],[40,63674080200,55526626840,645310831125,1836810218750,657435388120,400,61925565160,857798669900,15730890200,872155958730,-263422446150,28785281680,15008910960,14160684697,8002146383,1212876239590]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r159],[4,6367408020,5552662684,209393695720,272552180244,137021397676,436,65743538812,40,22162831080,44325662378,169928216364,-26342244615,2878528168,1500891096,38133105862,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r173,fg73r168,fg73r158],[80,127348160400,111053253680,658998903125,671633491040,3353534582180,1314870776240,800,123851130320,755339773840,1264183134480,-526844892300,57570563360,30017821920,20319223011,24006439149,1865602232370]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r130,fg73r174,fg73r149,fg73r150,fg73r151,fg73r152,fg73r160],[4,6367408020,5552662684,6629112358,137021397676,44325662596,65743538812,40,22162831080,44325662378,11489295162,69787596882,-26342244615,2878528168,1500891096,38133105862,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r128,fg73r140,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r173,fg73r169],[44,70041488220,61079289524,2647017395656,1823443935444,487582288556,723178926932,440,487582286158,1440746881196,1071348461124,-289764690765,31663809848,16509802056,419464164482,6648849324,17730264864]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r173,fg73r170,fg73r158],[160,254696320800,222106507360,1398019270080,1503309909740,6467004772870,2629741552480,1600,247702260640,1350636620020,2448344805130,-1053689784600,115141126720,60035643840,40638446022,8002146383,3571161537080]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r173,fg73r171,fg73r158],[1040,1655526085200,1443692297840,8927082327860,8731235383520,43115820785360,17093320091120,10400,1610064694160,9819417059920,16434380748240,-6848983599900,748417323680,390231684960,288156338292,24006439149,24012764629320]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r9,fg73r123,fg73r124,fg73r125,fg73r154,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r175,fg73r167],[4,6367408020,5552662684,141628304436,32906818688,67765391720,65743538812,40,22162831080,6192556516,115674325404,102162825080,-26342244615,2878528168,1500891096,169928216364,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r175,fg73r168],[4,6367408020,5552662684,47267558380,55744505632,73474813456,65743538812,40,22162831080,6192556516,15604157612,52127741184,-26342244615,2878528168,1500891096,81276892044,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r176,fg73r124,fg73r125,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r175,fg73r169],[4,6367408020,5552662684,102674636080,33581674552,18067735756,66488493240,65743538812,40,6192556516,37766988692,63209156724,-26342244615,2878528168,1500891096,169928216364,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r175,fg73r170],[4,6367408020,5552662684,54655168740,55744505632,73474813456,65743538812,40,14775220720,6192556516,15604157612,52127741184,-26342244615,2878528168,1500891096,81276892044,369380518]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r175,fg73r171],[4,6367408020,5552662684,62042779100,40969284912,80862423816,65743538812,40,7387610360,6192556516,30379378332,59515351544,-26342244615,2878528168,1500891096,96052112764,184690259]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r140,fg73r129,fg73r149,fg73r150,fg73r151,fg73r177,fg73r167,fg73r158],[100,159185200500,138816567100,1365465095615,5087649511270,1643588470300,1000,154813912900,1719676133840,322540919440,1967979626370,-658556115375,71963204200,37522277400,42482054091,12925023609,3102994022460]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r177,fg73r168,fg73r158],[20,31837040100,27763313420,122418011175,167908372760,939979760600,328717694060,200,30962782580,188834943460,316045783620,-131711223075,14392640840,7504455480,6773074337,4308341203,517198615620]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r128,fg73r140,fg73r130,fg73r149,fg73r150,fg73r151,fg73r152,fg73r177,fg73r169],[20,31837040100,27763313420,1250033890990,919504279620,221628312980,328717694060,200,221628311890,685106988380,517198615620,-131711223075,14392640840,7504455480,190665529310,3324424662,7756990878]⟩]
private theorem fg73k10:FQ.allOk 16 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r177,fg73r170,fg73r158],[120,191022240600,166579880520,777591479080,1093617060620,5510628327510,1972306164360,1200,185776695480,1046842836700,1853191289690,-790267338450,86355845040,45026732880,40638446022,4308341203,3017024869660]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r147,fg73r123,fg73r124,fg73r125,fg73r165,fg73r127,fg73r129,fg73r149,fg73r150,fg73r151,fg73r177,fg73r171,fg73r158],[800,1273481604000,1110532536800,4982887271060,6716334910400,37599190424000,13148707762400,8000,1238511303200,7553397738400,12641831344800,-5268448923000,575705633600,300178219200,288156338292,12925023609,20687944624800]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r176,fg73r124,fg73r125,fg73r129,fg73r130,fg73r148,fg73r149,fg73r150,fg73r151,fg73r178,fg73r179],[4,6367408020,5552662684,253719358316,476450227052,30639808492,5312561475,65743538812,40,33700539646,269204663634,16850269605,-48505075695,2878528168,1500891096,4432566216,11537708348]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r180,fg73r181,fg73r129,fg73r130,fg73r149,fg73r150,fg73r151,fg73r182],[4,6367408020,5552662684,54710171186,255734501432,168049361188,39436803354,65743538812,40,4432566216,4432566216,31484256538,90142024476,-13044545967,2878528168,1500891096,6192556516]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r124,fg73r126,fg73r128,fg73r130,fg73r148,fg73r149,fg73r150,fg73r135,fg73r136,fg73r152,fg73r153],[4,6367408020,5552662684,453184839998,2683868215482,1883452496154,65743538812,4432566216,44325662378,480207853664,44325662378,-92830738291,2878528168,40,1500891096,38133105862,44325662378]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r36,fg73r147,fg73r123,fg73r124,fg73r154,fg73r128,fg73r140,fg73r149,fg73r150,fg73r135,fg73r136,fg73r152,fg73r155,fg73r156],[2,3183704010,2776331342,10673535918,58692997076,22162831298,32871769406,51719861562,22162831189,31980532842,-25177636403,1439264084,20,750445548,19066552931,738761036,62801277102]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r154,fg73r128,fg73r130,fg73r149,fg73r150,fg73r135,fg73r136,fg73r152,fg73r157],[4,6367408020,5552662684,109660955860,272552180244,137021397676,436,65743538812,22162831080,44325662378,169928216364,-26342244615,2878528168,40,1500891096,38133105862,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r154,fg73r128,fg73r140,fg73r129,fg73r149,fg73r150,fg73r135,fg73r136,fg73r152,fg73r155,fg73r166],[20,31837040100,27763313420,341669500025,274995992570,328717694060,307861025280,65658401140,488060118500,155969910750,-129662769665,14392640840,200,7504455480,34695618560,409690682,10466879517]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r128,fg73r130,fg73r149,fg73r150,fg73r135,fg73r136,fg73r152,fg73r161,fg73r172],[4,6367408020,5552662684,43172462620,183900855924,137021397676,11081415976,65743538812,44325662378,103439723124,-26342244615,2878528168,40,1500891096,38133105862,33244246620,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r154,fg73r128,fg73r140,fg73r129,fg73r149,fg73r150,fg73r135,fg73r136,fg73r152,fg73r155,fg73r173],[100,159185200500,138816567100,2249136275170,903970384585,1643588470300,2271986692590,903970379135,3591657339370,204171180315,-578534651545,71963204200,1000,37522277400,749156466235,16004292766,31400638551]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r123,fg73r124,fg73r154,fg73r128,fg73r140,fg73r129,fg73r149,fg73r150,fg73r135,fg73r136,fg73r152,fg73r155,fg73r177],[80,127348160400,111053253680,1872577176755,785977584770,1314870776240,2068794462480,785977580410,2998928425700,100535667150,-483761480270,57570563360,800,30017821920,662126450090,8616682406,31400638551]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r176,fg73r124,fg73r180,fg73r129,fg73r130,fg73r149,fg73r150,fg73r135,fg73r136,fg73r178],[4,6367408020,5552662684,140314116089,362132398991,120057048189,9565867095,10625122732,65743538812,2884427087,36584966733,164452702668,-25429658999,2878528168,40,1500891096,1548139129]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r183,fg73r140,fg73r184,fg73r185,fg73r152,fg73r186,fg73r156],[2,3183704010,2776331342,67558135690,111883791668,218,32871769406,20,62801277102,26595397405,738761036,35674338022,-25177636403,1439264084,41229384011,750445548,62801277102]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r130,fg73r184,fg73r185,fg73r152,fg73r186,fg73r157],[4,6367408020,5552662684,109660955860,272552180244,137021397676,436,65743538812,40,22162831080,44325662378,169928216364,-26342244615,2878528168,38133105862,1500891096,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r165,fg73r127,fg73r183,fg73r129,fg73r184,fg73r185,fg73r186,fg73r166],[20,31837040100,27763313420,328424326284,519606301014,114266200225,328717694060,200,314006385510,21130206212,160645053306,409690682,304408982635,-129662769665,14392640840,7504455480,10466879517]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r128,fg73r130,fg73r184,fg73r185,fg73r152,fg73r186,fg73r161,fg73r172],[4,6367408020,5552662684,43172462620,183900855924,137021397676,11081415976,65743538812,40,44325662378,103439723124,-26342244615,2878528168,38133105862,1500891096,33244246620,2216283108]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r183,fg73r140,fg73r184,fg73r185,fg73r152,fg73r186,fg73r173],[100,159185200500,138816567100,823988182352,3197274174007,628012781920,1643588470300,1000,2512051084080,1204167316046,16004292766,1626713708345,-578534651545,71963204200,1433456429530,37522277400,31400638551]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r36,fg73r147,fg73r123,fg73r124,fg73r125,fg73r154,fg73r128,fg73r183,fg73r140,fg73r184,fg73r185,fg73r152,fg73r186,fg73r177],[80,127348160400,111053253680,462413210962,2392442642837,628012779740,1314870776240,800,2198044698570,938213341996,8616682406,1269970328125,-483761480270,57570563360,1021162589420,30017821920,31400638551]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r147,fg73r123,fg73r176,fg73r124,fg73r125,fg73r180,fg73r129,fg73r130,fg73r184,fg73r185,fg73r178,fg73r186],[4,6367408020,5552662684,140314116089,362132398991,120057048189,9565867095,10625122732,65743538812,40,2884427087,36584966733,164452702668,-25429658999,2878528168,1548139129,1500891096]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r123,fg73r124,fg73r125,fg73r180,fg73r140,fg73r129,fg73r130,fg73r148,fg73r187,fg73r188,fg73r178,fg73r186],[4,6367408020,5552662684,239120918814,319631908063,30816112559,65743538812,40,2884427087,120057048189,36584966733,143202457204,10625122732,25429658999,2878528168,1548139129,1500891096]⟩,⟨[fg73r120,fg73r121,fg73r137,fg73r122,fg73r36,fg73r124,fg73r125,fg73r128,fg73r181,fg73r140,fg73r129,fg73r130,fg73r148,fg73r187,fg73r188,fg73r155,fg73r186],[4,6367408020,5552662684,265151379872,307100125664,65743538812,40,6192556516,12385113468,203509890916,19555435660,106047118980,9777717612,18954634255,2878528168,1477522072,1500891096]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r36,fg73r147,fg73r191,fg73r124,fg73r132,fg73r128,fg73r192,fg73r193,fg73r194,fg73r195,fg73r196,fg73r152,fg73r197,fg73r198],[2,3183704010,2776331342,67558135908,103232467690,62801277102,32871769406,20,26595397405,44325662218,738761036,1439264084,218,750445548,41229384011,28561374572,1154764348]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r36,fg73r147,fg73r124,fg73r132,fg73r128,fg73r135,fg73r192,fg73r193,fg73r194,fg73r195,fg73r196,fg73r152,fg73r199,fg73r200],[4,6367408020,5552662684,135116271816,206464935380,65743538812,40,53190794810,194082359264,88651324436,1477522072,2878528168,125602554640,1500891096,82458768022,125602554204,29091109855]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r203,fg73r135,fg73r192,fg73r194,fg73r195,fg73r204,fg73r205],[4,5552662684,22550985780,53426462184,12317076628,40,4432566216,54185854672,6192556516,22080357052,6367408020,151181460772,88651324436,2878528168,100968401384,6656459725,1500891096]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r203,fg73r135,fg73r192,fg73r149,fg73r206,fg73r205,fg73r195],[4,5552662684,22550985780,53426462184,12317076628,40,4432566216,54185854672,6192556516,22080357052,6367408020,151181460772,88651324436,1979124779,2878528168,1500891096,100968401384]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r192,fg73r149,fg73r206,fg73r207,fg73r195,fg73r208,fg73r205],[4,5552662684,22550985780,53426462184,12317076628,40,4432566216,54185854672,6192556516,22080357052,88651324436,1979124779,2878528168,151181460772,100968401384,-6367408020,1500891096]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r192,fg73r149,fg73r206,fg73r195,fg73r209,fg73r210,fg73r205],[4,5552662684,22550985780,53426462184,12317076628,40,4432566216,54185854672,6192556516,22080357052,88651324436,1979124779,2878528168,100968401384,-149058991432,2122469340,1500891096]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r192,fg73r149,fg73r206,fg73r195,fg73r211,fg73r212,fg73r205],[4,5552662684,22550985780,53426462184,12317076628,40,4432566216,54185854672,6192556516,22080357052,88651324436,1979124779,2878528168,100968401384,144814052752,6367408020,1500891096]⟩,⟨[fg73r189,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r203,fg73r135,fg73r192,fg73r213,fg73r214,fg73r215,fg73r216,fg73r133,fg73r205],[4,145599744216,53426462184,12317076628,40,4432566216,76266211724,6192556516,6367408020,28132702336,110731681488,78888044332,22080357052,6656459725,2878528168,5552662684,1500891096]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r123,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r217,fg73r192,fg73r218,fg73r219,fg73r197,fg73r220,fg73r221,fg73r222],[2,3183704010,37617737614,3992411433,28692355871,4179413535,20,2216283108,3096278258,22162831189,6707924604,1979124779,24328958070,28561375008,2776331342,1439264084,750445548]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r36,fg73r41,fg73r201,fg73r132,fg73r126,fg73r165,fg73r192,fg73r197,fg73r223,fg73r186,fg73r224,fg73r225,fg73r226,fg73r227],[3,4775556015,4164497013,160385581559,4166615699,53474269808,30,3324424662,4644417387,66488493327,42842062512,-9574772000,2158896126,1125668322,119962763375,66488493567,132709387011]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r9,fg73r124,fg73r132,fg73r126,fg73r165,fg73r197,fg73r223,fg73r186,fg73r224,fg73r225,fg73r226,fg73r228,fg73r229],[1,1591852005,1388165671,22162831109,14875553996,16435884703,10,1108141554,1548139129,14280687504,1264598484,719632042,375222774,22162831189,22162831189,39999997000,9237807471]⟩]
private theorem fg73k11:FQ.allOk 16 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r192,fg73r197,fg73r230,fg73r136,fg73r231,fg73r232,fg73r226],[4,6367408020,5552662684,78888044332,145599744216,53426462184,12317076628,40,4432566216,6192556516,110731681488,57122750016,1979124779,2878528168,1500891096,100968401384,88651324756]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r138,fg73r197,fg73r230,fg73r136,fg73r231,fg73r233,fg73r234,fg73r235],[4,6367408020,5552662684,88651324436,34868062728,53426462184,12317076628,40,4432566216,110731681488,57122750016,1979124779,2878528168,1500891096,22080356732,6192556516,100968401384]⟩]
private theorem fg73k12:FQ.allOk 16 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r189,fg73r190,fg73r36,fg73r147,fg73r236,fg73r191,fg73r124,fg73r132,fg73r237,fg73r128,fg73r203,fg73r192,fg73r194,fg73r195,fg73r196,fg73r152,fg73r238,fg73r198],[8,11105325368,1046036949593,1157097449842,31636826879,453544382316,131487077624,80,31636826879,88651324756,12734816040,208939475751,5757056336,50755341996,3001782192,76266211724,22771694447,21480663551]⟩,⟨[fg73r189,fg73r190,fg73r36,fg73r147,fg73r236,fg73r191,fg73r124,fg73r132,fg73r237,fg73r128,fg73r203,fg73r135,fg73r192,fg73r194,fg73r195,fg73r196,fg73r152,fg73r200],[2,2776331342,39485216540,72943265214,2216283108,45071012238,32871769406,20,2216283108,22162831189,3183704010,45543388894,46541945326,1439264084,35460529946,750445548,19066552931,322757724]⟩,⟨[fg73r189,fg73r190,fg73r36,fg73r147,fg73r236,fg73r191,fg73r124,fg73r132,fg73r237,fg73r128,fg73r192,fg73r193,fg73r194,fg73r195,fg73r196,fg73r152,fg73r239,fg73r208],[2,2776331342,45617613296,79559798556,1732146522,48944104926,32871769406,20,1732146522,23131104361,46057808740,161378862,1439264084,27714344570,750445548,23907918791,-30051018142,-3183704010]⟩,⟨[fg73r189,fg73r190,fg73r36,fg73r147,fg73r236,fg73r191,fg73r124,fg73r132,fg73r237,fg73r128,fg73r192,fg73r193,fg73r194,fg73r195,fg73r196,fg73r152,fg73r209,fg73r210],[2,2776331342,45617613296,79559798556,1732146522,48944104926,32871769406,20,1732146522,23131104361,46057808740,161378862,1439264084,27714344570,750445548,23907918791,-28989783472,1061234670]⟩,⟨[fg73r189,fg73r190,fg73r36,fg73r147,fg73r236,fg73r191,fg73r124,fg73r132,fg73r237,fg73r128,fg73r192,fg73r193,fg73r194,fg73r195,fg73r196,fg73r152,fg73r211,fg73r212],[2,2776331342,45617613296,79559798556,1732146522,48944104926,32871769406,20,1732146522,23131104361,46057808740,161378862,1439264084,27714344570,750445548,23907918791,26867314132,3183704010]⟩,⟨[fg73r189,fg73r190,fg73r236,fg73r191,fg73r124,fg73r132,fg73r237,fg73r128,fg73r203,fg73r192,fg73r194,fg73r195,fg73r196,fg73r152,fg73r240,fg73r241,fg73r228,fg73r198],[152,211001181992,22550985780,3988953464636,2498254474856,1520,22550985780,1684375170364,241961504760,3391301314348,109384070384,964351497924,57033861648,1449058022756,145886530428,2314194899684,2688698229652,408132607469]⟩,⟨[fg73r189,fg73r190,fg73r236,fg73r191,fg73r124,fg73r132,fg73r237,fg73r128,fg73r203,fg73r135,fg73r192,fg73r194,fg73r195,fg73r196,fg73r152,fg73r240,fg73r228,fg73r200],[38,52750295498,5637746445,418689641238,624563618714,380,5637746445,421093792591,60490376190,1157097449842,847825328587,27346017596,819636599402,14258465412,362264505689,36471632607,672174557413,42604029363]⟩,⟨[fg73r189,fg73r190,fg73r147,fg73r124,fg73r132,fg73r237,fg73r127,fg73r139,fg73r203,fg73r135,fg73r192,fg73r193,fg73r194,fg73r195,fg73r196,fg73r152,fg73r242,fg73r243],[1,1388165671,39779899278,16435884703,10,866073261,1340948102,24472052463,1591852005,15025509071,23028904370,80689431,719632042,13857172285,375222774,388407215,-22808806648,-866073261]⟩,⟨[fg73r189,fg73r190,fg73r36,fg73r147,fg73r191,fg73r124,fg73r132,fg73r126,fg73r237,fg73r244,fg73r139,fg73r203,fg73r135,fg73r192,fg73r194,fg73r195,fg73r196,fg73r245],[18,24986982078,251544712477,526910963539,125601476686,295845924654,180,3287737000,15110671843,22851367488,314895467648,28653336090,386651943918,421782327450,12953376756,307525491450,6754009932,1548139129]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r203,fg73r135,fg73r192,fg73r246,fg73r194,fg73r247,fg73r196],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,95511120300,1056101094972,82789467384,29092339761,43177922520,908715612456,22513366440]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r203,fg73r135,fg73r192,fg73r246,fg73r194,fg73r247,fg73r205],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,95511120300,1056101094972,82789467384,51605706201,43177922520,908715612456,22513366440]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r203,fg73r135,fg73r192,fg73r149,fg73r206,fg73r205,fg73r247],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,95511120300,1056101094972,82789467384,181139473761,43177922520,22513366440,908715612456]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r192,fg73r149,fg73r206,fg73r207,fg73r247,fg73r208,fg73r205],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,82789467384,181139473761,43177922520,1056101094972,908715612456,-95511120300,22513366440]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r192,fg73r149,fg73r206,fg73r247,fg73r209,fg73r210,fg73r205],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,82789467384,181139473761,43177922520,908715612456,-1024264054872,31837040100,22513366440]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r192,fg73r149,fg73r206,fg73r247,fg73r211,fg73r212,fg73r205],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,82789467384,181139473761,43177922520,908715612456,960589974672,95511120300,22513366440]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r132,fg73r237,fg73r202,fg73r128,fg73r138,fg73r244,fg73r203,fg73r192,fg73r213,fg73r214,fg73r248,fg73r216,fg73r187,fg73r205],[4,5552662684,35342271836,65743538812,40,4432566216,20650699840,6192556516,42317813236,4432566216,6367408020,113249608548,50755341996,20165717896,90142024476,2878528168,21680130471,1500891096]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r132,fg73r237,fg73r202,fg73r128,fg73r138,fg73r244,fg73r203,fg73r192,fg73r213,fg73r214,fg73r248,fg73r249,fg73r250,fg73r205],[4,5552662684,35342271836,65743538812,40,4432566216,20650699840,6192556516,42317813236,4432566216,6367408020,113249608548,50755341996,20165717896,90142024476,13044545967,2878528168,1500891096]⟩,⟨[fg73r189,fg73r190,fg73r9,fg73r124,fg73r132,fg73r237,fg73r202,fg73r128,fg73r138,fg73r244,fg73r203,fg73r192,fg73r213,fg73r214,fg73r248,fg73r251,fg73r206,fg73r205],[4,5552662684,35342271836,65743538812,40,4432566216,20650699840,6192556516,42317813236,4432566216,6367408020,113249608548,50755341996,20165717896,90142024476,13044545967,2878528168,1500891096]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r135,fg73r192,fg73r218,fg73r133,fg73r252,fg73r253,fg73r254,fg73r224],[2,3183704010,9296368111,28692355871,4179413535,20,2216283108,17796559225,3096278258,20336546637,72407026376,35029294107,1979124779,2776331342,1439264084,25242100346,25242100346,750445548]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r135,fg73r192,fg73r218,fg73r255,fg73r256,fg73r253,fg73r257,fg73r231],[2,3183704010,9296368111,28692355871,4179413535,20,2216283108,17796559225,3096278258,20336546637,72407026376,35029294107,1979124779,2776331342,1439264084,25242100346,25242100346,750445548]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r192,fg73r218,fg73r197,fg73r255,fg73r221,fg73r253,fg73r258,fg73r231],[2,3183704010,9296368111,28692355871,4179413535,20,2216283108,17796559225,3096278258,20336546637,35029294107,1979124779,28561375008,2776331342,1439264084,25242100346,25242100346,750445548]⟩,⟨[fg73r189,fg73r121,fg73r36,fg73r236,fg73r41,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r135,fg73r192,fg73r259,fg73r260,fg73r184,fg73r133,fg73r261,fg73r205],[12,19102224060,730193650992,151274201994,16666462796,213897079232,120,13297698648,18577669548,88651324756,308482803452,265953973308,290912021294,-239925526750,94410299011,16657988052,8635584504,4502673288]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r36,fg73r236,fg73r41,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r135,fg73r192,fg73r260,fg73r223,fg73r186,fg73r224,fg73r262],[12,19102224060,16657988052,730193650992,442186223288,16666462796,213897079232,120,13297698648,18577669548,88651324756,890306846040,265953973308,-530837548044,94410299011,8635584504,4502673288,581824042588]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r135,fg73r192,fg73r260,fg73r223,fg73r186,fg73r224,fg73r226,fg73r242,fg73r243],[20,31837040100,27763313420,415660133052,166163909536,162553784524,200,22162831080,30962782580,320196658224,443256622180,-302905204152,60379824587,14392640840,7504455480,443256623780,-293471820276,-302905204152]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r138,fg73r135,fg73r192,fg73r260,fg73r223,fg73r186,fg73r224,fg73r234,fg73r263],[20,31837040100,27763313420,415660133052,166163909536,162553784524,200,22162831080,321068311004,122188312776,320196658224,27596489128,-302905204152,60379824587,14392640840,7504455480,30962782580,302905204152]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r135,fg73r192,fg73r260,fg73r264,fg73r133,fg73r151,fg73r265],[60,95511120300,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,960589974672,82789467384,-908715612456,181139473761,83289940260,43177922520,22513366440]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r236,fg73r124,fg73r132,fg73r126,fg73r165,fg73r135,fg73r266,fg73r260,fg73r230,fg73r136,fg73r231,fg73r267,fg73r268,fg73r228,fg73r226],[4,6367408020,5552662684,22550986100,6241322828,40,4432566216,6192556516,47481438168,29751107992,-52302094092,10696140461,2878528168,1500891096,118402432428,132200676992,40995556032,88651324756]⟩,⟨[fg73r189,fg73r121,fg73r147,fg73r124,fg73r132,fg73r244,fg73r269,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r273,fg73r274,fg73r112,fg73r228],[36,57306672180,278496034584,591691849308,360,202203237876,909628194584,2726146825596,2327885623000,-436545681255,49973964156,25906753512,13508019864,39893095944,1906955594228,103839375132,1901480081840,959300619540]⟩,⟨[fg73r189,fg73r121,fg73r124,fg73r132,fg73r237,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r273,fg73r112,fg73r228,fg73r226,fg73r275,fg73r276],[158,251512616790,2596869783074,1580,136132697176,330901038956,2918150703544,447982339689,219330176018,113701862636,59285198292,38953668356,3832628354178,6672553604128,6319999526000,3112190644302,88791308958,5099485008934]⟩,⟨[fg73r189,fg73r121,fg73r36,fg73r124,fg73r132,fg73r237,fg73r127,fg73r244,fg73r135,fg73r260,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r273,fg73r277,fg73r278],[316,503025233580,10904078174124,5193739566148,3160,272265394352,64763015625600,23544077226124,41251853045160,-22882275148212,-1653777825089,438660352036,227403725272,118570396584,77907336712,7665256708356,177582617916,33743047243992]⟩,⟨[fg73r189,fg73r121,fg73r124,fg73r132,fg73r269,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r273,fg73r279,fg73r228,fg73r226,fg73r276,fg73r280],[6,9551112030,98615308218,60,136132697176,441642338148,424438012616,22631859073,8328994026,4317792252,2251336644,6648849324,302353930450,368842424344,239999982000,66488493894,381557890462,17306562522]⟩,⟨[fg73r189,fg73r121,fg73r124,fg73r132,fg73r269,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r273,fg73r281,fg73r279,fg73r228,fg73r226,fg73r276,fg73r282],[6,9551112030,98615308218,60,29751107992,89253323976,145186341008,59200530355,8328994026,4317792252,2251336644,162728094646,6648849324,295705081780,239999982000,132976987134,261878602630,9288834774]⟩]
private theorem fg73k13:FQ.allOk 17 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r189,fg73r121,fg73r124,fg73r132,fg73r237,fg73r192,fg73r260,fg73r283,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r226,fg73r284,fg73r285,fg73r286],[2030,3231459570150,33364845947090,20300,8035834033974,81199993910000,25238108277214,5485669240758,101408689150580,14638629579483,2817976312130,1460853045260,761702231220,3440454848648,10585998827190,9226761528002,10619096962722,268943594011694]⟩,⟨[fg73r189,fg73r121,fg73r36,fg73r124,fg73r132,fg73r237,fg73r192,fg73r260,fg73r283,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r287,fg73r226,fg73r288],[32,50939264160,2586298478948,525948310496,320,23075416696,3866298382948,85000981856,844292723756,4004154858864,-951148016815,44421301472,23028225344,12007128768,12385113032,1383501358092,585359467728,2990842979292]⟩,⟨[fg73r189,fg73r121,fg73r36,fg73r124,fg73r132,fg73r237,fg73r192,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r287,fg73r226,fg73r284,fg73r286],[512,815028226560,10432199124,8415172967936,5120,1213499390892,20490430663124,2204308433452,11720328868952,2300705748897,710740823552,368451605504,192114060288,198161808512,6938752701864,9365751483648,844292723756,28977150193124]⟩,⟨[fg73r189,fg73r121,fg73r36,fg73r124,fg73r132,fg73r192,fg73r260,fg73r283,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r287,fg73r226,fg73r289,fg73r288],[32,50939264160,3716993897052,525948310496,320,4996993801052,61925565160,1213499390892,5434830694016,-1429962913257,44421301472,23028225344,12007128768,12385113032,1798858858620,585359467728,23075416696,5090705898628]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r9,fg73r124,fg73r132,fg73r237,fg73r192,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r287,fg73r226,fg73r286],[4,6367408020,6677538460,204395642479,65743538812,40,2884427087,159999988000,10625122732,78372995480,13027235985,5552662684,2878528168,1500891096,1548139129,67401079292,73169933466,153827579936]⟩,⟨[fg73r189,fg73r121,fg73r36,fg73r124,fg73r132,fg73r237,fg73r202,fg73r192,fg73r260,fg73r283,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r288,fg73r268],[16,25469632080,140231441064,262974155248,160,11537708348,292679733864,780231393064,42500490928,191562802196,1079743190704,-187344558805,22210650736,11514112672,6003564384,6192556516,342503691236,461167119364]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r9,fg73r124,fg73r132,fg73r237,fg73r138,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r272,fg73r233,fg73r263,fg73r286],[8,12734816040,198552894336,88791308958,131487077624,80,5768854174,319999976000,-46150833828,21943832376,42904741793,11105325368,5757056336,3001782192,3096278258,173660109068,67401079292,375056239164]⟩,⟨[fg73r189,fg73r121,fg73r124,fg73r132,fg73r128,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r152,fg73r290,fg73r112,fg73r228,fg73r273,fg73r291,fg73r288],[2,3183704010,32871769406,20,22162831189,14875553996,58312483000,-4908580030,2776331342,1439264084,750445548,19066552931,14875553996,133277986584,65124440004,74076770210,2216283108,11275493050]⟩,⟨[fg73r189,fg73r121,fg73r147,fg73r236,fg73r124,fg73r132,fg73r128,fg73r197,fg73r133,fg73r250,fg73r270,fg73r271,fg73r152,fg73r292,fg73r112,fg73r228,fg73r273,fg73r286],[2,3183704010,16790837276,11081415540,32871769406,20,22162831189,28561375008,2776331342,1439264084,2529196968,750445548,19066552931,1108141554,44325662436,63209156724,44325662218,62801277102]⟩,⟨[fg73r189,fg73r121,fg73r9,fg73r124,fg73r132,fg73r128,fg73r192,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r152,fg73r293,fg73r292,fg73r228,fg73r287],[4,6367408020,99395312480,65743538812,40,44325662378,132976987032,73882692642,204888135300,-26342244615,5552662684,2878528168,1500891096,38133105862,51719861562,2216283108,27023000968,96045524158]⟩,⟨[fg73r189,fg73r121,fg73r147,fg73r124,fg73r132,fg73r165,fg73r192,fg73r260,fg73r294,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r292,fg73r242,fg73r243,fg73r226],[12,19102224060,85996159192,197230616436,120,18577669548,265953973308,125602553768,251205108844,422573357584,-79026733845,16657988052,8635584504,4502673288,6648849324,-876770603876,59114060528,265953974268]⟩,⟨[fg73r189,fg73r121,fg73r295,fg73r236,fg73r124,fg73r132,fg73r128,fg73r269,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r152,fg73r296,fg73r297,fg73r228],[12,19102224060,424505242513,654,197230616436,120,132976987134,192091047662,509784649092,422573357584,-79026733845,16657988052,8635584504,4502673288,114399317586,205532096841,6648849324,818509047321]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r36,fg73r124,fg73r132,fg73r128,fg73r192,fg73r269,fg73r260,fg73r197,fg73r270,fg73r133,fg73r250,fg73r271,fg73r152,fg73r298,fg73r299],[12,19102224060,91306489448,728926150524,197230616436,120,132976987134,1208926114524,369393696956,1041692596320,777178654864,-145515227085,16657988052,8635584504,4502673288,114399317586,132976987788,13297698648]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r36,fg73r124,fg73r132,fg73r237,fg73r244,fg73r192,fg73r269,fg73r260,fg73r294,fg73r197,fg73r251,fg73r300,fg73r272,fg73r205],[4,6367408020,5552662684,18653355259,72696387693,65743538812,40,2884427087,24389977822,133821903279,53198811370,145831579020,18621123648,135990662576,25429658999,2878528168,1548139129,1500891096]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r36,fg73r236,fg73r124,fg73r132,fg73r128,fg73r192,fg73r260,fg73r294,fg73r197,fg73r251,fg73r300,fg73r152,fg73r290,fg73r292,fg73r205],[12,19102224060,16657988052,704778285492,26882098664,197230616436,120,132976987134,437946291692,125602553768,165208949652,422573357584,79026733845,8635584504,114399317586,85996159192,6648849324,4502673288]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r295,fg73r124,fg73r132,fg73r128,fg73r192,fg73r269,fg73r260,fg73r294,fg73r283,fg73r197,fg73r251,fg73r300,fg73r152,fg73r297,fg73r205],[12,19102224060,16657988052,218973145672,197230616436,120,132976987134,411064193028,91134670898,206915519454,50478189363,50478188055,422573357584,79026733845,8635584504,114399317586,6648849324,4502673288]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r36,fg73r124,fg73r132,fg73r128,fg73r192,fg73r269,fg73r260,fg73r197,fg73r251,fg73r300,fg73r152,fg73r298,fg73r299,fg73r205],[12,19102224060,16657988052,91306489448,728926150524,197230616436,120,132976987134,1208926114524,369393696956,1041692596320,777178654864,145515227085,8635584504,114399317586,132976987788,13297698648,4502673288]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r36,fg73r124,fg73r132,fg73r237,fg73r244,fg73r192,fg73r269,fg73r260,fg73r294,fg73r197,fg73r206,fg73r301,fg73r272,fg73r205],[4,6367408020,5552662684,18653355259,72696387693,65743538812,40,2884427087,24389977822,133821903279,53198811370,145831579020,18621123648,135990662576,2878528168,25429658999,1548139129,1500891096]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r36,fg73r236,fg73r124,fg73r132,fg73r128,fg73r192,fg73r260,fg73r294,fg73r197,fg73r206,fg73r301,fg73r152,fg73r290,fg73r292,fg73r205],[12,19102224060,16657988052,704778285492,26882098664,197230616436,120,132976987134,437946291692,125602553768,165208949652,422573357584,8635584504,79026733845,114399317586,85996159192,6648849324,4502673288]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r147,fg73r124,fg73r132,fg73r128,fg73r192,fg73r269,fg73r260,fg73r294,fg73r283,fg73r197,fg73r206,fg73r301,fg73r152,fg73r297,fg73r205],[12,19102224060,16657988052,218973145672,197230616436,120,132976987134,192091047356,91134670898,206915519454,50478189363,50478188055,422573357584,8635584504,79026733845,114399317586,6648849324,4502673288]⟩,⟨[fg73r189,fg73r121,fg73r190,fg73r122,fg73r36,fg73r124,fg73r132,fg73r128,fg73r192,fg73r269,fg73r260,fg73r197,fg73r206,fg73r301,fg73r152,fg73r298,fg73r299,fg73r205],[12,19102224060,16657988052,91306489448,728926150524,197230616436,120,132976987134,1208926114524,369393696956,1041692596320,777178654864,8635584504,145515227085,114399317586,132976987788,13297698648,4502673288]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r192,fg73r260,fg73r239,fg73r208,fg73r151,fg73r265,fg73r302],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,82789467384,-908715612456,-1056101094972,-95511120300,43177922520,22513366440,181139473761]⟩,⟨[fg73r189,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r192,fg73r260,fg73r239,fg73r208,fg73r151,fg73r265,fg73r303,fg73r133],[60,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,82789467384,-908715612456,-1056101094972,-95511120300,43177922520,22513366440,181139473761,83289940260]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r124,fg73r132,fg73r237,fg73r244,fg73r192,fg73r269,fg73r260,fg73r294,fg73r239,fg73r208,fg73r151,fg73r265,fg73r304,fg73r272],[4,5552662684,18653355259,72696387693,65743538812,40,2884427087,24389977822,133821903279,53198811370,145831579020,18621123648,129623254556,-6367408020,2878528168,1500891096,25429658999,1548139129]⟩,⟨[fg73r189,fg73r190,fg73r295,fg73r36,fg73r124,fg73r132,fg73r128,fg73r192,fg73r260,fg73r294,fg73r239,fg73r208,fg73r151,fg73r265,fg73r304,fg73r152,fg73r293,fg73r292],[12,16657988052,85996159192,581200301236,197230616436,120,132976987134,292836071972,125602553768,192091048316,403471133524,-19102224060,8635584504,4502673288,79026733845,114399317586,59114060528,6648849324]⟩,⟨[fg73r189,fg73r190,fg73r147,fg73r124,fg73r132,fg73r128,fg73r192,fg73r269,fg73r260,fg73r294,fg73r283,fg73r239,fg73r208,fg73r151,fg73r265,fg73r304,fg73r152,fg73r297],[12,16657988052,218973145672,197230616436,120,132976987134,192091047356,91134670898,206915519454,50478189363,50478188055,403471133524,-19102224060,8635584504,4502673288,79026733845,114399317586,6648849324]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r124,fg73r132,fg73r128,fg73r192,fg73r269,fg73r260,fg73r239,fg73r208,fg73r151,fg73r265,fg73r304,fg73r152,fg73r298,fg73r299],[12,16657988052,91306489448,728926150524,197230616436,120,132976987134,1208926114524,369393696956,1041692596320,758076430804,-19102224060,8635584504,4502673288,145515227085,114399317586,132976987788,13297698648]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r192,fg73r260,fg73r209,fg73r210,fg73r151,fg73r265,fg73r305],[60,83289940260,1246980399156,76691685452,465458988676,498491728608,487661353572,600,66488493240,92888347740,443256623780,82789467384,-908715612456,-1024264054872,31837040100,43177922520,22513366440,181139473761]⟩,⟨[fg73r189,fg73r122,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r192,fg73r269,fg73r260,fg73r294,fg73r209,fg73r210,fg73r151,fg73r265,fg73r133],[42,957418033831,79895197353,602539473291,87767684235,420,46541945268,65021843418,310279636646,65621795714,92200922967,-113572065098,238256926175,-40730803036,22285928070,30224545764,15759356508,58302958182]⟩,⟨[fg73r189,fg73r190,fg73r295,fg73r36,fg73r236,fg73r124,fg73r132,fg73r165,fg73r237,fg73r244,fg73r192,fg73r269,fg73r260,fg73r209,fg73r210,fg73r151,fg73r265,fg73r306],[12,16657988052,205675447024,219181034158,31027963730,197230616436,120,18577669548,13297698648,88651324756,610529673402,125602554422,270426073428,197075363176,6367408020,8635584504,4502673288,39133637901]⟩,⟨[fg73r189,fg73r190,fg73r122,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r203,fg73r192,fg73r269,fg73r260,fg73r294,fg73r212,fg73r151,fg73r265],[42,58302958182,957418033831,79895197353,602539473291,87767684235,420,46541945268,65021843418,310279636646,3841053104,65621795714,92200922967,-113572065098,238256926175,63016731106,30224545764,15759356508]⟩]
private theorem fg73k14:FQ.allOk 17 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r189,fg73r121,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r135,fg73r192,fg73r218,fg73r133,fg73r252,fg73r307,fg73r308,fg73r224],[30,47755560150,442350725817,219485316487,232729494338,430385338065,62691203025,300,33244246620,46444173870,221628311890,480294987336,222534207453,181139473761,41644970130,21588961260,113589451557,113589451557,11256683220]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r135,fg73r192,fg73r218,fg73r255,fg73r256,fg73r307,fg73r309,fg73r231],[30,47755560150,442350725817,219485316487,232729494338,430385338065,62691203025,300,33244246620,46444173870,221628311890,480294987336,222534207453,181139473761,41644970130,21588961260,113589451557,113589451557,11256683220]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r135,fg73r192,fg73r218,fg73r255,fg73r221,fg73r307,fg73r310,fg73r231],[30,47755560150,442350725817,219485316487,232729494338,430385338065,62691203025,300,33244246620,46444173870,221628311890,480294987336,222534207453,181139473761,41644970130,21588961260,113589451557,113589451557,11256683220]⟩,⟨[fg73r189,fg73r121,fg73r122,fg73r9,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r127,fg73r217,fg73r192,fg73r218,fg73r311,fg73r197,fg73r221,fg73r307,fg73r222],[6,9551112030,11300765894,38798989175,33315976104,86077067613,12538240605,60,6648849324,9288834774,58874963338,95925975236,121676220760,17042699705,8328994026,19052172816,4317792252,8328994026,2251336644]⟩,⟨[fg73r189,fg73r122,fg73r124,fg73r201,fg73r132,fg73r126,fg73r202,fg73r128,fg73r138,fg73r203,fg73r192,fg73r312,fg73r313,fg73r207,fg73r314,fg73r315,fg73r253,fg73r258,fg73r316],[1,5637746445,13356615546,3079269157,10,1108141554,7908717223,1548139129,11157835708,1591852005,16525084664,1979124779,1388165671,4501193881,375222774,719632042,10462154047,8323542828,2158896126]⟩,⟨[fg73r189,fg73r122,fg73r9,fg73r124,fg73r201,fg73r132,fg73r126,fg73r127,fg73r128,fg73r317,fg73r203,fg73r192,fg73r218,fg73r207,fg73r314,fg73r315,fg73r253,fg73r318,fg73r316],[2,27806655470,20336546637,28692355871,4179413535,20,2216283108,713728134,3096278258,38846833996,3183704010,55365840744,1979124779,9002387762,750445548,1439264084,1500891096,2776331342,4317792252]⟩]
private theorem fg73k15:FQ.allOk 18 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r189,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r203,fg73r192,fg73r218,fg73r133,fg73r311,fg73r207,fg73r319,fg73r320,fg73r307,fg73r321],[30,442350725817,219485316487,232729494338,430385338065,62691203025,300,33244246620,46444173870,221628311890,47755560150,222534207453,181139473761,15335768793,26309201337,528050547486,11256683220,21588961260,48822567777,64766883780]⟩,⟨[fg73r189,fg73r122,fg73r9,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r217,fg73r203,fg73r192,fg73r218,fg73r311,fg73r207,fg73r319,fg73r320,fg73r307,fg73r322],[18,158919257816,27401393695,101005820242,258231202839,37614721815,180,19946547972,27866504322,52974187526,120004199412,28653336090,240011702146,69138792267,24986982078,235001497626,6754009932,12953376756,38495001942,38860130268]⟩,⟨[fg73r189,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r203,fg73r192,fg73r218,fg73r311,fg73r207,fg73r323,fg73r315,fg73r322,fg73r324,fg73r307],[6,84642093085,40069011219,40803820750,86077067613,12538240605,60,6648849324,9288834774,44325662378,9551112030,48334893569,34313868713,8328994026,112136646414,2251336644,4317792252,4785065098,282391810,21282370782]⟩,⟨[fg73r189,fg73r122,fg73r36,fg73r236,fg73r124,fg73r201,fg73r132,fg73r126,fg73r165,fg73r244,fg73r217,fg73r203,fg73r192,fg73r218,fg73r311,fg73r207,fg73r323,fg73r315,fg73r325,fg73r307],[18,253926279255,101066773265,141551722642,258231202839,37614721815,180,19946547972,27866504322,113836726742,28710390588,28653336090,145004680707,102941606139,24986982078,336409939242,6754009932,12953376756,13508019864,63847112346]⟩]
private theorem fg73k16:FQ.allOk 19 fg73c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x154r14:MixRules62 .psi 64 ⟨31311438699,14875553996,-39999997000,4179413535,27221225125,-17837169011,-5058393936,0,1591852005,40000000120,1108141554,1548139129,-14280687504,10,1388165671,0,719632042⟩ 375222774:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pos un ut ezr erz kwz z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.pay.pos un ut ezr erz kwz z0x1 z0x3 d0x3 d0x4
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az z0x0 z0x1 d0x1 d1x0 d2x0
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x1 d1x0 d2x0 d3x1
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d4x0)
       ·exact False.elim (FQ.f3 fg73k2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d3x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d3x3 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d6x0
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d3x3 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0
        ·rcases alignedPay with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d3x3 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d6x0
        ·rcases alignedPay with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d3x3 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d6x0
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d5x0)
        ·exact False.elim (FQ.f3 fg73k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d3x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·rcases splitGap53 h.modT (by decide) (34) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ezr erz az z0x0 z0x1 d0x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d3x0
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.pos ut erz az z0x0 z0x1 d0x1 d0x2 d1x0 d2x0
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x1 d0x2 d1x0 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.limit ut ez ezr z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut erz z0x0 z0x1 d0x1 d0x2 d1x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.limit ut ez ezr z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.limit ut ez ezr z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.pay.floor ezr erz z0x0 z0x1 d0x1 d0x2 d2x1
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut rb ez z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un rb ezr z0x0 z0x1 d1x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut rb ez z0x0 z0x1 d0x0 d1x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut rb ez z0x0 z0x1 d0x0 d1x1 d2x3
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az z0x0 z0x1 d1x1 d2x1
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut av ez ezr erz az z0x0 z0x1 d0x0 d1x1
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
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
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 p (2509) with d3x0|d3x0
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 0 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm ie z0x1 d0x0 d1x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 1 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm hg ie z0x1 d0x0 d1x1 d2x0 d4x0
      ·rcases step53 w (-646) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.cz ut ie lf z0x1 d0x0 d1x1 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut hg ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 2 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x1 d2x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 3 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x1 d2x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 4 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x1 d2x0 d5x0 d5x1
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 5 ζ h.q.hL h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm ie z0x1 d0x0 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 6 ζ h.q.hL h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm hg ie z0x1 d0x0 d1x1 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 7 ζ h.q.hL h.q.hv.2 h.bi h.cz h.pay.floor un uk cm hg ie lf z0x1 d0x0 d1x1 d2x0 d5x0 d5x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 8 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.cz h.pay.pos h.pay.floor av uk cm hg ie z0x1 d0x0 d1x1 d2x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 23 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
    ·exact False.elim (FQ.f3 fg73k2 1 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 2 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 9 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 10 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x2
    ·exact False.elim (FQ.f3 fg73k2 1 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 2 z0x0 d1x0)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 24 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 11 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d1x2 d2x0
    ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d1x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d0x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 25 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 26 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 27 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d0x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 12 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 13 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 14 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 fg73k2 6 z0x0 d0x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 7 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 6 z0x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 28 ζ h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 fg73k2 8 d0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 9 d0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 10 d0x0 d1x1)
    ·exact False.elim (FQ.f3 fg73k2 11 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 15 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 fg73k2 12 z0x0 d0x0)
   ·exact False.elim (FQ.f3 fg73k2 13 z0x0 d0x1)
   ·exact False.elim (FQ.f3 fg73k2 14 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 16 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 fg73k2 15 z0x0 d0x0)
   ·exact False.elim (FQ.f3 fg73k2 16 z0x0 d0x1)
   ·exact False.elim (FQ.f3 fg73k2 17 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 17 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 18 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 fg73k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 19 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 fg73k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 20 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 fg73k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 29 ζ h.q.hc h.q.he.1 h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur ie hs rv g0x0 wax0 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k16 0 ζ h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k16 1 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k16 2 ζ h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 4 ζ h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv cm ie hk lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k16 3 ζ h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k15 5 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos un ut ue cm ie hs g0x0 y2 y d0x0 d1x0 d2x0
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
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 fg73k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 fg73k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 21 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (57) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 d0x1 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (35) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 30 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 23 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 24 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos um uv hg ie high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 25 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (FQ.f8 fg73k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 26 ζ h.q.hc h.q.hL h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact False.elim (FQ.f9 fg73k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d4x2)
      ·exact False.elim (FQ.f6 fg73k4 0 h.q.he.2 hg high.eq wax0 d1x0 d3x1 d3x3)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d1x0 d2x0
     ·rcases step53 r (46) with d3x0|d3x0
      ·exact False.elim (FQ.f9 fg73k7 1 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos uv g0x0 wax0 wax2 d0x2 d2x0 d2x1 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (23) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact False.elim (FQ.f6 fg73k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 27 ζ h.q.hc h.q.hv.2 h.bi h.cz av lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d6x4)
       ·rcases step53 p (27) with d5x0|d5x0
        ·rcases step53 r (42) with d6x0|d6x0
         ·exact False.elim (FQ.f6 fg73k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 T (99) with d9x0|d9x0
            ·rcases step53 p (15) with d10x0|d10x0
             ·exact False.elim (FQ.f11 fg73k8 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d2x1 d3x0 d6x0 d9x0 d10x0)
             ·rcases splitGap53 h.modT (by decide) (24) with d11x0|d11x0
              ·exact False.elim (FQ.f11 fg73k8 1 h.q.hv.1 un ie lm high.eq g0x0 wax0 d2x1 d3x0 d5x0 d6x0 d11x0)
              ·exact False.elim (FQ.f2 fg73k1 3 un d9x0 d11x0)
            ·rcases step53 k (52) with d10x0|d10x0
             ·exact False.elim (FQ.f8 fg73k6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 28 ζ h.q.hc h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0
           ·exact False.elim (FQ.f6 fg73k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
          ·exact False.elim (FQ.f2 fg73k1 4 un d4x0 d7x4)
        ·rcases step53 w (85) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 29 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor un av hg high.eq wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d6x0
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 k (52) with d9x0|d9x0
            ·exact False.elim (FQ.f8 fg73k6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0)
            ·rcases step53 T (96) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 30 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 31 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x2 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0 d10x0
           ·exact False.elim (FQ.f6 fg73k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
          ·exact False.elim (FQ.f2 fg73k1 4 un d4x0 d7x4)
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (48) with d5x0|d5x0
        ·rcases step53 T (84) with d6x0|d6x0
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact False.elim (FQ.f11 fg73k8 2 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d2x1 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 0 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 1 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 2 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d7x0
        ·rcases step53 k (53) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 3 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d6x0
       ·rcases step53 k (53) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exact False.elim (FQ.f9 fg73k7 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0)
         ·rcases step53 r (44) with d7x0|d7x0
          ·exact False.elim (FQ.f7 fg73k5 0 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 5 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d4x2 d5x0
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (FQ.f6 fg73k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact False.elim (FQ.f5 fg73k3 0 h.q.ha hg high.eq d1x1 d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·rcases step53 p (158) with d6x0|d6x0
         ·exact False.elim (FQ.f9 fg73k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d1x1 d1x3 d5x0 d6x0)
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 7 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d3x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 8 ζ h.q.hc h.q.hv.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x2 d1x0 d1x3 d3x0 d4x0 d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 9 ζ h.q.hc h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 10 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d4x0 d4x1 d4x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 11 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 fg73k4 4 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 15 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 18 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 19 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 21 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 22 ζ h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 23 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 24 ζ h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 25 ζ h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 26 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 26 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 27 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 28 ζ h.q.he.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 29 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k14 30 ζ h.q.hL h.q.he.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie lm high.eq high.w2 g0x1 y y2

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
