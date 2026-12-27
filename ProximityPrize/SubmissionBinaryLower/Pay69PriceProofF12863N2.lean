import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def fg73r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def fg73r9:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def fg73r11:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def fg73r12:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def fg73r13:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def fg73r14:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r15:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fg73r16:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r17:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r18:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r19:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def fg73r20:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def fg73r21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def fg73r22:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fg73r23:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 4)
private noncomputable def fg73r24:FQ.R:=.le (.v 3) (.k 360)
private noncomputable def fg73r25:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r26:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r28:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def fg73r29:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def fg73r30:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def fg73r31:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def fg73r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def fg73r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def fg73r34:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r35:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r36:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r37:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r38:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r39:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r40:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r41:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r42:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r44:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def fg73r45:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def fg73r46:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def fg73r47:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r48:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r49:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r50:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r51:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def fg73r52:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r53:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def fg73r55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r57:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r58:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fg73r59:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def fg73r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def fg73r61:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def fg73r62:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r63:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def fg73r64:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def fg73r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def fg73r66:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def fg73r67:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r68:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r69:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def fg73r70:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def fg73r71:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def fg73r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 512))
private noncomputable def fg73r73:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fg73r74:FQ.R:=.le (.v 3) (.k 333)
private noncomputable def fg73r75:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r76:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r77:FQ.R:=.eq (.v 4) (.k 512)
private noncomputable def fg73r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 512))
private noncomputable def fg73r79:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (4) (.v 8))) (.mul (10) (.v 2))) (.mul (48) (.v 1))) (.k 28)) (.v 9)
private noncomputable def fg73r80:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 6) (.v 0))
private noncomputable def fg73r81:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 2))) (.mul (4) (.k 170))
private noncomputable def fg73r82:FQ.R:=.le (.v 9) (.k 658)
private noncomputable def fg73r83:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r84:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def fg73r85:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def fg73r86:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def fg73r87:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r88:FQ.R:=.eq (.v 5) (.k 512)
private noncomputable def fg73r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def fg73r90:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def fg73r91:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 170))
private noncomputable def fg73r92:FQ.R:=.le (.v 10) (.k 658)
private noncomputable def fg73r93:FQ.R:=.le (.v 8) (.k 426)
private noncomputable def fg73r94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (330308591) (.sub (.v 0) (.v 1))) (.mul (260175610) (.v 1))) (.mul (-358389192) (.v 2))) (.mul (76160308) (.v 3))) (.mul (217995206) (.sub (.v 4) (.v 5)))) (.mul (-294139514) (.v 6))) (.mul (-23957575) (.sub (.v 7) (.v 5)))) (.mul (51482554) (.v 8))) (.mul (5968076) (.v 9))) (.mul (8931342) (.v 10))) (.mul (45598077) (.v 11))) (.mul (11685848) (.v 12))) (.mul (4843979) (.v 13))) (.mul (2994697) (.v 14))) (.k 0)
private noncomputable def fg73r95:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r96:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r97:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r98:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r99:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r100:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r101:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r102:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r103:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r104:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r105:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r106:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r107:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r108:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r109:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def fg73r110:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def fg73r111:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r112:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r113:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r114:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r116:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r117:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r118:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 2)))
private noncomputable def fg73r119:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r120:FQ.R:=.le (.mul (512) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r121:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r122:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def fg73r123:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r124:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r125:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r126:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r127:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r128:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r129:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r130:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r131:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r132:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r133:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r134:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r135:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r136:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r137:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r138:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fg73r139:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r140:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r142:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def fg73r143:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r144:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r145:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r146:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def fg73r147:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def fg73r148:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r149:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fg73r150:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r151:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r152:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r153:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r154:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r155:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r156:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r158:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r159:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r161:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r162:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r163:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def fg73r164:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r165:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r166:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r168:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r169:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fg73r170:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fg73r171:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def fg73r172:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (330308591) (.sub (.v 0) (.v 1))) (.mul (260175610) (.v 1))) (.mul (-358389192) (.v 2))) (.mul (76160308) (.v 3))) (.mul (217995206) (.sub (.v 4) (.v 5)))) (.mul (-294139514) (.v 6))) (.mul (-23957575) (.sub (.v 7) (.v 5)))) (.mul (51482554) (.v 8))) (.mul (588284029) (.v 6))) (.mul (5968076) (.v 9))) (.mul (8931342) (.v 10))) (.mul (-151110234) (.v 11))) (.mul (45598077) (.v 12))) (.mul (11685848) (.v 13))) (.mul (4843979) (.v 14))) (.mul (2994697) (.v 15))) (.k 0)
private noncomputable def fg73r173:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def fg73r174:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def fg73r175:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def fg73r176:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def fg73r177:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r178:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def fg73r179:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r180:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r181:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fg73r182:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r183:FQ.R:=.le (.mul (-15) (.k 512)) (.v 15)
private noncomputable def fg73r184:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r185:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r186:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def fg73r187:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def fg73r188:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def fg73r189:FQ.R:=.le (.mul (30) (.k 512)) (.v 15)
private noncomputable def fg73r190:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def fg73r191:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def fg73r192:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r193:FQ.R:=.le (.v 7) (.k 666)
private noncomputable def fg73r194:FQ.R:=.le (.add (.k 666) (.k 1)) (.v 7)
private noncomputable def fg73r195:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r196:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r197:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r198:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r199:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def fg73r200:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def fg73r201:FQ.R:=.le (.mul (-10) (.k 512)) (.v 15)
private noncomputable def fg73r202:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r203:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def fg73r204:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def fg73r205:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def fg73r206:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def fg73r207:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def fg73r208:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def fg73r209:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def fg73r210:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def fg73r211:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def fg73r212:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def fg73r213:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def fg73r214:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def fg73r215:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def fg73r216:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r217:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def fg73r218:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r219:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def fg73r220:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fg73r221:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r222:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def fg73r223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def fg73r224:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def fg73r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def fg73r226:FQ.R:=.le (.mul (-13) (.k 512)) (.v 15)
private noncomputable def fg73r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def fg73r228:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fg73r229:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 179))
private noncomputable def fg73r230:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r231:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r232:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def fg73r233:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r234:FQ.R:=.le (.add (.k 360) (.k 1)) (.v 4)
private noncomputable def fg73r235:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r236:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fg73r237:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r238:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def fg73r239:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def fg73r240:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def fg73r241:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 170))
private noncomputable def fg73r242:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def fg73r243:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r244:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r245:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def fg73r246:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r247:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 171))
private noncomputable def fg73r248:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r249:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def fg73r250:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fg73r251:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r252:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r253:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fg73r254:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r255:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r256:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def fg73r257:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r258:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def fg73r259:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def fg73r260:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def fg73r261:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def fg73r262:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r263:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def fg73r264:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def fg73r265:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r266:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def fg73r267:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def fg73r268:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:FQ.allOk 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r4,fg73r5],[1,2,1]⟩,⟨[fg73r6,fg73r7,fg73r8],[2,1,1]⟩,⟨[fg73r9,fg73r10,fg73r11],[2,1,1]⟩,⟨[fg73r6,fg73r12,fg73r13],[2,1,1]⟩,⟨[fg73r14,fg73r15,fg73r16],[1,1,1]⟩]
private theorem fg73k1:FQ.allOk 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r17,fg73r18],[1,1]⟩]
private theorem fg73k2:FQ.allOk 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r19,fg73r20,fg73r21,fg73r22,fg73r23,fg73r24],[8,-4,1,4,4,8]⟩]
private theorem fg73k3:FQ.allOk 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r25,fg73r26,fg73r27,fg73r28,fg73r29],[4,4,4,1,4]⟩,⟨[fg73r6,fg73r30,fg73r31,fg73r32,fg73r33,fg73r34,fg73r35],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r6,fg73r36,fg73r37,fg73r38,fg73r39,fg73r40],[2,1,1,1,-3,1]⟩]
private theorem fg73k4:FQ.allOk 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r25,fg73r36,fg73r41,fg73r42,fg73r43,fg73r44,fg73r45,fg73r46,fg73r47],[1,51,43,2,2,1,4,1,1]⟩,⟨[fg73r25,fg73r48,fg73r49,fg73r42,fg73r50,fg73r51,fg73r52,fg73r53,fg73r54],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r25,fg73r48,fg73r49,fg73r42,fg73r50,fg73r51,fg73r52,fg73r53,fg73r55],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem fg73k5:FQ.allOk 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r6,fg73r36,fg73r41,fg73r42,fg73r56,fg73r57,fg73r58,fg73r59,fg73r60,fg73r61],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r25,fg73r36,fg73r49,fg73r62,fg73r51,fg73r63,fg73r64,fg73r65,fg73r66,fg73r67],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[fg73r25,fg73r36,fg73r68,fg73r69,fg73r70,fg73r71,fg73r72,fg73r73,fg73r74,fg73r75],[56,8,8,8,24,-4,-1,4,20,24]⟩]
private theorem fg73k6:FQ.allOk 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r25,fg73r36,fg73r49,fg73r76,fg73r77,fg73r78,fg73r79,fg73r80,fg73r81,fg73r82,fg73r83],[105,48,2,60,120,-10,1,100,4,1,55]⟩]
private theorem fg73k7:FQ.allOk 10 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r25,fg73r36,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r89,fg73r90,fg73r91,fg73r92,fg73r93],[292,16,292,92,316,80,584,-139,8,32,8,236]⟩]
private theorem fg73k8:FQ.allOk 11 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r94,fg73r95,fg73r25,fg73r96,fg73r97,fg73r98,fg73r99,fg73r100,fg73r101,fg73r102,fg73r103,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108],[1,51482554,45104809,70124981,8000,45598077,5968076,8931342,79092713,114960918,79084713,100093883,-76144308,11685848,4843979,2994697]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r25,fg73r96,fg73r98,fg73r99,fg73r112,fg73r113,fg73r114,fg73r115,fg73r116,fg73r117,fg73r118],[2,102965108,23371696,9687958,271972176,248347044,140265962,91196154,11936152,194037631,316306852,200235766,388075262,5989394,176174947,43114269]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r25,fg73r96,fg73r97,fg73r98,fg73r99,fg73r112,fg73r116,fg73r117,fg73r119,fg73r120,fg73r121],[6,308895324,70115088,29063874,400375532,1160582128,220562120,200235766,273588462,35808456,582112893,17968182,528524841,1364461552,211772581,1349392088]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r25,fg73r96,fg73r98,fg73r99,fg73r100,fg73r122,fg73r116,fg73r123,fg73r124,fg73r125,fg73r126,fg73r127],[2,102965108,23371696,9687958,520351220,140265962,91196154,11936152,17862684,43114269,5989394,682230776,716778384,294155514,388075262,588279028]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r25,fg73r96,fg73r98,fg73r99,fg73r112,fg73r113,fg73r116,fg73r117,fg73r119,fg73r120,fg73r128,fg73r129],[2,102965108,23371696,9687958,878724412,140265962,91196154,11936152,194037631,358373192,5989394,176174947,229905836,14362190,200235766,358405192]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r130,fg73r96,fg73r98,fg73r99,fg73r113,fg73r115,fg73r116,fg73r121,fg73r126,fg73r131,fg73r118],[2,102965108,23371696,9687958,520319220,200235766,140265962,91196154,11936152,67959808,388075262,5989394,648818576,352349894,17862684,43114269]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r25,fg73r96,fg73r97,fg73r98,fg73r99,fg73r116,fg73r121,fg73r126,fg73r119,fg73r131,fg73r120],[6,308895324,70115088,29063874,400375532,1160582128,220562120,200235766,273588462,35808456,17968182,1349392088,1057049682,1364461552,53588052,211772581]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r96,fg73r98,fg73r99,fg73r132,fg73r113,fg73r122,fg73r116,fg73r121,fg73r133,fg73r123,fg73r134],[2,102965108,23371696,9687958,520319220,140265962,91196154,11936152,588311028,67959808,43114269,5989394,648818576,235961134,388075262,17862684]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r96,fg73r98,fg73r99,fg73r83,fg73r132,fg73r113,fg73r115,fg73r116,fg73r121,fg73r135,fg73r118],[2,102965108,23371696,9687958,520319220,140265962,91196154,11936152,152114128,200235766,67959808,388075262,5989394,648818576,17862684,43114269]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r25,fg73r96,fg73r98,fg73r99,fg73r83,fg73r132,fg73r116,fg73r121,fg73r119,fg73r135,fg73r120],[4,205930216,46743392,19375916,400407532,640230908,280531924,182392308,23872304,304228256,400471532,11978788,1433556768,776150524,35725368,107809093]⟩]
private theorem fg73k9:FQ.allOk 15 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r56,fg73r137,fg73r96,fg73r98,fg73r138,fg73r113,fg73r103,fg73r104,fg73r139,fg73r140,fg73r141],[2,102965108,23371696,9687958,225754163,796987045,97170642,29798836,140265962,91196154,7470481,54703281,171709276,557821798,43773280,5989394,4465671]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r113,fg73r103,fg73r104,fg73r142,fg73r143,fg73r139,fg73r140,fg73r144,fg73r141],[6,308895324,70115088,29063874,827262689,291013398,420797886,273588462,343401387,515127828,801970399,179042280,692701979,161201764,17968182,7470481,13397013]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r49,fg73r96,fg73r98,fg73r145,fg73r100,fg73r101,fg73r113,fg73r103,fg73r139,fg73r140,fg73r144,fg73r146],[12,617790648,140230176,58127748,424344968,297579828,841595772,547176924,2275668276,107176104,896113332,1373685228,1612282452,802214897,35936364,23872304,2633752836]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r112,fg73r113,fg73r104,fg73r139,fg73r140,fg73r117,fg73r147,fg73r148,fg73r149],[2,102965108,23371696,9687958,255725602,306053944,140265962,91196154,194037631,25011790,533426858,43856368,5989394,176174947,12446734,5968076,84574228]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r96,fg73r98,fg73r145,fg73r112,fg73r113,fg73r103,fg73r104,fg73r143,fg73r139,fg73r140,fg73r117,fg73r150],[2,102965108,23371696,9687958,182987733,140265962,91196154,59680760,44685409,109586018,149352222,213924721,344395605,43856368,5989394,26822725,5968076]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r145,fg73r100,fg73r101,fg73r103,fg73r104,fg73r139,fg73r140,fg73r151,fg73r152],[20,1029651080,233716960,96879580,1016951120,694882620,1402659620,911961540,1692667780,178626840,2295477340,3088114980,1004252500,438563680,59893940,54793009,4887751]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r153,fg73r56,fg73r96,fg73r98,fg73r112,fg73r104,fg73r139,fg73r140,fg73r117,fg73r147,fg73r154],[2,102965108,23371696,9687958,89402818,151363726,109586018,179192602,140265962,91196154,194037631,379278046,43856368,5989394,176174947,89521140,5968076]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r153,fg73r96,fg73r98,fg73r145,fg73r100,fg73r101,fg73r103,fg73r104,fg73r139,fg73r140,fg73r155],[3,154447662,35057544,14531937,298451800,854144535,164379027,210398943,136794231,59680760,26794026,224028333,403070613,479395929,65784552,8984091,1492019]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r153,fg73r96,fg73r98,fg73r145,fg73r100,fg73r101,fg73r103,fg73r104,fg73r139,fg73r140,fg73r156],[6,308895324,70115088,29063874,716265120,1947012110,328758054,420797886,273588462,59680760,53588052,448056666,806141226,1078153378,131569104,17968182,1492019]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r56,fg73r96,fg73r98,fg73r112,fg73r104,fg73r143,fg73r139,fg73r140,fg73r117,fg73r157,fg73r158,fg73r149],[40,2059302160,467433920,193759160,1191499885,7370485160,2805319240,1823923080,3880752620,8111872750,1058323450,877127360,119787880,3523498940,24952629,94408891,1692667780]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r153,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r104,fg73r143,fg73r139,fg73r140,fg73r117,fg73r150],[2,102965108,23371696,9687958,73401715,109586018,149352222,140265962,91196154,59680760,194037631,363276943,195043383,43856368,5989394,176174947,5968076]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r157,fg73r75,fg73r159,fg73r149],[40,2059302160,467433920,193759160,7484719700,2805319240,1823923080,2106809340,1773943280,5393840560,877127360,119787880,1749555660,24952629,1640766845,94408891,1692667780]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r153,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r104,fg73r139,fg73r140,fg73r117,fg73r75,fg73r151,fg73r152],[100,5148255400,1168584800,484397900,5159278840,13755709160,7013298100,4559807700,3304060060,9701881550,15339820180,2192818400,299469700,8808747350,5122017220,16001103,282402697]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r153,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r157,fg73r75,fg73r160],[2,102965108,23371696,9687958,49905258,314555225,140265962,91196154,180198354,13839277,319597286,43856368,5989394,162335670,2984038,90720375,2984038]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r157,fg73r75,fg73r161,fg73r149],[260,13385464040,3038320480,1259434540,45818411320,18234575060,11855500020,11806082890,13418809140,33171785820,5701327840,778621220,9483933970,209396534,9956917810,94408891,10058251660]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r153,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r104,fg73r139,fg73r140,fg73r117,fg73r75,fg73r155],[6,308895324,70115088,29063874,96006618,328758054,806141226,420797886,273588462,119361520,582112893,958791858,131569104,17968182,528524841,209237626,2984038]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r157,fg73r75,fg73r162,fg73r149],[560,28830230240,6544074880,2712628240,101009720160,39274469360,25534923120,29495330760,24835205920,75513767840,12279783040,1677030320,24493779240,538154588,23914824740,94408891,19920993280]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r153,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r104,fg73r139,fg73r140,fg73r117,fg73r75,fg73r156],[6,308895324,70115088,29063874,334729658,328758054,806141226,420797886,273588462,59680760,582112893,1078153378,131569104,17968182,528524841,89876106,1492019]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r25,fg73r96,fg73r98,fg73r100,fg73r101,fg73r102,fg73r103,fg73r104,fg73r139,fg73r140,fg73r157,fg73r163],[1,51482554,11685848,4843979,44744570,39128733,70132981,45598077,8931342,138757473,55280158,138757473,40437123,21928184,2994697,2984038,89521140]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r164,fg73r112,fg73r113,fg73r104,fg73r139,fg73r140,fg73r117,fg73r147,fg73r165],[2,102965108,23371696,9687958,151363726,109618018,140265962,91196154,69574584,194037631,109586018,379278046,43856368,5989394,176174947,89521140,5968076]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r56,fg73r96,fg73r98,fg73r112,fg73r104,fg73r139,fg73r140,fg73r117,fg73r166,fg73r158,fg73r149],[80,4118604320,934867840,387518320,6620620135,5730451540,14740970320,5610638480,3647846160,7761505240,19338497560,1754254720,239575760,7046997880,24952629,213770411,4133914430]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r113,fg73r104,fg73r139,fg73r140,fg73r117,fg73r150],[2,102965108,23371696,9687958,378031116,390086766,149352222,140265962,91196154,59680760,194037631,109586018,558320326,43856368,5989394,176174947,5968076]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r167,fg73r159,fg73r149],[40,2059302160,467433920,193759160,2033902240,6467768580,2805319240,1823923080,1089858220,2790894400,5393840560,877127360,119787880,732604540,24952629,94408891,1692667780]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r113,fg73r104,fg73r139,fg73r140,fg73r117,fg73r151,fg73r152],[100,5148255400,1168584800,484397900,37261620,13755709160,7013298100,4559807700,3304060060,9701881550,5159278840,15339820180,2192818400,299469700,8808747350,16001103,282402697]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r153,fg73r56,fg73r96,fg73r98,fg73r112,fg73r113,fg73r104,fg73r139,fg73r140,fg73r117,fg73r166,fg73r160],[22,1132616188,257088656,106567538,1127874146,1025102376,2955851162,1542925582,1003157694,2134413941,1301542,3993016226,482420048,65883334,1937924417,17904228,47744608]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r166,fg73r161,fg73r149],[500,25741277000,5842924000,2421989500,27342788260,77662420470,35066490500,22799038500,8388314400,40121093350,63147598780,10964092000,1497348500,3922643400,209396534,213770411,25302539160]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r153,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r113,fg73r104,fg73r139,fg73r140,fg73r117,fg73r155],[6,308895324,70115088,29063874,96006618,119520428,806141226,420797886,273588462,119361520,582112893,209237626,958791858,131569104,17968182,528524841,2984038]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r56,fg73r96,fg73r98,fg73r164,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r166,fg73r162,fg73r149],[1040,53541856160,12153281920,5037738160,165471210140,72938300240,47422000080,31343777380,54777042840,46122525280,140239854560,22805311360,3114484880,45488447160,538154588,213770411,51603183480]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r153,fg73r56,fg73r96,fg73r98,fg73r145,fg73r112,fg73r113,fg73r104,fg73r139,fg73r140,fg73r117,fg73r156],[6,308895324,70115088,29063874,334729658,238881948,806141226,420797886,273588462,59680760,582112893,89876106,1078153378,131569104,17968182,528524841,1492019]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r56,fg73r96,fg73r98,fg73r112,fg73r104,fg73r139,fg73r140,fg73r117,fg73r168,fg73r158,fg73r149],[20,1029651080,233716960,96879580,1478407245,1307849740,3851593440,1402659620,911961540,1940376310,4751448960,438563680,59893940,1761749470,8317543,51363217,1095860180]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r168,fg73r159,fg73r149],[20,1029651080,233716960,96879580,1432828270,3275472005,1402659620,911961540,336990535,1603385775,2696920280,438563680,59893940,158363695,8317543,51363217,1095860180]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r136,fg73r49,fg73r153,fg73r56,fg73r96,fg73r98,fg73r112,fg73r104,fg73r139,fg73r140,fg73r117,fg73r168,fg73r160],[10,514825540,116858480,48439790,44168960,756818630,547930090,1343568710,701329810,455980770,970188155,1896390230,219281840,29946970,880874735,8952114,20888266]⟩]
private theorem fg73k10:FQ.allOk 16 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r49,fg73r56,fg73r96,fg73r98,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r168,fg73r161,fg73r149],[380,19563370520,4440622240,1840712020,23628311940,60949887670,26650532780,17327269260,5118739740,31748410150,48159692300,8332709920,1137984860,1724829780,209396534,154089651,20821343420]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r56,fg73r96,fg73r98,fg73r164,fg73r112,fg73r103,fg73r104,fg73r139,fg73r140,fg73r117,fg73r168,fg73r162,fg73r149],[800,41186043200,9348678400,3875183200,132046144540,56106384800,36478461600,27629301060,42136186800,35478865600,107876811200,17542547200,2395757600,34991113200,538154588,154089651,43834407200]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r25,fg73r96,fg73r98,fg73r132,fg73r122,fg73r116,fg73r121,fg73r141,fg73r133,fg73r169,fg73r123,fg73r170],[2,102965108,23371696,9687958,528598268,27529408,140265962,91196154,1065757108,43114269,5989394,716778384,11936152,797043366,59680760,149352222,29881924]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r111,fg73r25,fg73r96,fg73r98,fg73r83,fg73r115,fg73r116,fg73r121,fg73r141,fg73r169,fg73r128,fg73r171,fg73r118],[2,102965108,23371696,9687958,528598268,27529408,140265962,91196154,328477590,1065757108,5989394,716778384,11936152,59680760,916404886,29881924,43114269]⟩,⟨[fg73r94,fg73r95,fg73r109,fg73r110,fg73r25,fg73r96,fg73r98,fg73r83,fg73r115,fg73r116,fg73r121,fg73r141,fg73r169,fg73r119,fg73r128,fg73r171,fg73r120],[1,51482554,11685848,4843979,278063838,70132981,45598077,164238795,268579420,2994697,358389192,5968076,29840380,264299134,458202443,14940962,44517649]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r112,fg73r175,fg73r176,fg73r177,fg73r122,fg73r178,fg73r117,fg73r179],[6,70115088,29063874,415475002,1145512664,220562120,200235766,273588462,35808456,582112893,308895324,2131157024,1349392088,470458195,17968182,528524841,1364461552]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r96,fg73r97,fg73r106,fg73r99,fg73r83,fg73r175,fg73r176,fg73r177,fg73r122,fg73r178,fg73r180,fg73r121,fg73r179],[6,70115088,29063874,1560987666,220562120,200235766,273588462,35808456,1164225786,308895324,2131157024,203879424,470458195,17968182,53588052,1145512664,1364461552]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r83,fg73r112,fg73r175,fg73r176,fg73r177,fg73r181,fg73r182,fg73r183],[6,70115088,29063874,415475002,2509974216,220562120,200235766,273588462,35808456,1057049682,53588052,308895324,766695472,1349392088,1364461552,14122579,17968182]⟩,⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r100,fg73r101,fg73r184,fg73r177,fg73r185,fg73r186,fg73r187,fg73r188,fg73r189],[3,154447662,207737501,572756332,110281060,100117883,136794231,17904228,26794026,782348659,682230776,674696044,-28245158,453330702,35057544,14531937,8984091]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r136,fg73r25,fg73r96,fg73r106,fg73r99,fg73r100,fg73r177,fg73r186,fg73r190,fg73r108,fg73r191,fg73r126,fg73r192,fg73r193],[1,51482554,11685848,229910837,618564802,70132981,45598077,5968076,8931342,358389192,151110234,-19040077,4843979,2994697,194037631,294155514,100117883]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r136,fg73r49,fg73r36,fg73r97,fg73r106,fg73r99,fg73r100,fg73r177,fg73r186,fg73r190,fg73r108,fg73r191,fg73r126,fg73r194],[2,102965108,23371696,366439670,681693032,153889552,294155514,91196154,11936152,17862684,221849360,302220468,108997603,9687958,5989394,388075262,682230776]⟩]
private theorem fg73k11:FQ.allOk 16 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r195,fg73r96,fg73r97,fg73r106,fg73r99,fg73r112,fg73r175,fg73r176,fg73r177,fg73r178,fg73r117,fg73r196,fg73r197],[10,116858480,48439790,1821912102,1626824332,847090324,85240092,616089718,455980770,59680760,970188155,514825540,2422474608,1119533048,29946970,880874735,862285380,847090324]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r195,fg73r36,fg73r97,fg73r106,fg73r99,fg73r112,fg73r175,fg73r176,fg73r177,fg73r122,fg73r178,fg73r117,fg73r197],[10,116858480,48439790,2511740406,1367150272,1364461552,87216984,788546794,455980770,59680760,970188155,514825540,1732646304,429704744,215571345,29946970,880874735,1364461552]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r195,fg73r96,fg73r97,fg73r106,fg73r99,fg73r198,fg73r175,fg73r176,fg73r178,fg73r180,fg73r121,fg73r196,fg73r197],[15,175287720,72659685,4412167725,760936926,300447331,127860138,924134577,683971155,89521140,970188155,772238310,3633711912,44920455,133970130,709111417,1293428070,1270635486]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r49,fg73r195,fg73r36,fg73r97,fg73r106,fg73r99,fg73r198,fg73r175,fg73r176,fg73r122,fg73r178,fg73r180,fg73r197],[30,350575440,145319370,8824335450,2812336584,651262078,2153008346,261650952,2365640382,1367942310,179042280,1940376310,1544476620,5197938912,646714035,89840910,267940260,4093384656]⟩,⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r83,fg73r112,fg73r176,fg73r177,fg73r185,fg73r107,fg73r199,fg73r200,fg73r201,fg73r202],[3,154447662,207737501,572756332,110281060,100117883,136794231,17904228,528524841,26794026,911130850,674696044,-28245158,35057544,14531937,341115388,8984091,341115388]⟩,⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r83,fg73r112,fg73r176,fg73r177,fg73r185,fg73r203,fg73r204,fg73r108,fg73r205,fg73r202],[3,154447662,207737501,572756332,110281060,100117883,136794231,17904228,528524841,26794026,911130850,674696044,-28245158,341115388,35057544,14531937,8984091,341115388]⟩,⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r83,fg73r112,fg73r176,fg73r177,fg73r185,fg73r206,fg73r204,fg73r207,fg73r208,fg73r202],[3,154447662,207737501,572756332,110281060,100117883,136794231,17904228,528524841,26794026,911130850,674696044,-28245158,341115388,35057544,14531937,8984091,341115388]⟩,⟨[fg73r172,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r83,fg73r112,fg73r175,fg73r177,fg73r185,fg73r209,fg73r210,fg73r211,fg73r212,fg73r202,fg73r213],[3,207737501,572756332,110281060,100117883,136794231,17904228,528524841,26794026,154447662,674696044,-28245158,35057544,14531937,79156704,8984091,341115388,246605452]⟩,⟨[fg73r172,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r100,fg73r101,fg73r184,fg73r177,fg73r185,fg73r210,fg73r211,fg73r212,fg73r214,fg73r215,fg73r216],[3,207737501,572756332,110281060,100117883,136794231,17904228,26794026,782348659,682230776,674696044,-28245158,14531937,79156704,8984091,35057544,59452392,-154447662]⟩,⟨[fg73r172,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r100,fg73r101,fg73r184,fg73r177,fg73r185,fg73r210,fg73r212,fg73r214,fg73r215,fg73r217,fg73r218],[3,207737501,572756332,110281060,100117883,136794231,17904228,26794026,782348659,682230776,674696044,-28245158,14531937,8984091,35057544,59452392,-27674150,51482554]⟩,⟨[fg73r172,fg73r136,fg73r25,fg73r96,fg73r97,fg73r106,fg73r99,fg73r100,fg73r101,fg73r184,fg73r175,fg73r177,fg73r185,fg73r210,fg73r212,fg73r202,fg73r214,fg73r219],[3,207737501,572756332,110281060,100117883,136794231,17904228,26794026,544539091,563325992,75290958,674696044,-28245158,14531937,8984091,59452392,35057544,79156704]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r49,fg73r36,fg73r97,fg73r106,fg73r99,fg73r100,fg73r198,fg73r176,fg73r177,fg73r220,fg73r221,fg73r222,fg73r223,fg73r107,fg73r224],[6,308895324,29063874,5816722785,1646599063,430415475,273588462,35808456,53588052,388075262,1506470594,2583357827,818490737,1939445339,-1206565999,510212644,70115088,17968182]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r174,fg73r136,fg73r25,fg73r49,fg73r36,fg73r97,fg73r106,fg73r99,fg73r100,fg73r198,fg73r176,fg73r220,fg73r222,fg73r225,fg73r226],[30,1544476620,350575440,145319370,10977343796,659328238,651262078,2414659298,212632036,1367942310,179042280,267940260,1940376310,3653462292,2153008346,-4093384656,611617881,89840910]⟩,⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r49,fg73r36,fg73r97,fg73r106,fg73r99,fg73r100,fg73r198,fg73r176,fg73r220,fg73r222,fg73r227,fg73r107,fg73r199,fg73r205],[30,1544476620,10977343796,659328238,651262078,2414659298,212632036,1367942310,179042280,267940260,1940376310,3653462292,2153008346,-4093384656,611617881,350575440,145319370,89840910]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r25,fg73r36,fg73r106,fg73r99,fg73r100,fg73r220,fg73r222,fg73r186,fg73r190,fg73r108,fg73r191,fg73r228,fg73r126,fg73r229,fg73r121],[4,205930216,46743392,520291300,119939608,182392308,23872304,35725368,200235766,-200235766,203969404,23957575,19375916,11978788,1952728584,776150524,1376813826,632613704]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r49,fg73r36,fg73r97,fg73r106,fg73r99,fg73r83,fg73r176,fg73r222,fg73r190,fg73r108,fg73r191,fg73r180,fg73r230,fg73r74,fg73r231],[3,154447662,35057544,246066788,119909648,330308591,136794231,17904228,582112893,459090782,-456210742,49443719,14531937,8984091,26794026,456210742,234361382,882433545]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r136,fg73r25,fg73r96,fg73r106,fg73r99,fg73r83,fg73r222,fg73r186,fg73r190,fg73r108,fg73r191,fg73r232,fg73r121,fg73r233,fg73r234],[8,411860432,93486784,2442469540,2938813712,561063848,364784616,29881924,1373674208,89313420,1387508712,114900215,38751832,23957576,1783390684,2867113536,17862684,1373674208]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r49,fg73r195,fg73r96,fg73r106,fg73r235,fg73r198,fg73r177,fg73r236,fg73r237,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r240],[48,2471162592,232510992,42878422897,437807993,3366383088,2188707696,179291544,2747348416,3782863089,823328115,13387723152,3959978772,-2344267824,560920704,143745456,107176104,11874573810]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r136,fg73r25,fg73r96,fg73r106,fg73r177,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r126,fg73r241,fg73r82,fg73r242],[40,2059302160,193759160,1310965540,61997817232,2805319240,1823923080,14335567680,3880752620,13805914600,3150140215,467433920,119787880,776150524,5494696832,2747348416,537427484,46692994140]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r49,fg73r96,fg73r106,fg73r177,fg73r222,fg73r243,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r244,fg73r126,fg73r241,fg73r245],[4,205930216,19375916,6429720440,280531924,182392308,7863277208,119361520,2009970048,8883044168,-2398983845,46743392,11978788,23872304,2547397532,656955180,59763848,8336401988]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r136,fg73r25,fg73r96,fg73r106,fg73r177,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r244,fg73r126,fg73r241,fg73r242],[4,205930216,19375916,399810296,3620129800,280531924,182392308,1433556768,119361520,843163976,113478715,46743392,11978788,23872304,537427484,656955180,59763848,1713448252]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r49,fg73r96,fg73r106,fg73r235,fg73r177,fg73r236,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r244,fg73r126,fg73r245],[16,823720864,77503664,7637032468,1122127696,729569232,59763848,13371259540,5798735892,17634598364,14492016904,-4074428603,186973568,47915152,35725368,2627820720,2747348416,13172023980]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r136,fg73r25,fg73r96,fg73r106,fg73r235,fg73r177,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r244,fg73r126,fg73r242],[4,205930216,19375916,459574144,2439793802,280531924,182392308,14940962,1433556768,59597672,723636280,68655829,46743392,11978788,8931342,656955180,686837104,1056045924]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r96,fg73r106,fg73r235,fg73r83,fg73r246,fg73r177,fg73r236,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r230,fg73r247],[16,823720864,77503664,1122127696,729569232,59763848,505362899,2241985517,3492241555,2505729897,4462574384,1319992924,-781422608,186973568,47915152,35725368,3293005995,3958191270]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r136,fg73r96,fg73r106,fg73r235,fg73r246,fg73r177,fg73r222,fg73r243,fg73r186,fg73r238,fg73r107,fg73r239,fg73r233,fg73r133,fg73r248],[10,514825540,48439790,6192373941,701329810,455980770,37352405,3459369695,124522225,148994180,528022962,3921182548,-488389130,116858480,29946970,22328355,1742276935,2170410912]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r49,fg73r195,fg73r96,fg73r106,fg73r112,fg73r177,fg73r222,fg73r237,fg73r186,fg73r238,fg73r107,fg73r239,fg73r117,fg73r249,fg73r240],[2,102965108,9687958,1370093203,92034677,140265962,91196154,194037631,201620695,-32353917,471312723,237512634,-97760914,23371696,5989394,176174947,5968076,386668335]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r136,fg73r25,fg73r96,fg73r106,fg73r112,fg73r177,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r117,fg73r250,fg73r249,fg73r244],[2,102965108,9687958,140224388,986470412,140265962,91196154,194037631,716778384,249319783,800860034,-97760914,23371696,5989394,176174947,189639023,5968076,458352765]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r25,fg73r195,fg73r96,fg73r106,fg73r112,fg73r236,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r117,fg73r251,fg73r252,fg73r121],[6,308895324,29063874,608130391,224028333,420797886,273588462,582112893,692677197,1674960978,1485874572,-293282742,70115088,17968182,528524841,580458389,17904228,3088878101]⟩,⟨[fg73r172,fg73r95,fg73r174,fg73r136,fg73r49,fg73r96,fg73r106,fg73r112,fg73r177,fg73r236,fg73r222,fg73r186,fg73r238,fg73r107,fg73r239,fg73r117,fg73r253,fg73r254],[6,308895324,29063874,2024119420,1223043594,420797886,273588462,582112893,3373378746,1394151610,3555355884,2440766732,-472325022,70115088,17968182,528524841,806141226,35808456]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r174,fg73r136,fg73r195,fg73r96,fg73r106,fg73r100,fg73r235,fg73r198,fg73r177,fg73r236,fg73r222,fg73r237,fg73r186,fg73r255,fg73r256],[21,1081133634,245402808,101723559,4285390326,217628781,1472792601,957559617,187558182,125329596,1358263417,3478522963,1461548878,2934084032,672346663,3195287466,650500809,62888637]⟩,⟨[fg73r172,fg73r95,fg73r173,fg73r174,fg73r136,fg73r195,fg73r96,fg73r106,fg73r100,fg73r235,fg73r198,fg73r177,fg73r236,fg73r222,fg73r237,fg73r186,fg73r183,fg73r257],[21,1081133634,245402808,101723559,4285390326,217628781,1472792601,957559617,187558182,125329596,1358263417,3478522963,1461548878,2934084032,672346663,3195287466,62888637,650500809]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r36,fg73r106,fg73r99,fg73r100,fg73r101,fg73r198,fg73r177,fg73r236,fg73r220,fg73r222,fg73r258,fg73r216,fg73r259],[6,70115088,29063874,1428681616,1224848994,36163962,273588462,35808456,53588052,239391507,467872431,768539025,203872627,228480924,-84735474,-387195376,-308895324,17968182]⟩]
private theorem fg73k12:FQ.allOk 17 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r36,fg73r106,fg73r99,fg73r100,fg73r101,fg73r198,fg73r177,fg73r236,fg73r220,fg73r222,fg73r217,fg73r218,fg73r259],[6,70115088,29063874,1428681616,1224848994,36163962,273588462,35808456,53588052,239391507,467872431,768539025,203872627,228480924,-84735474,-284230268,102965108,17968182]⟩,⟨[fg73r172,fg73r173,fg73r174,fg73r136,fg73r25,fg73r36,fg73r106,fg73r99,fg73r100,fg73r101,fg73r198,fg73r177,fg73r236,fg73r220,fg73r222,fg73r260,fg73r219,fg73r259],[6,70115088,29063874,1428681616,1224848994,36163962,273588462,35808456,53588052,239391507,467872431,768539025,203872627,228480924,-84735474,78300052,308895324,17968182]⟩]
private theorem fg73k13:FQ.allOk 17 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r49,fg73r195,fg73r36,fg73r97,fg73r106,fg73r99,fg73r100,fg73r198,fg73r176,fg73r185,fg73r107,fg73r199,fg73r261,fg73r201,fg73r262],[15,772238310,4412167725,1406168292,325631039,1076504173,130825476,1182820191,683971155,89521140,133970130,970188155,1826731146,1223235762,175287720,72659685,511673082,44920455,511673082]⟩,⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r49,fg73r195,fg73r36,fg73r97,fg73r106,fg73r99,fg73r100,fg73r198,fg73r176,fg73r185,fg73r263,fg73r204,fg73r108,fg73r205,fg73r262],[15,772238310,4412167725,1406168292,325631039,1076504173,130825476,1182820191,683971155,89521140,133970130,970188155,1826731146,1223235762,511673082,175287720,72659685,44920455,511673082]⟩,⟨[fg73r172,fg73r95,fg73r136,fg73r25,fg73r49,fg73r195,fg73r36,fg73r97,fg73r106,fg73r99,fg73r100,fg73r198,fg73r176,fg73r185,fg73r264,fg73r204,fg73r207,fg73r208,fg73r262],[15,772238310,4412167725,1406168292,325631039,1076504173,130825476,1182820191,683971155,89521140,133970130,970188155,1826731146,1223235762,511673082,175287720,72659685,44920455,511673082]⟩,⟨[fg73r172,fg73r136,fg73r25,fg73r195,fg73r96,fg73r97,fg73r106,fg73r99,fg73r100,fg73r198,fg73r184,fg73r175,fg73r177,fg73r265,fg73r266,fg73r267,fg73r211,fg73r268,fg73r262],[9,2613155300,526773424,656335411,288475443,342721386,410382693,53712684,80382078,477783821,156493608,463342986,34145335,335672007,105172632,43595811,1371589344,26952273,283529808]⟩]
private theorem fg73k14:FQ.allOk 18 fg73c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF512x68p04c170f886:Rules53 .f 512 ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ez ezr erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d2x0)
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 16 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ue ezr erz t0 y0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x3 d2x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 27 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 30 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·rcases alignedPay with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k10 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ez kz kwz y0 d0x0 d2x0
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d3x0 d4x0 d4x3 d4x5 ve
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut ez y0 d0x0 d1x0 d2x0 d3x0 d3x1
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 fg73k1 0 d0x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hK h.bi h.cz h.pay.pos ez kwz y0 d0x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos y0 d0x1 d2x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk tf y0 d0x1 d1x1 d2x0 d2x2 d5x0 d6x0
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 fg73k1 1 um d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos uk ez tf y0 d0x1 d2x0 d5x0 d7x0
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz um kwz y0 d0x1 d1x1 d2x2 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
         ·exact False.elim (FQ.f2 fg73k1 2 d2x0 d4x0 d6x0)
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·exact False.elim (FQ.f2 fg73k1 3 um d4x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos um uk ez kwz y0 d0x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 fg73k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos ut cm hg ie z0x1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 6 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 6 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k14 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k14 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k14 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k14 3 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 7 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 8 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 9 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 10 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur cm ie hk xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 fg73k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 fg73k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 11 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact False.elim (FQ.f9 fg73k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 fg73k6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f6 fg73k4 1 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3)
      ·rcases step53 w (666) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d3x0
     ·rcases step53 k (333) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 fg73k6 2 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x2 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2 d2x0 d3x0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f1 fg73k0 0 d1x1 d3x0)
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (FQ.f1 fg73k0 0 d1x1 d4x0)
        ·rcases step53 r (360) with d5x0|d5x0
         ·exact False.elim (FQ.f5 fg73k3 0 hg high.eq wax0 d1x2 d2x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um high.eq g0x0 wax0 wax1 wax2 d2x0 d3x1 d4x1 d5x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 17 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor av ie lm high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d4x0|d4x0
        ·rcases step53 p (658) with d5x0|d5x0
         ·rcases step53 a (1) with d6x0|d6x0
          ·exact False.elim (FQ.f10 fg73k7 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d2x0 d4x0 d5x0 d6x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
           ·exact False.elim (FQ.f2 fg73k1 4 ay d6x0 d7x0)
           ·rcases step53 k (426) with d8x0|d8x0
            ·exact False.elim (FQ.f11 fg73k8 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d4x0 d5x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d5x0 d8x0
         ·rcases step53 k (426) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 19 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (426) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 21 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 23 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor um uv ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x2 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 24 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.floor uv ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 25 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 27 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 fg73k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k12 31 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k13 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
