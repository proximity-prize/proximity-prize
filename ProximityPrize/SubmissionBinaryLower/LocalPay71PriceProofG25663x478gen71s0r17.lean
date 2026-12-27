import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpa0ce5ce140r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpa0ce5ce140r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpa0ce5ce140r2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpa0ce5ce140r3:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa0ce5ce140r4:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpa0ce5ce140r5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpa0ce5ce140r6:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpa0ce5ce140r7:FQ.R:=.le (.mul (2) (.v 0)) (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3)))
private noncomputable def lpa0ce5ce140r8:FQ.R:=.le (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.v 0)
private noncomputable def lpa0ce5ce140r9:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpa0ce5ce140r10:FQ.R:=.eq (.v 1) (.v 4)
private noncomputable def lpa0ce5ce140r11:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 5))) (.mul (2) (.k 1))
private noncomputable def lpa0ce5ce140r12:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 46)))
private noncomputable def lpa0ce5ce140r13:FQ.R:=.le (.v 4) (.mul (16) (.k 17))
private noncomputable def lpa0ce5ce140r14:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpa0ce5ce140r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (6) (.v 4))
private noncomputable def lpa0ce5ce140r16:FQ.R:=.le (.mul (4) (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lpa0ce5ce140r17:FQ.R:=.le (.mul (4) (.add (.k 81) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lpa0ce5ce140r18:FQ.R:=.le (.v 4) (.mul (16) (.k 24))
private noncomputable def lpa0ce5ce140r19:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpa0ce5ce140r20:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpa0ce5ce140r21:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpa0ce5ce140r22:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpa0ce5ce140r23:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpa0ce5ce140r24:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 49)))
private noncomputable def lpa0ce5ce140r25:FQ.R:=.le (.v 4) (.mul (16) (.k 18))
private noncomputable def lpa0ce5ce140r26:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 54)))
private noncomputable def lpa0ce5ce140r27:FQ.R:=.le (.v 4) (.mul (16) (.k 20))
private noncomputable def lpa0ce5ce140r28:FQ.R:=.le (.mul (4) (.add (.k 56) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r29:FQ.R:=.le (.v 4) (.mul (16) (.k 21))
private noncomputable def lpa0ce5ce140r30:FQ.R:=.le (.mul (4) (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r31:FQ.R:=.eq (.v 1) (.mul (2) (.v 4))
private noncomputable def lpa0ce5ce140r32:FQ.R:=.le (.mul (4) (.add (.k 96) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r33:FQ.R:=.le (.mul (4) (.add (.k 101) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r34:FQ.R:=.le (.v 4) (.mul (16) (.k 19))
private noncomputable def lpa0ce5ce140r35:FQ.R:=.le (.mul (4) (.add (.k 117) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r36:FQ.R:=.le (.v 4) (.mul (16) (.k 22))
private noncomputable def lpa0ce5ce140r37:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 134)))
private noncomputable def lpa0ce5ce140r38:FQ.R:=.le (.v 4) (.mul (16) (.k 25))
private noncomputable def lpa0ce5ce140r39:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 145)))
private noncomputable def lpa0ce5ce140r40:FQ.R:=.le (.v 4) (.mul (16) (.k 27))
private noncomputable def lpa0ce5ce140r41:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 150)))
private noncomputable def lpa0ce5ce140r42:FQ.R:=.le (.v 4) (.mul (16) (.k 28))
private noncomputable def lpa0ce5ce140r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (6) (.v 4))
private noncomputable def lpa0ce5ce140r44:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lpa0ce5ce140r45:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpa0ce5ce140r46:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul (2) (.neg (.k 49)))
private noncomputable def lpa0ce5ce140r47:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 61))
private noncomputable def lpa0ce5ce140r48:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lpa0ce5ce140r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (6) (.v 6))
private noncomputable def lpa0ce5ce140r50:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 49)))
private noncomputable def lpa0ce5ce140r51:FQ.R:=.le (.mul (4) (.add (.k 61) (.k 1))) (.add (.add (.v 5) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpa0ce5ce140r52:FQ.R:=.le (.v 6) (.mul (16) (.k 18))
private noncomputable def lpa0ce5ce140r53:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 4)
private noncomputable def lpa0ce5ce140r54:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 67))
private noncomputable def lpa0ce5ce140r55:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul (2) (.neg (.k 57)))
private noncomputable def lpa0ce5ce140r56:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 71))
private noncomputable def lpa0ce5ce140r57:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 57)))
private noncomputable def lpa0ce5ce140r58:FQ.R:=.le (.mul (4) (.add (.k 71) (.k 1))) (.add (.add (.v 5) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpa0ce5ce140r59:FQ.R:=.le (.v 6) (.mul (16) (.k 21))
private noncomputable def lpa0ce5ce140r60:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 4)
private noncomputable def lpa0ce5ce140r61:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 77))
private noncomputable def lpa0ce5ce140r62:FQ.R:=.le (.mul (4) (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r63:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 81))
private noncomputable def lpa0ce5ce140r64:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 4)
private noncomputable def lpa0ce5ce140r65:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 87))
private noncomputable def lpa0ce5ce140r66:FQ.R:=.le (.mul (16) (.add (.k 26) (.k 1))) (.v 4)
private noncomputable def lpa0ce5ce140r67:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 90))
private noncomputable def lpa0ce5ce140r68:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lpa0ce5ce140r69:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 2))
private noncomputable def lpa0ce5ce140r70:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lpa0ce5ce140r71:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lpa0ce5ce140r72:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 5) (.mul (2) (.v 2))) (.v 1)) (.mul (3) (.v 0)))
private noncomputable def lpa0ce5ce140r73:FQ.R:=.le (.mul (7) (.v 4)) (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0)))
private noncomputable def lpa0ce5ce140r74:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 4)
private noncomputable def lpa0ce5ce140r75:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 74))
private noncomputable def lpa0ce5ce140r76:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 4)
private noncomputable def lpa0ce5ce140r77:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 91))
private noncomputable def lpa0ce5ce140r78:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 100))
private noncomputable def lpa0ce5ce140r79:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 113))
private noncomputable def lpa0ce5ce140r80:FQ.R:=.le (.mul (11) (.v 4)) (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0)))
private noncomputable def lpa0ce5ce140r81:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 119))
private noncomputable def lpa0ce5ce140r82:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 4)
private noncomputable def lpa0ce5ce140r83:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 136))
private noncomputable def lpa0ce5ce140r84:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpa0ce5ce140r85:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpa0ce5ce140r86:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpa0ce5ce140r87:FQ.R:=.eq (.v 5) (.mul (2) (.v 6))
private noncomputable def lpa0ce5ce140r88:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 88)))
private noncomputable def lpa0ce5ce140r89:FQ.R:=.le (.v 6) (.mul (16) (.k 16))
private noncomputable def lpa0ce5ce140r90:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def lpa0ce5ce140r91:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 0))
private noncomputable def lpa0ce5ce140r92:FQ.R:=.eq (.v 4) (.mul (2) (.v 2))
private noncomputable def lpa0ce5ce140r93:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r94:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpa0ce5ce140r95:FQ.R:=.le (.v 3) (.k 341)
private noncomputable def lpa0ce5ce140r96:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpa0ce5ce140r97:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa0ce5ce140r98:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lpa0ce5ce140r99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.v 6)
private noncomputable def lpa0ce5ce140r100:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 1)) (.add (.v 5) (.v 8))
private noncomputable def lpa0ce5ce140r101:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 6)
private noncomputable def lpa0ce5ce140r102:FQ.R:=.le (.v 4) (.k 122)
private noncomputable def lpa0ce5ce140r103:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpa0ce5ce140r104:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpa0ce5ce140r105:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa0ce5ce140r106:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpa0ce5ce140r107:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lpa0ce5ce140r108:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lpa0ce5ce140r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lpa0ce5ce140r110:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lpa0ce5ce140r111:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpa0ce5ce140r112:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 5))) (.v 0))
private noncomputable def lpa0ce5ce140r113:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 2))
private noncomputable def lpa0ce5ce140r114:FQ.R:=.eq (.v 3) (.v 1)
private noncomputable def lpa0ce5ce140r115:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 2)) (.v 6))) (.mul (6) (.v 1))
private noncomputable def lpa0ce5ce140r116:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r117:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lpa0ce5ce140r118:FQ.R:=.le (.v 7) (.k 213)
private noncomputable def lpa0ce5ce140r119:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpa0ce5ce140r120:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpa0ce5ce140r121:FQ.R:=.eq (.v 2) (.v 6)
private noncomputable def lpa0ce5ce140r122:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 5))) (.mul (6) (.v 6))
private noncomputable def lpa0ce5ce140r123:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 4)))
private noncomputable def lpa0ce5ce140r124:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 6)
private noncomputable def lpa0ce5ce140r125:FQ.R:=.le (.v 7) (.k 253)
private noncomputable def lpa0ce5ce140r126:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 6)
private noncomputable def lpa0ce5ce140r127:FQ.R:=.le (.v 7) (.k 293)
private noncomputable def lpa0ce5ce140r128:FQ.R:=.le (.mul (7) (.v 1)) (.mul (4) (.add (.sub (.v 7) (.v 2)) (.v 6)))
private noncomputable def lpa0ce5ce140r129:FQ.R:=.le (.v 7) (.k 277)
private noncomputable def lpa0ce5ce140r130:FQ.R:=.le (.mul (7) (.v 6)) (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 5)))
private noncomputable def lpa0ce5ce140r131:FQ.R:=.le (.v 7) (.k 381)
private noncomputable def lpa0ce5ce140r132:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 6)
private noncomputable def lpa0ce5ce140r133:FQ.R:=.le (.v 7) (.k 433)
private noncomputable def lpa0ce5ce140r134:FQ.R:=.le (.mul (11) (.v 6)) (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8)))
private noncomputable def lpa0ce5ce140r135:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 8)) (.v 0)) (.v 3))
private noncomputable def lpa0ce5ce140r136:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 87)))
private noncomputable def lpa0ce5ce140r137:FQ.R:=.le (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 0))) (.mul (4) (.k 92))
private noncomputable def lpa0ce5ce140r138:FQ.R:=.eq (.v 2) (.mul (2) (.v 6))
private noncomputable def lpa0ce5ce140r139:FQ.R:=.le (.mul (11) (.v 6)) (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 5)))
private noncomputable def lpa0ce5ce140r140:FQ.R:=.le (.v 7) (.k 385)
private noncomputable def lpa0ce5ce140r141:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 6)
private noncomputable def lpa0ce5ce140r142:FQ.R:=.le (.v 7) (.k 453)
private noncomputable def lpa0ce5ce140r143:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 6)
private noncomputable def lpa0ce5ce140r144:FQ.R:=.le (.v 7) (.k 521)
private noncomputable def lpa0ce5ce140r145:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 6)
private noncomputable def lpa0ce5ce140r146:FQ.R:=.le (.v 7) (.k 589)
private noncomputable def lpa0ce5ce140r147:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpa0ce5ce140r148:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpa0ce5ce140r149:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def lpa0ce5ce140r150:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 9)) (.v 6))) (.v 7)
private noncomputable def lpa0ce5ce140r151:FQ.R:=.le (.add (.mul (2) (.v 8)) (.v 3)) (.add (.v 6) (.v 9))
private noncomputable def lpa0ce5ce140r152:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 7)
private noncomputable def lpa0ce5ce140r153:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 166))
private noncomputable def lpa0ce5ce140r154:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 7)
private noncomputable def lpa0ce5ce140r155:FQ.R:=.le (.sub (.add (.v 5) (.v 6)) (.v 0)) (.mul (2) (.k 215))
private noncomputable def lpa0ce5ce140r156:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 7)
private noncomputable def lpa0ce5ce140r157:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 210))
private noncomputable def lpa0ce5ce140r158:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 7)
private noncomputable def lpa0ce5ce140r159:FQ.R:=.le (.sub (.add (.v 5) (.v 6)) (.v 0)) (.mul (2) (.k 269))
private noncomputable def lpa0ce5ce140r160:FQ.R:=.le (.mul (16) (.add (.k 28) (.k 1))) (.v 7)
private noncomputable def lpa0ce5ce140r161:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 254))
private noncomputable def lpa0ce5ce140r162:FQ.R:=.le (.mul (16) (.add (.k 29) (.k 1))) (.v 7)
private noncomputable def lpa0ce5ce140r163:FQ.R:=.le (.sub (.add (.v 5) (.v 6)) (.v 0)) (.mul (2) (.k 323))
private noncomputable def lpa0ce5ce140r164:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5062281047) (.sub (.v 0) (.v 1))) (.mul (4530750429) (.v 1))) (.mul (-4448158303) (.v 2))) (.mul (1579597192) (.v 3))) (.mul (2014714323) (.sub (.v 4) (.v 5)))) (.mul (-3594311115) (.v 6))) (.mul (-974329748) (.sub (.v 7) (.v 5)))) (.mul (65587260) (.v 8))) (.mul (200) (.v 9))) (.mul (10) (.v 10))) (.mul (102286362) (.v 11))) (.mul (73153222) (.v 12))) (.k 0)
private noncomputable def lpa0ce5ce140r165:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpa0ce5ce140r166:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpa0ce5ce140r167:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpa0ce5ce140r168:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpa0ce5ce140r169:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lpa0ce5ce140r170:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpa0ce5ce140r171:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpa0ce5ce140r172:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpa0ce5ce140r173:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpa0ce5ce140r174:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpa0ce5ce140r175:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpa0ce5ce140r176:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def lpa0ce5ce140r177:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def lpa0ce5ce140r178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def lpa0ce5ce140r179:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def lpa0ce5ce140r180:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa0ce5ce140r181:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 13))
private noncomputable def lpa0ce5ce140r182:FQ.R:=.le (.mul (-8) (.v 13)) (.v 12)
private noncomputable def lpa0ce5ce140r183:FQ.R:=.le (.mul (3) (.v 13)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r184:FQ.R:=.le (.mul (-12) (.v 13)) (.v 12)
private noncomputable def lpa0ce5ce140r185:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpa0ce5ce140r186:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpa0ce5ce140r187:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpa0ce5ce140r188:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpa0ce5ce140r189:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def lpa0ce5ce140r190:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def lpa0ce5ce140r191:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5062281047) (.sub (.v 0) (.v 1))) (.mul (4530750429) (.v 1))) (.mul (-4448158303) (.v 2))) (.mul (1579597192) (.v 3))) (.mul (2014714323) (.sub (.v 4) (.v 5)))) (.mul (-3594311115) (.v 6))) (.mul (-974329748) (.sub (.v 7) (.v 5)))) (.mul (65587260) (.v 8))) (.mul (2296515264) (.v 6))) (.mul (200) (.v 9))) (.mul (-1067524241) (.v 10))) (.mul (10) (.v 11))) (.mul (102286362) (.v 12))) (.mul (73153222) (.v 13))) (.k 0)
private noncomputable def lpa0ce5ce140r192:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lpa0ce5ce140r193:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa0ce5ce140r194:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpa0ce5ce140r195:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpa0ce5ce140r196:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lpa0ce5ce140r197:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def lpa0ce5ce140r198:FQ.R:=.le (.add (.mul (-12) (.v 14)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lpa0ce5ce140r199:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lpa0ce5ce140r200:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def lpa0ce5ce140r201:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r202:FQ.R:=.le (.sub (.v 10) (.v 14)) (.v 8)
private noncomputable def lpa0ce5ce140r203:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lpa0ce5ce140r204:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def lpa0ce5ce140r205:FQ.R:=.le (.mul (2) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r206:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.v 14))) (.v 13)
private noncomputable def lpa0ce5ce140r207:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpa0ce5ce140r208:FQ.R:=.le (.mul (3) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r209:FQ.R:=.le (.mul (5) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r210:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r211:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpa0ce5ce140r212:FQ.R:=.le (.mul (7) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r213:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa0ce5ce140r214:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpa0ce5ce140r215:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpa0ce5ce140r216:FQ.R:=.eq (.v 10) (.v 14)
private noncomputable def lpa0ce5ce140r217:FQ.R:=.le (.mul (4) (.v 14)) (.v 12)
private noncomputable def lpa0ce5ce140r218:FQ.R:=.le (.mul (9) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r219:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpa0ce5ce140r220:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 14))
private noncomputable def lpa0ce5ce140r221:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa0ce5ce140r222:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpa0ce5ce140r223:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r224:FQ.R:=.le (.mul (2) (.add (.neg (.k 46)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r225:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lpa0ce5ce140r226:FQ.R:=.le (.mul (-8) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r227:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r228:FQ.R:=.le (.mul (2) (.add (.neg (.k 54)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r229:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpa0ce5ce140r230:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpa0ce5ce140r231:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpa0ce5ce140r232:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lpa0ce5ce140r233:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 172))
private noncomputable def lpa0ce5ce140r234:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpa0ce5ce140r235:FQ.R:=.le (.v 14) (.mul (16) (.k 16))
private noncomputable def lpa0ce5ce140r236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpa0ce5ce140r237:FQ.R:=.le (.add (.k 122) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r238:FQ.R:=.le (.v 14) (.mul (16) (.k 17))
private noncomputable def lpa0ce5ce140r239:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpa0ce5ce140r240:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpa0ce5ce140r241:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpa0ce5ce140r242:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r243:FQ.R:=.le (.v 3) (.k 129)
private noncomputable def lpa0ce5ce140r244:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r245:FQ.R:=.le (.v 14) (.mul (16) (.k 18))
private noncomputable def lpa0ce5ce140r246:FQ.R:=.le (.mul (2) (.add (.k 166) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa0ce5ce140r247:FQ.R:=.le (.v 14) (.mul (16) (.k 19))
private noncomputable def lpa0ce5ce140r248:FQ.R:=.le (.mul (2) (.add (.k 215) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpa0ce5ce140r249:FQ.R:=.le (.v 14) (.mul (16) (.k 20))
private noncomputable def lpa0ce5ce140r250:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r251:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 184))
private noncomputable def lpa0ce5ce140r252:FQ.R:=.le (.mul (2) (.add (.k 184) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa0ce5ce140r253:FQ.R:=.le (.v 14) (.mul (16) (.k 21))
private noncomputable def lpa0ce5ce140r254:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r255:FQ.R:=.le (.v 3) (.k 158)
private noncomputable def lpa0ce5ce140r256:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r257:FQ.R:=.le (.v 14) (.mul (16) (.k 22))
private noncomputable def lpa0ce5ce140r258:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r259:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def lpa0ce5ce140r260:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r261:FQ.R:=.le (.v 14) (.mul (16) (.k 23))
private noncomputable def lpa0ce5ce140r262:FQ.R:=.le (.mul (2) (.add (.k 210) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa0ce5ce140r263:FQ.R:=.le (.v 14) (.mul (16) (.k 24))
private noncomputable def lpa0ce5ce140r264:FQ.R:=.le (.mul (2) (.add (.k 269) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpa0ce5ce140r265:FQ.R:=.le (.v 14) (.mul (16) (.k 25))
private noncomputable def lpa0ce5ce140r266:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r267:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 228))
private noncomputable def lpa0ce5ce140r268:FQ.R:=.le (.mul (2) (.add (.k 228) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa0ce5ce140r269:FQ.R:=.le (.v 14) (.mul (16) (.k 26))
private noncomputable def lpa0ce5ce140r270:FQ.R:=.le (.mul (16) (.add (.k 26) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r271:FQ.R:=.le (.v 3) (.k 194)
private noncomputable def lpa0ce5ce140r272:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r273:FQ.R:=.le (.v 14) (.mul (16) (.k 27))
private noncomputable def lpa0ce5ce140r274:FQ.R:=.le (.mul (16) (.add (.k 27) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r275:FQ.R:=.le (.v 3) (.k 201)
private noncomputable def lpa0ce5ce140r276:FQ.R:=.le (.add (.k 201) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r277:FQ.R:=.le (.v 14) (.mul (16) (.k 28))
private noncomputable def lpa0ce5ce140r278:FQ.R:=.le (.mul (2) (.add (.k 254) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa0ce5ce140r279:FQ.R:=.le (.v 14) (.mul (16) (.k 29))
private noncomputable def lpa0ce5ce140r280:FQ.R:=.le (.mul (2) (.add (.k 323) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpa0ce5ce140r281:FQ.R:=.le (.v 14) (.mul (16) (.k 30))
private noncomputable def lpa0ce5ce140r282:FQ.R:=.le (.mul (16) (.add (.k 30) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 272))
private noncomputable def lpa0ce5ce140r284:FQ.R:=.le (.mul (2) (.add (.k 272) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa0ce5ce140r285:FQ.R:=.le (.v 14) (.mul (16) (.k 31))
private noncomputable def lpa0ce5ce140r286:FQ.R:=.le (.mul (16) (.add (.k 31) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r287:FQ.R:=.le (.v 3) (.k 230)
private noncomputable def lpa0ce5ce140r288:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r289:FQ.R:=.le (.v 14) (.mul (16) (.k 32))
private noncomputable def lpa0ce5ce140r290:FQ.R:=.le (.mul (16) (.add (.k 32) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r291:FQ.R:=.le (.mul (2) (.v 14)) (.v 10)
private noncomputable def lpa0ce5ce140r292:FQ.R:=.le (.v 15) (.v 14)
private noncomputable def lpa0ce5ce140r293:FQ.R:=.le (.mul (-5) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r294:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpa0ce5ce140r295:FQ.R:=.le (.v 15) (.mul (2) (.v 14))
private noncomputable def lpa0ce5ce140r296:FQ.R:=.le (.mul (2) (.v 14)) (.v 12)
private noncomputable def lpa0ce5ce140r297:FQ.R:=.le (.mul (2) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r298:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 12)
private noncomputable def lpa0ce5ce140r299:FQ.R:=.le (.v 15) (.mul (3) (.v 14))
private noncomputable def lpa0ce5ce140r300:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul (3) (.v 15))) (.v 13)
private noncomputable def lpa0ce5ce140r301:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpa0ce5ce140r302:FQ.R:=.le (.k 256) (.v 15)
private noncomputable def lpa0ce5ce140r303:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def lpa0ce5ce140r304:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def lpa0ce5ce140r305:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpa0ce5ce140r306:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def lpa0ce5ce140r307:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpa0ce5ce140r308:FQ.R:=.le (.mul (-9) (.v 15)) (.v 13)
private noncomputable def lpa0ce5ce140r309:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpa0ce5ce140r310:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lpa0ce5ce140r311:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 14))
private noncomputable def lpa0ce5ce140r312:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r313:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpa0ce5ce140r314:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lpa0ce5ce140r315:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpa0ce5ce140r316:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 15))
private noncomputable def lpa0ce5ce140r317:FQ.R:=.le (.mul (-3) (.v 15)) (.v 13)
private noncomputable def lpa0ce5ce140r318:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpa0ce5ce140r319:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 14))
private noncomputable def lpa0ce5ce140r320:FQ.R:=.le (.mul (0) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r321:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 38))
private noncomputable def lpa0ce5ce140r322:FQ.R:=.le (.mul (4) (.add (.k 38) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r323:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def lpa0ce5ce140r324:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def lpa0ce5ce140r325:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def lpa0ce5ce140r326:FQ.R:=.le (.mul (-4) (.v 15)) (.v 13)
private noncomputable def lpa0ce5ce140r327:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpa0ce5ce140r328:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa0ce5ce140r329:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def lpa0ce5ce140r330:FQ.R:=.le (.v 15) (.mul (16) (.k 16))
private noncomputable def lpa0ce5ce140r331:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpa0ce5ce140r332:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def lpa0ce5ce140r333:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 14)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lpa0ce5ce140r334:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 15)
private noncomputable def lpa0ce5ce140r335:FQ.R:=.le (.v 3) (.k 253)
private noncomputable def lpa0ce5ce140r336:FQ.R:=.le (.add (.k 253) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r337:FQ.R:=.le (.v 15) (.mul (16) (.k 19))
private noncomputable def lpa0ce5ce140r338:FQ.R:=.le (.mul (4) (.add (.k 67) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r339:FQ.R:=.le (.v 15) (.mul (16) (.k 20))
private noncomputable def lpa0ce5ce140r340:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 15)
private noncomputable def lpa0ce5ce140r341:FQ.R:=.le (.v 3) (.k 293)
private noncomputable def lpa0ce5ce140r342:FQ.R:=.le (.add (.k 293) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r343:FQ.R:=.le (.v 15) (.mul (16) (.k 22))
private noncomputable def lpa0ce5ce140r344:FQ.R:=.le (.mul (4) (.add (.k 77) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r345:FQ.R:=.le (.v 15) (.mul (16) (.k 23))
private noncomputable def lpa0ce5ce140r346:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 15)
private noncomputable def lpa0ce5ce140r347:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul (2) (.v 6))) (.mul (4) (.k 64))
private noncomputable def lpa0ce5ce140r348:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 15)
private noncomputable def lpa0ce5ce140r349:FQ.R:=.le (.v 7) (.k 533)
private noncomputable def lpa0ce5ce140r350:FQ.R:=.le (.add (.k 533) (.k 1)) (.v 7)
private noncomputable def lpa0ce5ce140r351:FQ.R:=.le (.v 15) (.mul (16) (.k 25))
private noncomputable def lpa0ce5ce140r352:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r353:FQ.R:=.le (.v 15) (.mul (16) (.k 26))
private noncomputable def lpa0ce5ce140r354:FQ.R:=.le (.mul (4) (.add (.k 90) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r355:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 15)
private noncomputable def lpa0ce5ce140r356:FQ.R:=.le (.mul (2) (.add (.neg (.k 57)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r357:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 15)
private noncomputable def lpa0ce5ce140r358:FQ.R:=.le (.mul (2) (.add (.neg (.k 49)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r359:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpa0ce5ce140r360:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 14)) (.mul (3) (.v 6)))
private noncomputable def lpa0ce5ce140r361:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpa0ce5ce140r362:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def lpa0ce5ce140r363:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpa0ce5ce140r364:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def lpa0ce5ce140r365:FQ.R:=.le (.mul (4) (.add (.k 74) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r366:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r367:FQ.R:=.le (.v 7) (.k 405)
private noncomputable def lpa0ce5ce140r368:FQ.R:=.le (.add (.k 405) (.k 1)) (.v 7)
private noncomputable def lpa0ce5ce140r369:FQ.R:=.le (.mul (4) (.add (.k 91) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r370:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 56))
private noncomputable def lpa0ce5ce140r371:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lpa0ce5ce140r372:FQ.R:=.le (.v 3) (.k 381)
private noncomputable def lpa0ce5ce140r373:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.v 14))
private noncomputable def lpa0ce5ce140r374:FQ.R:=.le (.add (.k 381) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r375:FQ.R:=.le (.mul (4) (.add (.k 100) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r376:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r377:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 64))
private noncomputable def lpa0ce5ce140r378:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r379:FQ.R:=.le (.v 3) (.k 433)
private noncomputable def lpa0ce5ce140r380:FQ.R:=.le (.add (.k 433) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r381:FQ.R:=.le (.mul (4) (.add (.k 113) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r382:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 72))
private noncomputable def lpa0ce5ce140r383:FQ.R:=.le (.mul (4) (.add (.k 72) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r384:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6)))
private noncomputable def lpa0ce5ce140r385:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpa0ce5ce140r386:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r387:FQ.R:=.le (.mul (8) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r388:FQ.R:=.eq (.v 10) (.mul (2) (.v 14))
private noncomputable def lpa0ce5ce140r389:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lpa0ce5ce140r390:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def lpa0ce5ce140r391:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.v 14))
private noncomputable def lpa0ce5ce140r392:FQ.R:=.eq (.v 10) (.mul (2) (.v 15))
private noncomputable def lpa0ce5ce140r393:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.v 15))
private noncomputable def lpa0ce5ce140r394:FQ.R:=.le (.mul (11) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r395:FQ.R:=.le (.v 4) (.k 341)
private noncomputable def lpa0ce5ce140r396:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def lpa0ce5ce140r397:FQ.R:=.le (.v 3) (.k 385)
private noncomputable def lpa0ce5ce140r398:FQ.R:=.le (.add (.k 385) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r399:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 96))
private noncomputable def lpa0ce5ce140r400:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 101))
private noncomputable def lpa0ce5ce140r401:FQ.R:=.le (.v 3) (.k 453)
private noncomputable def lpa0ce5ce140r402:FQ.R:=.le (.add (.k 453) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r403:FQ.R:=.le (.mul (4) (.add (.k 119) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r404:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 117))
private noncomputable def lpa0ce5ce140r405:FQ.R:=.le (.v 3) (.k 521)
private noncomputable def lpa0ce5ce140r406:FQ.R:=.le (.add (.k 521) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r407:FQ.R:=.le (.mul (4) (.add (.k 136) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r408:FQ.R:=.le (.v 3) (.k 589)
private noncomputable def lpa0ce5ce140r409:FQ.R:=.le (.add (.k 589) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r410:FQ.R:=.le (.mul (16) (.add (.k 28) (.k 1))) (.v 14)
private noncomputable def lpa0ce5ce140r411:FQ.R:=.le (.mul (2) (.add (.neg (.k 150)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r412:FQ.R:=.le (.mul (2) (.add (.neg (.k 145)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r413:FQ.R:=.le (.mul (2) (.add (.neg (.k 134)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r414:FQ.R:=.le (.sub (.sub (.v 4) (.v 10)) (.v 6)) (.mul (2) (.neg (.k 86)))
private noncomputable def lpa0ce5ce140r415:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 91))
private noncomputable def lpa0ce5ce140r416:FQ.R:=.le (.mul (4) (.add (.k 92) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpa0ce5ce140r417:FQ.R:=.le (.mul (2) (.add (.neg (.k 88)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r418:FQ.R:=.le (.mul (2) (.add (.neg (.k 87)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r419:FQ.R:=.le (.mul (2) (.add (.neg (.k 86)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpa0ce5ce140r420:FQ.R:=.eq (.v 10) (.mul (3) (.v 14))
private noncomputable def lpa0ce5ce140r421:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.v 14))
private noncomputable def lpa0ce5ce140r422:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.v 14))
private noncomputable def lpa0ce5ce140r423:FQ.R:=.le (.mul (17) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa0ce5ce140r424:FQ.R:=.le (.mul (4) (.v 14)) (.v 10)
private noncomputable def lpa0ce5ce140r425:FQ.R:=.le (.mul (4) (.v 14)) (.v 8)
private noncomputable def lpa0ce5ce140r426:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def lpa0ce5ce140r427:FQ.R:=.le (.mul (-5) (.v 15)) (.v 13)
private noncomputable def lpa0ce5ce140r428:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpa0ce5ce140r429:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def lpa0ce5ce140r430:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def lpa0ce5ce140r431:FQ.R:=.le (.mul (2) (.v 15)) (.v 13)
private noncomputable def lpa0ce5ce140r432:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 12)
private noncomputable def lpa0ce5ce140r433:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def lpa0ce5ce140r434:FQ.R:=.le (.mul (9) (.v 15)) (.v 13)
private noncomputable def lpa0ce5ce140r435:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 8)
private noncomputable def lpa0ce5ce140r436:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def lpa0ce5ce140r437:FQ.R:=.le (.add (.mul (-3) (.v 15)) (.mul (3) (.v 16))) (.v 13)
private noncomputable def lpa0ce5ce140r438:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 16)
private noncomputable def lpa0ce5ce140r439:FQ.R:=.le (.v 16) (.k 1682)
private noncomputable def lpa0ce5ce140r440:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 15)
private noncomputable def lpa0ce5ce140r441:FQ.R:=.le (.v 16) (.k 2002)
private noncomputable def lpa0ce5ce140r442:FQ.R:=.le (.v 16) (.k 2322)
private noncomputable def lpa0ce5ce140r443:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 16))
private noncomputable def lpa0ce5ce140r444:FQ.R:=.le (.v 16) (.k 828)
private noncomputable def lpa0ce5ce140r445:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpa0ce5ce140r446:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa0ce5ce140r447:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 16))
private noncomputable def lpa0ce5ce140r448:FQ.R:=.le (.v 16) (.k 2108)
private noncomputable def lpa0ce5ce140r449:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 16)
private noncomputable def lpa0ce5ce140r450:FQ.R:=.le (.v 16) (.k 1042)
private noncomputable def lpa0ce5ce140r451:FQ.R:=.le (.v 16) (.k 1362)
private noncomputable def lpa0ce5ce140r452:FQ.R:=.le (.v 16) (.k 428)
private noncomputable def lpa0ce5ce140r453:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def lpa0ce5ce140r454:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def lpa0ce5ce140r455:FQ.R:=.le (.k 256) (.v 16)
private noncomputable def lpa0ce5ce140r456:FQ.R:=.le (.v 16) (.v 10)
private noncomputable def lpa0ce5ce140r457:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 16))
private noncomputable def lpa0ce5ce140r458:FQ.R:=.le (.mul (-4) (.v 16)) (.v 13)
private noncomputable def lpa0ce5ce140r459:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 17)
private noncomputable def lpa0ce5ce140r460:FQ.R:=.le (.v 17) (.k 1682)
@[reducible] private noncomputable def lpa0ce5ce140c0:List FQ.C:=[⟨[lpa0ce5ce140r0,lpa0ce5ce140r1],[1,1]⟩]
private theorem lpa0ce5ce140k0:FQ.allOk 1 lpa0ce5ce140c0=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c1:List FQ.C:=[⟨[lpa0ce5ce140r2,lpa0ce5ce140r3,lpa0ce5ce140r4,lpa0ce5ce140r5],[2,1,1,3]⟩]
private theorem lpa0ce5ce140k1:FQ.allOk 3 lpa0ce5ce140c1=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c2:List FQ.C:=[⟨[lpa0ce5ce140r6,lpa0ce5ce140r7,lpa0ce5ce140r8],[1,1,1]⟩]
private theorem lpa0ce5ce140k2:FQ.allOk 4 lpa0ce5ce140c2=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c3:List FQ.C:=[⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r11,lpa0ce5ce140r12,lpa0ce5ce140r13],[-1,1,1,3,1]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r15,lpa0ce5ce140r16,lpa0ce5ce140r17,lpa0ce5ce140r18],[16,1,4,4,6]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r20,lpa0ce5ce140r21,lpa0ce5ce140r22,lpa0ce5ce140r23],[2,1,1,1,-3,1]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r11,lpa0ce5ce140r24,lpa0ce5ce140r25],[-1,1,1,3,1]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r11,lpa0ce5ce140r26,lpa0ce5ce140r27],[-1,1,1,3,1]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r11,lpa0ce5ce140r28,lpa0ce5ce140r29],[1,2,2,3,2]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r11,lpa0ce5ce140r30,lpa0ce5ce140r18],[1,2,2,3,2]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r11,lpa0ce5ce140r32,lpa0ce5ce140r25],[1,2,2,3,4]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r11,lpa0ce5ce140r33,lpa0ce5ce140r34],[1,2,2,3,4]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r11,lpa0ce5ce140r35,lpa0ce5ce140r36],[1,2,2,3,4]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r11,lpa0ce5ce140r37,lpa0ce5ce140r38],[-1,1,1,3,2]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r11,lpa0ce5ce140r39,lpa0ce5ce140r40],[-1,1,1,3,2]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r11,lpa0ce5ce140r41,lpa0ce5ce140r42],[-1,1,1,3,2]⟩]
private theorem lpa0ce5ce140k3:FQ.allOk 6 lpa0ce5ce140c3=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c4:List FQ.C:=[⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r43,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r46,lpa0ce5ce140r47],[-2,6,-1,6,16,10,4]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r48,lpa0ce5ce140r49,lpa0ce5ce140r50,lpa0ce5ce140r51,lpa0ce5ce140r52],[16,-4,1,8,4,6]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r43,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r53,lpa0ce5ce140r54],[4,8,-3,8,48,10,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r43,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r55,lpa0ce5ce140r56],[-2,6,-1,6,16,10,4]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r48,lpa0ce5ce140r49,lpa0ce5ce140r57,lpa0ce5ce140r58,lpa0ce5ce140r59],[16,-4,1,8,4,6]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r43,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r60,lpa0ce5ce140r61],[4,8,-3,8,48,10,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r43,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r62,lpa0ce5ce140r63],[3,6,-1,6,16,5,4]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r43,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r64,lpa0ce5ce140r65],[4,8,-3,8,48,10,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r43,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r66,lpa0ce5ce140r67],[4,8,-3,8,48,10,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r68,lpa0ce5ce140r69,lpa0ce5ce140r70,lpa0ce5ce140r71,lpa0ce5ce140r72],[80,24,7,14,3,12,17]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r73,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r74,lpa0ce5ce140r75],[4,8,3,8,48,13,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r73,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r76,lpa0ce5ce140r77],[4,8,3,8,48,13,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r73,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r60,lpa0ce5ce140r78],[4,8,3,8,48,13,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r10,lpa0ce5ce140r73,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r64,lpa0ce5ce140r79],[4,8,3,8,48,13,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r80,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r76,lpa0ce5ce140r81],[4,8,3,8,48,17,12]⟩,⟨[lpa0ce5ce140r9,lpa0ce5ce140r31,lpa0ce5ce140r80,lpa0ce5ce140r44,lpa0ce5ce140r45,lpa0ce5ce140r82,lpa0ce5ce140r83],[4,8,3,8,48,17,12]⟩]
private theorem lpa0ce5ce140k4:FQ.allOk 7 lpa0ce5ce140c4=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c5:List FQ.C:=[⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r86,lpa0ce5ce140r87,lpa0ce5ce140r88,lpa0ce5ce140r89],[5,3,3,3,1,2,6,4]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r90,lpa0ce5ce140r91,lpa0ce5ce140r92,lpa0ce5ce140r93,lpa0ce5ce140r94,lpa0ce5ce140r95],[7,6,16,2,-8,3,3,12]⟩]
private theorem lpa0ce5ce140k5:FQ.allOk 7 lpa0ce5ce140c5=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c6:List FQ.C:=[⟨[lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r96,lpa0ce5ce140r97,lpa0ce5ce140r98,lpa0ce5ce140r99,lpa0ce5ce140r100,lpa0ce5ce140r101,lpa0ce5ce140r102,lpa0ce5ce140r103],[32,4,8,8,8,-1,4,9,20,24]⟩,⟨[lpa0ce5ce140r2,lpa0ce5ce140r104,lpa0ce5ce140r96,lpa0ce5ce140r85,lpa0ce5ce140r105,lpa0ce5ce140r106,lpa0ce5ce140r98,lpa0ce5ce140r107,lpa0ce5ce140r108,lpa0ce5ce140r109],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lpa0ce5ce140r2,lpa0ce5ce140r104,lpa0ce5ce140r96,lpa0ce5ce140r85,lpa0ce5ce140r105,lpa0ce5ce140r106,lpa0ce5ce140r98,lpa0ce5ce140r107,lpa0ce5ce140r108,lpa0ce5ce140r110],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r111,lpa0ce5ce140r112,lpa0ce5ce140r113,lpa0ce5ce140r114,lpa0ce5ce140r115,lpa0ce5ce140r116,lpa0ce5ce140r117,lpa0ce5ce140r118],[14,10,4,12,8,-3,6,6,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r121,lpa0ce5ce140r122,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r124,lpa0ce5ce140r125],[14,4,12,8,-3,6,6,10,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r121,lpa0ce5ce140r122,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r126,lpa0ce5ce140r127],[14,4,12,8,-3,6,6,10,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r111,lpa0ce5ce140r112,lpa0ce5ce140r113,lpa0ce5ce140r114,lpa0ce5ce140r128,lpa0ce5ce140r116,lpa0ce5ce140r117,lpa0ce5ce140r129],[14,13,4,12,8,3,6,6,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r121,lpa0ce5ce140r130,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r126,lpa0ce5ce140r131],[14,4,12,8,3,6,6,13,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r121,lpa0ce5ce140r130,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r132,lpa0ce5ce140r133],[14,4,12,8,3,6,6,13,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r86,lpa0ce5ce140r87,lpa0ce5ce140r134,lpa0ce5ce140r135,lpa0ce5ce140r136,lpa0ce5ce140r137],[15,9,9,41,3,22,4,16,34,16]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r138,lpa0ce5ce140r139,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r101,lpa0ce5ce140r140],[14,4,12,8,3,6,6,17,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r138,lpa0ce5ce140r139,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r141,lpa0ce5ce140r142],[14,4,12,8,3,6,6,17,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r138,lpa0ce5ce140r139,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r143,lpa0ce5ce140r144],[14,4,12,8,3,6,6,17,12]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r119,lpa0ce5ce140r120,lpa0ce5ce140r138,lpa0ce5ce140r139,lpa0ce5ce140r123,lpa0ce5ce140r117,lpa0ce5ce140r145,lpa0ce5ce140r146],[14,4,12,8,3,6,6,17,12]⟩]
private theorem lpa0ce5ce140k6:FQ.allOk 9 lpa0ce5ce140c6=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c7:List FQ.C:=[⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r147,lpa0ce5ce140r148,lpa0ce5ce140r149,lpa0ce5ce140r150,lpa0ce5ce140r151,lpa0ce5ce140r152,lpa0ce5ce140r153],[10,14,6,6,2,2,12,1,6,11,10]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r147,lpa0ce5ce140r148,lpa0ce5ce140r149,lpa0ce5ce140r150,lpa0ce5ce140r151,lpa0ce5ce140r154,lpa0ce5ce140r155],[20,28,12,12,4,4,24,-3,12,27,20]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r147,lpa0ce5ce140r148,lpa0ce5ce140r149,lpa0ce5ce140r150,lpa0ce5ce140r151,lpa0ce5ce140r156,lpa0ce5ce140r157],[10,14,6,6,2,2,12,1,6,11,10]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r147,lpa0ce5ce140r148,lpa0ce5ce140r149,lpa0ce5ce140r150,lpa0ce5ce140r151,lpa0ce5ce140r158,lpa0ce5ce140r159],[20,28,12,12,4,4,24,-3,12,27,20]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r147,lpa0ce5ce140r148,lpa0ce5ce140r149,lpa0ce5ce140r150,lpa0ce5ce140r151,lpa0ce5ce140r160,lpa0ce5ce140r161],[10,14,6,6,2,2,12,1,6,11,10]⟩,⟨[lpa0ce5ce140r14,lpa0ce5ce140r19,lpa0ce5ce140r84,lpa0ce5ce140r85,lpa0ce5ce140r147,lpa0ce5ce140r148,lpa0ce5ce140r149,lpa0ce5ce140r150,lpa0ce5ce140r151,lpa0ce5ce140r162,lpa0ce5ce140r163],[20,28,12,12,4,4,24,-3,12,27,20]⟩]
private theorem lpa0ce5ce140k7:FQ.allOk 10 lpa0ce5ce140c7=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c8:List FQ.C:=[⟨[lpa0ce5ce140r164,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r166,lpa0ce5ce140r167,lpa0ce5ce140r168,lpa0ce5ce140r169,lpa0ce5ce140r170,lpa0ce5ce140r171,lpa0ce5ce140r172,lpa0ce5ce140r173,lpa0ce5ce140r174,lpa0ce5ce140r175],[2,131174520,3953646978,3400157104,1063061236,20,1040385375,400,800,1040383775,5107853080,-3159193584,204572724,146306444]⟩]
private theorem lpa0ce5ce140k8:FQ.allOk 13 lpa0ce5ce140c8=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c9:List FQ.C:=[⟨[lpa0ce5ce140r164,lpa0ce5ce140r165,lpa0ce5ce140r176,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r147,lpa0ce5ce140r166,lpa0ce5ce140r167,lpa0ce5ce140r168,lpa0ce5ce140r169,lpa0ce5ce140r177,lpa0ce5ce140r171,lpa0ce5ce140r172,lpa0ce5ce140r178,lpa0ce5ce140r179],[2,131174520,204572724,3953646978,3400159504,800,1063061236,20,1040384175,400,96,1040384175,5107853880,-789798596,146306444]⟩,⟨[lpa0ce5ce140r164,lpa0ce5ce140r165,lpa0ce5ce140r176,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r147,lpa0ce5ce140r166,lpa0ce5ce140r167,lpa0ce5ce140r169,lpa0ce5ce140r180,lpa0ce5ce140r177,lpa0ce5ce140r172,lpa0ce5ce140r181,lpa0ce5ce140r182],[1,65587260,102286362,936439314,659695577,400,531530618,10,200,1040384175,102286458,2553926940,-394899298,73153222]⟩,⟨[lpa0ce5ce140r164,lpa0ce5ce140r165,lpa0ce5ce140r176,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r147,lpa0ce5ce140r166,lpa0ce5ce140r167,lpa0ce5ce140r169,lpa0ce5ce140r180,lpa0ce5ce140r177,lpa0ce5ce140r172,lpa0ce5ce140r183,lpa0ce5ce140r184],[1,65587260,102286362,936439314,659695577,400,531530618,10,200,1040384175,204572868,2553926940,394899298,73153222]⟩,⟨[lpa0ce5ce140r164,lpa0ce5ce140r165,lpa0ce5ce140r176,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r167,lpa0ce5ce140r169,lpa0ce5ce140r170,lpa0ce5ce140r177,lpa0ce5ce140r186,lpa0ce5ce140r187,lpa0ce5ce140r188,lpa0ce5ce140r189,lpa0ce5ce140r190],[4,262349040,409145448,8692953368,9430046748,2126122472,40,800,4161536700,727730211,5684291092,6054171060,4161538300,1136875659,292612888]⟩]
private theorem lpa0ce5ce140k9:FQ.allOk 14 lpa0ce5ce140c9=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c10:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r170,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r198,lpa0ce5ce140r199],[1,65587260,102286362,1297795851,936438914,435039534,96491084,10,5286263480,200,4062193967,2264453688,226102051,1206227077,73153222,1136875659]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r199],[1,65587260,102286362,1297795851,616660552,319778362,851308980,10,2538208,200,1042922383,1704982651,2715862869,30755192,73153222,1891693555]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r203,lpa0ce5ce140r204,lpa0ce5ce140r205,lpa0ce5ce140r206,lpa0ce5ce140r175],[1,408039277,2508354107,319778362,851308980,10,2538208,200,1042922383,65587260,104279932,1001936981,889756574,188704474,73153222,102286362]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r203,lpa0ce5ce140r204,lpa0ce5ce140r207,lpa0ce5ce140r206,lpa0ce5ce140r208],[1,102286362,1259348257,4530750429,531530618,10,3407774128,200,4448158303,65587260,616352534,1001936981,38447594,2553926940,73153222,614358964]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r203,lpa0ce5ce140r204,lpa0ce5ce140r207,lpa0ce5ce140r209,lpa0ce5ce140r210],[1,102286362,1259348257,4530750429,531530618,10,3407774128,200,4448158303,65587260,1552457574,1001936981,38447594,2553926940,394899298,73153222]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r211,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r203,lpa0ce5ce140r204,lpa0ce5ce140r207,lpa0ce5ce140r212,lpa0ce5ce140r201],[1,102286362,1259348257,7938524557,3407774128,531530618,10,200,1040384175,65587260,1757030394,1001936981,38447594,2553926940,394899298,73153222]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r168,lpa0ce5ce140r169,lpa0ce5ce140r213,lpa0ce5ce140r180,lpa0ce5ce140r196,lpa0ce5ce140r214,lpa0ce5ce140r215,lpa0ce5ce140r216,lpa0ce5ce140r217,lpa0ce5ce140r218],[2,131174520,3080812889,639556724,1702617960,20,804569402,400,144873025,1791022300,410,246041536,1042922383,2135048482,204572724,146306444]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r220,lpa0ce5ce140r175,lpa0ce5ce140r210,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r223,lpa0ce5ce140r224],[1,65587260,1976823489,531530618,10,510785388,1559495830,-394899298,102286362,73153222,4448158303,200,1274944888,1040384175,517287070,1551169963]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r220,lpa0ce5ce140r175,lpa0ce5ce140r210,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r223,lpa0ce5ce140r224],[2,131174520,3953646978,1063061236,20,1040384575,1021570776,3118991660,-789798596,204572724,146306444,1040384175,8896316606,2549889776,1034574140,3102339926]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r227,lpa0ce5ce140r228],[1,65587260,102286362,1976823489,531530618,10,510785388,1559495830,394899298,73153222,4448158303,200,1274944888,1040384175,517287118,1551169963]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r227,lpa0ce5ce140r228],[2,131174520,204572724,3953646978,1063061236,20,1040384575,1021570776,3118991660,789798596,146306444,1040384175,8896316606,2549889776,1034574236,3102339926]⟩]
private theorem lpa0ce5ce140k10:FQ.allOk 15 lpa0ce5ce140c10=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c11:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r231,lpa0ce5ce140r198,lpa0ce5ce140r232],[2,131174520,204572724,2595591702,2746675948,1634454372,1576442816,1396234146,2459295382,20,400,693589450,444765998,2405016050,929763,146306444,2270032266]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r233],[3,196761780,306859086,10760077423,7945033454,6484678146,3467689193,5062281047,30,600,1040384175,9277406679,11847551919,-370229838,219459666,7525062321,6866689870]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r234,lpa0ce5ce140r235],[24,2454872688,5785194724,48177254796,3024098276,11682428612,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r223,lpa0ce5ce140r236],[2,131174520,204572724,2595591702,1634454372,1576442816,1396234146,2459295382,20,400,693589450,2405016050,439849095,146306444,2270032266,4916903,2746675948]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r237,lpa0ce5ce140r238,lpa0ce5ce140r4],[8,818290896,10382366808,36246003432,1387180500,4252244944,80,1600,2774357800,524698080,307580752,2989044071,585225776,4161538300,24592953820,11047161607,32810908624]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r223,lpa0ce5ce140r240,lpa0ce5ce140r241,lpa0ce5ce140r222],[2,204572724,2595591702,2746675948,1396234146,2459295382,20,400,131174520,2536190570,439849095,146306444,2270032266,4916903,-940864922,-2270032266,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r242,lpa0ce5ce140r243],[12,787047120,1227436344,15573550212,31780133816,12205332844,13870756772,20249124188,120,2400,4161536700,19923448196,1952425583,877838664,16366869544,6209522301,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r244,lpa0ce5ce140r245,lpa0ce5ce140r4],[8,818290896,10382366808,36246003432,1387180500,4252244944,80,1600,2774357800,524698080,307580752,2989044071,585225776,4161538300,24592953820,11047161607,32810908624]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r242,lpa0ce5ce140r240,lpa0ce5ce140r241,lpa0ce5ce140r222],[2,204572724,2595591702,2746675948,1396234146,2459295382,20,400,131174520,2536190570,439849095,146306444,2270032266,4916903,-940864922,-2270032266,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r246,lpa0ce5ce140r247],[12,1227436344,2892597362,24088627398,1512049138,5841214306,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r248,lpa0ce5ce140r249],[24,2454872688,5785194724,48177254796,3024098276,11682428612,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r250,lpa0ce5ce140r251],[6,393523560,613718172,21520154846,15890066908,12969356292,6935378386,10124562094,60,1200,2080768350,23695103838,2692885259,438919332,15050124642,15121468423,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r252,lpa0ce5ce140r253],[12,1227436344,2892597362,24088627398,1512049138,5841214306,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r254,lpa0ce5ce140r255],[12,787047120,1227436344,15573550212,31780133816,12205332844,13870756772,20249124188,120,2400,4161536700,19923448196,1952425583,877838664,16366869544,6209522301,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r256,lpa0ce5ce140r257],[9,920577258,11680162659,21992733330,3072156469,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r258,lpa0ce5ce140r259],[12,787047120,1227436344,15573550212,31780133816,12205332844,13870756772,20249124188,120,2400,4161536700,19923448196,1952425583,877838664,16366869544,6209522301,13733379740]⟩]
private theorem lpa0ce5ce140k11:FQ.allOk 16 lpa0ce5ce140c11=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c12:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r260,lpa0ce5ce140r261,lpa0ce5ce140r4],[8,818290896,10382366808,36246003432,1387180500,4252244944,80,1600,2774357800,524698080,307580752,2989044071,585225776,4161538300,24592953820,11047161607,32810908624]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r258,lpa0ce5ce140r240,lpa0ce5ce140r241,lpa0ce5ce140r222],[2,204572724,2595591702,2746675948,1396234146,2459295382,20,400,131174520,2536190570,439849095,146306444,2270032266,4916903,-940864922,-2270032266,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r262,lpa0ce5ce140r263],[12,1227436344,2892597362,24088627398,1512049138,5841214306,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r264,lpa0ce5ce140r265],[24,2454872688,5785194724,48177254796,3024098276,11682428612,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r266,lpa0ce5ce140r267],[6,393523560,613718172,21520154846,15890066908,12969356292,6935378386,10124562094,60,1200,2080768350,23695103838,2692885259,438919332,15050124642,15121468423,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r268,lpa0ce5ce140r269],[12,1227436344,2892597362,24088627398,1512049138,5841214306,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r270,lpa0ce5ce140r271],[12,787047120,1227436344,15573550212,31780133816,12205332844,13870756772,20249124188,120,2400,4161536700,19923448196,1952425583,877838664,16366869544,6209522301,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r272,lpa0ce5ce140r273],[9,920577258,11680162659,21992733330,3072156469,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r274,lpa0ce5ce140r275],[12,787047120,1227436344,15573550212,31780133816,12205332844,13870756772,20249124188,120,2400,4161536700,19923448196,1952425583,877838664,16366869544,6209522301,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r276,lpa0ce5ce140r277],[9,920577258,11680162659,21992733330,3072156469,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r278,lpa0ce5ce140r279],[12,1227436344,2892597362,24088627398,1512049138,5841214306,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r280,lpa0ce5ce140r281],[24,2454872688,5785194724,48177254796,3024098276,11682428612,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r282,lpa0ce5ce140r283],[6,393523560,613718172,21520154846,15890066908,12969356292,6935378386,10124562094,60,1200,2080768350,23695103838,2692885259,438919332,15050124642,15121468423,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r284,lpa0ce5ce140r285],[12,1227436344,2892597362,24088627398,1512049138,5841214306,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r286,lpa0ce5ce140r287],[12,787047120,1227436344,15573550212,31780133816,12205332844,13870756772,20249124188,120,2400,4161536700,19923448196,1952425583,877838664,16366869544,6209522301,13733379740]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r288,lpa0ce5ce140r289],[9,920577258,11680162659,21992733330,3072156469,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩]
private theorem lpa0ce5ce140k12:FQ.allOk 16 lpa0ce5ce140c12=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c13:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r197,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r290],[2,131174520,204572724,2595591702,2746675948,1634454372,1576442816,1396234146,2459295382,20,400,693589450,2405016050,439849095,146306444,2270032266,4916903]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r200,lpa0ce5ce140r201,lpa0ce5ce140r232,lpa0ce5ce140r291],[2,204572724,2595591702,2746675948,1634454372,1576442816,1396234146,2459295382,20,400,693589450,131174520,2541107473,439849095,146306444,2270032266,2536190570]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r214,lpa0ce5ce140r175,lpa0ce5ce140r292,lpa0ce5ce140r293,lpa0ce5ce140r294],[2,131174520,2595591702,1233321104,639556724,1702617960,20,5076416,400,2085844766,2808499963,5431725738,246041536,204572724,1891693555,146306444,1891693555]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r211,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r214,lpa0ce5ce140r295,lpa0ce5ce140r296,lpa0ce5ce140r297,lpa0ce5ce140r294],[2,131174520,2595591702,1238397520,5076416,639556724,1702617960,20,400,2080768350,2350096964,5431725738,246041536,1891693555,204572724,146306444,1891693555]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r214,lpa0ce5ce140r298,lpa0ce5ce140r299,lpa0ce5ce140r218,lpa0ce5ce140r294],[2,131174520,2595591702,1233321104,639556724,1702617960,20,5076416,400,2085844766,1482548517,5431725738,246041536,204572724,1687120831,146306444,1891693555]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r180,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r214,lpa0ce5ce140r215,lpa0ce5ce140r298,lpa0ce5ce140r291,lpa0ce5ce140r300,lpa0ce5ce140r294],[3,1399522763,3100721363,959335086,2553926940,30,600,627287735,2493864790,196761780,548282922,369062304,1250739707,306859086,855141393,219459666,965238084]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r303,lpa0ce5ce140r304,lpa0ce5ce140r305,lpa0ce5ce140r306,lpa0ce5ce140r307,lpa0ce5ce140r175,lpa0ce5ce140r308],[14,918221640,5963809070,20803045660,24319438130,7350201094,140,2800,4855126150,1459919048,19175578614,12205332844,5851165660,-17060458994,4249176797,1432009068,1024145108]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r309,lpa0ce5ce140r310,lpa0ce5ce140r311,lpa0ce5ce140r312,lpa0ce5ce140r222],[2,131174520,204572724,325559436,476643682,940864922,3666266412,189263116,20,400,3057377,2405016050,2270032266,-2270032266,439849095,146306444,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r313,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r310,lpa0ce5ce140r311,lpa0ce5ce140r312,lpa0ce5ce140r314,lpa0ce5ce140r315],[2,131174520,204572724,2595591702,2746675948,940864922,1396234146,2459295382,20,2080769150,3057377,2405016050,-2270032266,439849095,146306444,400,2270032266]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r303,lpa0ce5ce140r304,lpa0ce5ce140r306,lpa0ce5ce140r316,lpa0ce5ce140r175,lpa0ce5ce140r317],[2,131174520,1019148886,1170233132,1634454372,2972676962,882852566,20,400,693589450,206700338,2405016050,1576442816,-2270032266,439849095,204572724,146306444]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r195,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r318,lpa0ce5ce140r310,lpa0ce5ce140r319,lpa0ce5ce140r320,lpa0ce5ce140r222,lpa0ce5ce140r321],[2,131174520,204572724,6204503622,639556724,1702617960,20,400,898049358,1136213984,1648338628,1187795408,-1891693555,61510384,146306444,1182719792,1891693555]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r309,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r319,lpa0ce5ce140r320,lpa0ce5ce140r222,lpa0ce5ce140r322,lpa0ce5ce140r235],[12,787047120,1227436344,2906643980,7551764260,23904173200,182291332,120,2400,15050124642,-13858515437,-14906739982,2877416411,877838664,12484614900,1191609205,707778417]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r197,lpa0ce5ce140r309,lpa0ce5ce140r310,lpa0ce5ce140r319,lpa0ce5ce140r320,lpa0ce5ce140r222,lpa0ce5ce140r223],[2,131174520,204572724,325559436,476643682,940864922,3666266412,189263116,20,400,2405016050,2270032266,-2270032266,439849095,146306444,2080769150,1197851]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r313,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r310,lpa0ce5ce140r319,lpa0ce5ce140r320,lpa0ce5ce140r314,lpa0ce5ce140r315],[2,131174520,204572724,2595591702,2746675948,940864922,1396234146,2459295382,20,2080769150,1197851,2405016050,-2270032266,439849095,146306444,400,2270032266]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r314,lpa0ce5ce140r4,lpa0ce5ce140r327],[12,787047120,212360974,14414862090,6378367416,120,9307019778,2764988,3102339926,6129424656,24918629812,-4738791576,1227436344,877838664,7718224617,44070879858,7718222217]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r328,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r94],[3,196761780,4890086292,1594591854,30,1040384175,691247,2553926540,6621395445,1040385375,6229657453,-1184697894,306859086,219459666,8142549234,600,1339461013]⟩]
private theorem lpa0ce5ce140k13:FQ.allOk 16 lpa0ce5ce140c13=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c14:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r329,lpa0ce5ce140r330],[3,196761780,299076038,2809316742,1594591854,30,3594311515,10782934545,10391195753,-1184697894,306859086,219459666,13344474909,600,3121152525,3121153725,4160847053]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r302,lpa0ce5ce140r303,lpa0ce5ce140r306,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r332],[1,65587260,1297795851,4530750429,3594311515,531530618,10,8197881689,6121098789,-3594311515,-394899298,102286362,73153222,4448158303,200,1040384175,6148238455]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r334,lpa0ce5ce140r335],[12,787047120,6378367416,120,18123001716,50207466848,40733217724,-10669262043,1227436344,877838664,53377899636,2400,4161538300,15034066404,12484610100,19770999878,23721881868]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r336,lpa0ce5ce140r337],[8,524698080,10382366808,36246003432,4161538300,4252244944,80,-4161538300,217117328,2989044071,818290896,585225776,35585266424,1600,8323073400,24592953820,20492284858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r338,lpa0ce5ce140r339],[132,8657518320,228806785312,260940700548,70162041576,1320,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,587156895996,26400,137330711100,93070197780,77528083282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r340,lpa0ce5ce140r341],[12,787047120,6378367416,120,18123001716,50207466848,40733217724,-10669262043,1227436344,877838664,53377899636,2400,4161538300,15034066404,12484610100,19770999878,23721881868]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r342,lpa0ce5ce140r343],[8,524698080,10382366808,36246003432,4161538300,4252244944,80,-4161538300,217117328,2989044071,818290896,585225776,35585266424,1600,8323073400,24592953820,20492284858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r344,lpa0ce5ce140r345],[132,8657518320,228806785312,260940700548,70162041576,1320,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,587156895996,26400,137330711100,93070197780,77528083282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r346,lpa0ce5ce140r347],[2,131174520,3953646978,1063061236,20,1702617960,4067469305,3459515252,-789798596,204572724,146306444,8896316606,400,1187795408,2080768350,694050548,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r303,lpa0ce5ce140r306,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r348,lpa0ce5ce140r349],[1,65587260,1297795851,4530750429,3594311515,531530618,10,6121098789,-3594311515,-394899298,102286362,73153222,4448158303,200,1040384175,8197881689,6148238455]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r350,lpa0ce5ce140r351],[3,196761780,299076038,2809316742,1594591854,30,3594311515,10782934545,10391195753,-1184697894,306859086,219459666,13344474909,600,3121152525,3121153725,4160847053]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r352,lpa0ce5ce140r353],[132,8657518320,228806785312,260940700548,70162041576,1320,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,587156895996,26400,137330711100,93070197780,77528083282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r354],[10,655872600,19768234890,5315306180,100,8513089800,22070399154,20763681518,-3948301733,1022863620,731532220,44481583030,2000,3466105258,5927917088,10403841750,2764988]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r355,lpa0ce5ce140r356],[1,65587260,1976823489,531530618,10,851308980,2553926940,1729757626,-394899298,102286362,73153222,4448158303,200,593897704,1040384175,347025274,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r357,lpa0ce5ce140r358],[1,65587260,1976823489,531530618,10,851308980,2553926940,1729757626,-394899298,102286362,73153222,4448158303,200,593897704,1040384175,347025274,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r313,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r220,lpa0ce5ce140r175,lpa0ce5ce140r210,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r315],[6,393523560,1638536651,8739787209,3189183708,60,6242305050,1382494,6148238455,15323561640,12459314906,-2369395788,613718172,438919332,26688949818,1200,3121153725]⟩]
private theorem lpa0ce5ce140k14:FQ.allOk 16 lpa0ce5ce140c14=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c15:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r306,lpa0ce5ce140r328,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r221,lpa0ce5ce140r360],[3,196761780,26225426049,42064914414,4890086292,1594591854,30,1040384175,691247,1513542365,13592251287,6229657453,-1184697894,306859086,219459666,600,7444012832]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r216,lpa0ce5ce140r220,lpa0ce5ce140r175,lpa0ce5ce140r210,lpa0ce5ce140r225,lpa0ce5ce140r361,lpa0ce5ce140r94],[6,393523560,17915110394,10388618902,3189183708,60,3121153725,1382494,3027084730,9269392180,12459314906,-2369395788,613718172,438919332,3121152525,3027084730,10813859836]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r302,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r362,lpa0ce5ce140r4,lpa0ce5ce140r45],[6,393523560,2591548754,9269392180,3189183708,60,3121153725,1382494,3027084730,12459314906,-2369395788,613718172,438919332,3121152525,12296476910,14392472908,16806178714]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r216,lpa0ce5ce140r220,lpa0ce5ce140r175,lpa0ce5ce140r210,lpa0ce5ce140r240,lpa0ce5ce140r241,lpa0ce5ce140r222],[3,196761780,3893387553,7444012832,1594591854,30,600,691247,1513542365,6148238455,6229657453,-1184697894,306859086,219459666,-11248478911,1513542365,3121153725]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r302,lpa0ce5ce140r303,lpa0ce5ce140r306,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r332],[2,131174520,2595591702,9061500858,7188623030,1063061236,20,1040384575,16395763378,12242197578,-7188623030,-789798596,204572724,146306444,1040384175,8896316606,12296476910]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r329,lpa0ce5ce140r330],[6,393523560,598152076,5618633484,3189183708,60,3121153725,7188623030,21565869090,20782391506,-2369395788,613718172,438919332,3121152525,26688949818,6242307450,8321694106]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r336,lpa0ce5ce140r337],[8,524698080,10382366808,36246003432,4161538300,4252244944,80,4161538300,-4161538300,217117328,2989044071,818290896,585225776,4161536700,35585266424,24592953820,20492284858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r338,lpa0ce5ce140r339],[132,8657518320,228806785312,260940700548,70162041576,1320,68665381950,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,68665355550,587156895996,93070197780,77528083282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r342,lpa0ce5ce140r343],[8,524698080,10382366808,36246003432,4161538300,4252244944,80,4161538300,-4161538300,217117328,2989044071,818290896,585225776,4161536700,35585266424,24592953820,20492284858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r344,lpa0ce5ce140r345],[132,8657518320,228806785312,260940700548,70162041576,1320,68665381950,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,68665355550,587156895996,93070197780,77528083282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r346,lpa0ce5ce140r347],[2,131174520,3953646978,1063061236,20,1040384575,1702617960,4067469305,3459515252,-789798596,204572724,146306444,1040384175,8896316606,1187795408,694050548,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r303,lpa0ce5ce140r306,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r348,lpa0ce5ce140r349],[2,131174520,2595591702,9061500858,7188623030,1063061236,20,1040384575,12242197578,-7188623030,-789798596,204572724,146306444,1040384175,8896316606,16395763378,12296476910]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r350,lpa0ce5ce140r351],[6,393523560,598152076,5618633484,3189183708,60,3121153725,7188623030,21565869090,20782391506,-2369395788,613718172,438919332,3121152525,26688949818,6242307450,8321694106]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r352,lpa0ce5ce140r353],[132,8657518320,228806785312,260940700548,70162041576,1320,68665381950,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,68665355550,587156895996,93070197780,77528083282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r354],[10,655872600,19768234890,5315306180,100,5201922875,8513089800,22070399154,20763681518,-3948301733,1022863620,731532220,5201920875,44481583030,3466105258,5927917088,2764988]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r355,lpa0ce5ce140r356],[2,131174520,3953646978,1063061236,20,1040384575,1702617960,5107853880,3459515252,-789798596,204572724,146306444,1040384175,8896316606,1187795408,694050548,2080769150]⟩]
private theorem lpa0ce5ce140k15:FQ.allOk 16 lpa0ce5ce140c15=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c16:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r357,lpa0ce5ce140r358],[2,131174520,3953646978,1063061236,20,1040384575,1702617960,5107853880,3459515252,-789798596,204572724,146306444,1040384175,8896316606,1187795408,694050548,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r196,lpa0ce5ce140r318,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r220,lpa0ce5ce140r175,lpa0ce5ce140r210,lpa0ce5ce140r225,lpa0ce5ce140r363,lpa0ce5ce140r364],[12,787047120,23684513763,6378367416,120,6242307450,2764988,43895886989,18538784360,43131738180,24918629812,-4738791576,1227436344,877838664,6242305050,12484614900,9482012647]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r314,lpa0ce5ce140r4,lpa0ce5ce140r327],[6,393523560,613718172,7101250558,3189183708,60,4759690376,1382782,1232628502,-1061804870,3277073302,12459314906,2369395788,438919332,4018383039,21929259442,4018381839]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r94],[3,196761780,306859086,4890086292,1594591854,30,1040384175,691391,2553926540,6621395445,1040385375,6229657453,1184697894,219459666,8142549234,600,1339461013]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r196,lpa0ce5ce140r197,lpa0ce5ce140r310,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r332],[1,65587260,102286362,1297795851,4530750429,3594311515,531530618,10,8197881737,6121098789,-3594311515,394899298,73153222,4448158303,200,1040384175,6148238455]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r329,lpa0ce5ce140r235],[3,196761780,306859086,299076038,2809316742,1594591854,30,3594311515,10782934545,10391195753,1184697894,219459666,13344474909,600,3121152525,3121153725,4160846909]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r365,lpa0ce5ce140r238],[8,524698080,818290896,11894971568,15814587912,4252244944,80,6810471840,16269877220,13838061008,2118809809,585225776,35585266424,1600,8323073400,4161538300,4506489449]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r197,lpa0ce5ce140r310,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r366,lpa0ce5ce140r367],[1,65587260,102286362,1297795851,4530750429,3594311515,531530618,10,6121098789,-3594311515,394899298,73153222,4448158303,200,1040384175,8197881737,6148238455]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r368,lpa0ce5ce140r247],[3,196761780,306859086,299076038,2809316742,1594591854,30,3594311515,10782934545,10391195753,1184697894,219459666,13344474909,600,3121152525,3121153725,4160846909]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r369,lpa0ce5ce140r370],[2,131174520,204572724,398606064,3953646978,1063061236,20,1702617960,4067469305,3459515252,690648504,146306444,8896316606,400,2080768350,396600368,643784207]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r254,lpa0ce5ce140r372],[12,787047120,1227436344,6378367416,120,18123001716,50207466848,40733217724,10669262043,877838664,53377899636,2400,4161538300,15034066404,12484610100,25701470921,23721881868]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r373,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r374,lpa0ce5ce140r257],[8,524698080,818290896,10382366808,36246003432,4161538300,4252244944,80,-4161538300,217117328,2989044071,585225776,35585266424,1600,8323073400,24592953820,26640522929]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r375,lpa0ce5ce140r261],[132,8657518320,13501799784,228806785312,260940700548,70162041576,1320,31023399260,48809631660,212058129412,28859157891,9656225304,587156895996,26400,137330711100,93070197780,100795626391]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r376,lpa0ce5ce140r377],[2,131174520,204572724,3953646978,1063061236,20,1702617960,4067469305,3459515252,789798596,146306444,8896316606,400,1187795408,2080768350,694050644,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r378,lpa0ce5ce140r379],[12,787047120,1227436344,6378367416,120,18123001716,50207466848,40733217724,10669262043,877838664,53377899636,2400,4161538300,15034066404,12484610100,25701470921,23721881868]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r373,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r380,lpa0ce5ce140r265],[8,524698080,818290896,10382366808,36246003432,4161538300,4252244944,80,-4161538300,217117328,2989044071,585225776,35585266424,1600,8323073400,24592953820,26640522929]⟩]
private theorem lpa0ce5ce140k16:FQ.allOk 16 lpa0ce5ce140c16=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c17:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r381,lpa0ce5ce140r269],[132,8657518320,13501799784,228806785312,260940700548,70162041576,1320,31023399260,48809631660,212058129412,28859157891,9656225304,587156895996,26400,137330711100,93070197780,100795626391]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r270,lpa0ce5ce140r382],[2,131174520,204572724,3953646978,1063061236,20,1702617960,4067469305,3459515252,789798596,146306444,8896316606,400,1187795408,2080768350,694050644,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r383],[2,131174520,204572724,3953646978,1063061236,20,1702617960,4414494627,4153565896,789798596,146306444,8896316606,400,694050644,1187795408,2080768350,691391]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r242,lpa0ce5ce140r358],[1,65587260,102286362,1976823489,531530618,10,851308980,2553926940,1729757626,394899298,73153222,4448158303,200,593897704,1040384175,347025322,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r313,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r315],[6,393523560,613718172,1638536651,8739787209,3189183708,60,6242305050,1382782,6148238455,15323561640,12459314906,2369395788,438919332,26688949818,1200,3121153725]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r221,lpa0ce5ce140r384],[3,196761780,306859086,26225426049,42064914414,4890086292,1594591854,30,1040384175,691391,1513542365,13592251287,6229657453,1184697894,219459666,600,7444012832]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r361,lpa0ce5ce140r94],[6,393523560,613718172,17915110394,10388618902,3189183708,60,3121153725,1382782,3027084730,9269392180,12459314906,2369395788,438919332,3121152525,3027084730,10813859836]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r385,lpa0ce5ce140r4,lpa0ce5ce140r45],[6,393523560,613718172,2591548754,9269392180,3189183708,60,3121153725,1382782,3027084730,12459314906,2369395788,438919332,3121152525,12296476910,14392472908,16806178714]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r240,lpa0ce5ce140r241,lpa0ce5ce140r222],[3,306859086,3893387553,7444012832,1594591854,30,600,196761780,691391,1513542365,6148238455,6032895673,1184697894,219459666,-11248478911,1513542365,3121153725]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r373,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r386,lpa0ce5ce140r235],[8,524698080,818290896,10382366808,36246003432,4161538300,4252244944,80,4161538300,-4161538300,217117328,2989044071,585225776,4161536700,35585266424,24592953820,26640522929]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r365,lpa0ce5ce140r238],[8,524698080,818290896,11894971568,15814587912,4252244944,80,4161538300,6810471840,16269877220,13838061008,2118809809,585225776,4161536700,35585266424,4161538300,4506489449]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r197,lpa0ce5ce140r310,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r366,lpa0ce5ce140r367],[2,131174520,204572724,2595591702,9061500858,7188623030,1063061236,20,1040384575,12242197578,-7188623030,789798596,146306444,1040384175,8896316606,16395763474,12296476910]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r368,lpa0ce5ce140r247],[6,393523560,613718172,598152076,5618633484,3189183708,60,3121153725,7188623030,21565869090,20782391506,2369395788,438919332,3121152525,26688949818,6242307450,8321693818]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r369,lpa0ce5ce140r370],[2,131174520,204572724,398606064,3953646978,1063061236,20,1040384575,1702617960,4067469305,3459515252,690648504,146306444,1040384175,8896316606,396600368,643784207]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r373,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r374,lpa0ce5ce140r257],[8,524698080,818290896,10382366808,36246003432,4161538300,4252244944,80,4161538300,-4161538300,217117328,2989044071,585225776,4161536700,35585266424,24592953820,26640522929]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r375,lpa0ce5ce140r261],[132,8657518320,13501799784,228806785312,260940700548,70162041576,1320,68665381950,31023399260,48809631660,212058129412,28859157891,9656225304,68665355550,587156895996,93070197780,100795626391]⟩]
private theorem lpa0ce5ce140k17:FQ.allOk 16 lpa0ce5ce140c17=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c18:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r376,lpa0ce5ce140r377],[2,131174520,204572724,3953646978,1063061236,20,1040384575,1702617960,4067469305,3459515252,789798596,146306444,1040384175,8896316606,1187795408,694050644,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r373,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r380,lpa0ce5ce140r265],[8,524698080,818290896,10382366808,36246003432,4161538300,4252244944,80,4161538300,-4161538300,217117328,2989044071,585225776,4161536700,35585266424,24592953820,26640522929]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r381,lpa0ce5ce140r269],[132,8657518320,13501799784,228806785312,260940700548,70162041576,1320,68665381950,31023399260,48809631660,212058129412,28859157891,9656225304,68665355550,587156895996,93070197780,100795626391]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r270,lpa0ce5ce140r382],[2,131174520,204572724,3953646978,1063061236,20,1040384575,1702617960,4067469305,3459515252,789798596,146306444,1040384175,8896316606,1187795408,694050644,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r383],[2,131174520,204572724,3953646978,1063061236,20,1040384575,1702617960,4414494627,4153565896,789798596,146306444,1040384175,8896316606,694050644,1187795408,691391]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r242,lpa0ce5ce140r358],[2,131174520,204572724,3953646978,1063061236,20,1040384575,1702617960,5107853880,3459515252,789798596,146306444,1040384175,8896316606,1187795408,694050644,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r196,lpa0ce5ce140r318,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r363,lpa0ce5ce140r364],[12,787047120,1227436344,23684513763,6378367416,120,6242307450,2765564,43895886989,18538784360,43131738180,24918629812,4738791576,877838664,6242305050,12484614900,9482012647]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r216,lpa0ce5ce140r201,lpa0ce5ce140r387],[15,983808900,1534295430,10768579682,28521706077,7972959270,150,3000,12213823851,1130646258,1537753105,8698358083,24964427991,13344476109,31148287265,1097298330,5923489470]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r309,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r391],[2,204572724,1019148886,1170233132,1634454372,2972676962,882852566,20,400,693589450,470247229,1576442816,-2270032266,-2536190570,-131174520,146306444,439849095]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r304,lpa0ce5ce140r306,lpa0ce5ce140r392,lpa0ce5ce140r389,lpa0ce5ce140r317,lpa0ce5ce140r393,lpa0ce5ce140r175],[2,1019148886,1170233132,1634454372,2972676962,882852566,20,400,693589450,234970858,1576442816,-2270032266,-2536190570,-131174520,146306444,439849095,204572724]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r219,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r314,lpa0ce5ce140r4,lpa0ce5ce140r327],[6,613718172,7101250558,3189183708,60,4759690376,1294808,1232628502,-1061804870,3277073302,12065791346,-393523560,438919332,2369395788,4018383039,21929259442,4018381839]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r194,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r328,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r221,lpa0ce5ce140r395],[1,102286362,638854688,7744372946,531530618,10,4890086292,1976823489,7289801592,658941163,2553926940,-1633827671,-65587260,73153222,394899298,200,5467189343]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r396,lpa0ce5ce140r235,lpa0ce5ce140r222],[1,102286362,446486871,1976823489,531530618,10,851308980,2553926940,2704554941,-65587260,73153222,394899298,4448158303,200,1040384575,1386963632,1040384175]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r313,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r219,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r315],[6,613718172,106180487,7207431045,3189183708,60,6242305050,1294808,1551169963,3064712328,12065791346,-393523560,438919332,2369395788,26688949818,1200,4653509889]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r230,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r223,lpa0ce5ce140r94],[3,306859086,4890086292,1594591854,30,1040384175,2553926540,6621395445,1040385375,6032895673,-196761780,219459666,1184697894,8142549234,600,647404,1339461013]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r223,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r397],[12,1227436344,6378367416,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,33608588929,4161538300,15034066404,12484610100,23721881868]⟩]
private theorem lpa0ce5ce140k18:FQ.allOk 16 lpa0ce5ce140c18=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c19:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r398,lpa0ce5ce140r238],[3,306859086,10669262043,1594591854,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r242,lpa0ce5ce140r399],[2,204572724,3953646978,1063061236,20,1702617960,4067469305,3328340732,-131174520,146306444,789798596,8896316606,400,1187795408,2080768350,1387611036,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r366,lpa0ce5ce140r400],[2,204572724,3953646978,1063061236,20,1702617960,4067469305,3328340732,-131174520,146306444,789798596,8896316606,400,1187795408,2080768350,1387611036,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r227,lpa0ce5ce140r401],[12,1227436344,6378367416,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,4161538300,15034066404,12484610100,33608588929,23721881868]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r402,lpa0ce5ce140r249],[3,306859086,10669262043,1594591854,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r403,lpa0ce5ce140r253],[8,818290896,11894971568,15814587912,4252244944,80,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,35585266424,1600,8323073400,4161538300,5893786181]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r254,lpa0ce5ce140r404],[2,204572724,3953646978,1063061236,20,1702617960,4067469305,3328340732,-131174520,146306444,789798596,8896316606,400,1187795408,2080768350,1387611036,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r258,lpa0ce5ce140r405],[12,1227436344,6378367416,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,4161538300,15034066404,12484610100,33608588929,23721881868]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r406,lpa0ce5ce140r261],[3,306859086,10669262043,1594591854,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r222,lpa0ce5ce140r407,lpa0ce5ce140r263],[8,818290896,11894971568,15814587912,4252244944,80,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,35585266424,1600,8323073400,4161538300,5893786181]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r266,lpa0ce5ce140r408],[12,1227436344,6378367416,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,4161538300,15034066404,12484610100,33608588929,23721881868]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r409,lpa0ce5ce140r269],[3,306859086,10669262043,1594591854,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r410],[3,306859086,5930470467,1594591854,30,2553926940,6621396245,6032895673,-196761780,219459666,1184697894,13344474909,600,1040384575,1781693112,3121152525,647404]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r274,lpa0ce5ce140r411],[1,102286362,1976823489,531530618,10,851308980,2553926940,1664170366,-65587260,73153222,394899298,4448158303,200,593897704,1040384175,693805518,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r270,lpa0ce5ce140r412],[1,102286362,1976823489,531530618,10,851308980,2553926940,1664170366,-65587260,73153222,394899298,4448158303,200,593897704,1040384175,693805518,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r378,lpa0ce5ce140r413],[1,102286362,1976823489,531530618,10,851308980,2553926940,1664170366,-65587260,73153222,394899298,4448158303,200,593897704,1040384175,693805518,1040384575]⟩]
private theorem lpa0ce5ce140k19:FQ.allOk 16 lpa0ce5ce140c19=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c20:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r313,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r223,lpa0ce5ce140r315],[6,613718172,1638536651,8739787209,3189183708,60,6242305050,6148238455,15323561640,12065791346,-393523560,438919332,2369395788,26688949818,1200,1294808,3121153725]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r230,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r221,lpa0ce5ce140r223,lpa0ce5ce140r384],[3,306859086,8102424333,4890086292,1594591854,30,1040384175,4530750429,10575043223,6032895673,-196761780,219459666,1184697894,12304090734,600,647404,2913262403]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r96,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r328,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r414,lpa0ce5ce140r415],[50,5114318100,72049267534,638256873874,98841174450,26576530900,500,26009614375,3790441398,215166197256,220824700352,-3279363000,3657661100,41612427464,26009604375,185889616894,87469850256]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r361,lpa0ce5ce140r223,lpa0ce5ce140r94],[6,613718172,17915110394,10388618902,3189183708,60,3121153725,3027084730,9269392180,12065791346,-393523560,438919332,2369395788,3121152525,3027084730,1294808,10813859836]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r229,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r385,lpa0ce5ce140r4,lpa0ce5ce140r223,lpa0ce5ce140r45],[6,613718172,2591548754,9269392180,3189183708,60,3121153725,3027084730,12065791346,-393523560,438919332,2369395788,3121152525,12296476910,14392472908,1294808,16806178714]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r361,lpa0ce5ce140r385,lpa0ce5ce140r4,lpa0ce5ce140r416,lpa0ce5ce140r417],[66,6750899892,188816104298,35081020788,660,34332690975,47196841068,81742047816,-4328759160,4828112652,16792666680,34332677775,29172877012,55106712008,238471735990,37082747952,78779475066]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r361,lpa0ce5ce140r385,lpa0ce5ce140r4,lpa0ce5ce140r369,lpa0ce5ce140r418],[66,6750899892,188816104298,35081020788,660,34332690975,47196841068,81742047816,-4328759160,4828112652,16792666680,34332677775,29172877012,55106712008,238471735990,37082747952,78779475066]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r361,lpa0ce5ce140r385,lpa0ce5ce140r4,lpa0ce5ce140r419],[6,613718172,26154857470,3189183708,60,3121153725,9270686988,7661780820,7431095256,-393523560,438919332,2369395788,3121152525,7146958268,514822552,26174127266,13904088270]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r240,lpa0ce5ce140r241,lpa0ce5ce140r222],[3,306859086,3893387553,7444012832,1594591854,30,600,647404,1513542365,6148238455,6032895673,-196761780,219459666,1184697894,-11248478911,1513542365,3121153725]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r396,lpa0ce5ce140r235],[2,204572724,892973742,3953646978,1063061236,20,1040384575,1702617960,5107853880,5409109882,-131174520,146306444,789798596,1040384175,8896316606,2080769150,2773927264]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r398,lpa0ce5ce140r238],[6,613718172,21338524086,3189183708,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r242,lpa0ce5ce140r399],[2,204572724,3953646978,1063061236,20,1040384575,1702617960,4067469305,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r366,lpa0ce5ce140r400],[2,204572724,3953646978,1063061236,20,1040384575,1702617960,4067469305,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,1040384575]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r402,lpa0ce5ce140r249],[6,613718172,21338524086,3189183708,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r403,lpa0ce5ce140r253],[8,818290896,11894971568,15814587912,4252244944,80,4161538300,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,4161536700,35585266424,4161538300,5893786181]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r254,lpa0ce5ce140r404],[2,204572724,3953646978,1063061236,20,1040384575,1702617960,4067469305,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,1040384575]⟩]
private theorem lpa0ce5ce140k20:FQ.allOk 16 lpa0ce5ce140c20=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c21:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r406,lpa0ce5ce140r261],[6,613718172,21338524086,3189183708,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r407,lpa0ce5ce140r263],[8,818290896,11894971568,15814587912,4252244944,80,4161538300,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,4161536700,35585266424,4161538300,5893786181]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r409,lpa0ce5ce140r269],[6,613718172,21338524086,3189183708,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r410],[6,613718172,11860940934,3189183708,60,3121153725,5107853880,13242792490,12065791346,-393523560,438919332,2369395788,3121152525,26688949818,2080769150,3563386224,1294808]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r274,lpa0ce5ce140r411],[2,204572724,3953646978,1063061236,20,1040384575,1702617960,5107853880,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r270,lpa0ce5ce140r412],[2,204572724,3953646978,1063061236,20,1040384575,1702617960,5107853880,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r4,lpa0ce5ce140r45,lpa0ce5ce140r378,lpa0ce5ce140r413],[2,204572724,3953646978,1063061236,20,1040384575,1702617960,5107853880,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,2080769150]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r196,lpa0ce5ce140r318,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r363,lpa0ce5ce140r364],[12,1227436344,23684513763,6378367416,120,6242307450,2589616,43895886989,18538784360,43131738180,24131582692,-787047120,877838664,4738791576,6242305050,12484614900,9482012647]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r309,lpa0ce5ce140r310,lpa0ce5ce140r420,lpa0ce5ce140r390,lpa0ce5ce140r421],[2,204572724,1019148886,1170233132,1634454372,2972676962,882852566,20,400,693589450,131174520,236168709,1576442816,-2270032266,-2536190570,146306444,439849095]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r309,lpa0ce5ce140r310,lpa0ce5ce140r420,lpa0ce5ce140r390,lpa0ce5ce140r422,lpa0ce5ce140r175,lpa0ce5ce140r4,lpa0ce5ce140r222],[6,598152076,2565509742,9295431192,60,1200,393523560,2677014,946315580,6242307450,-3403360710,-4580361854,438919332,751757937,613718172,1719720018,6242307450]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r313,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r420,lpa0ce5ce140r390,lpa0ce5ce140r422,lpa0ce5ce140r175,lpa0ce5ce140r314,lpa0ce5ce140r315],[2,2595591702,2746675948,940864922,1396234146,2459295382,20,2080769150,131174520,892338,-2270032266,-2536190570,146306444,439849095,204572724,400,2270032266]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r239,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r420,lpa0ce5ce140r390,lpa0ce5ce140r422,lpa0ce5ce140r175,lpa0ce5ce140r240,lpa0ce5ce140r241,lpa0ce5ce140r222],[3,3893387553,7444012832,1594591854,30,600,196761780,1338507,1513542365,6148238455,6032895673,219459666,-1184697894,306859086,-11248478911,1513542365,3121153725]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r195,lpa0ce5ce140r230,lpa0ce5ce140r202,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r420,lpa0ce5ce140r390,lpa0ce5ce140r423],[15,1534295430,10768579682,28521706077,7972959270,150,3000,12213823851,1130646258,983808900,4395886575,8698358083,24964427991,13344476109,30164478365,1097298330,5923489470]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r230,lpa0ce5ce140r196,lpa0ce5ce140r359,lpa0ce5ce140r309,lpa0ce5ce140r310,lpa0ce5ce140r328,lpa0ce5ce140r424,lpa0ce5ce140r425,lpa0ce5ce140r390],[4,409145448,2394001506,5042031838,2835174757,1357091539,40,800,1387178900,235645728,995079053,1802102845,-204044586,942169194,118308420,262349040,292612888]⟩]
private theorem lpa0ce5ce140k21:FQ.allOk 16 lpa0ce5ce140c21=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c22:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r331,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r303,lpa0ce5ce140r214,lpa0ce5ce140r175,lpa0ce5ce140r426,lpa0ce5ce140r427,lpa0ce5ce140r428],[4,262349040,5191183404,5493351896,3268908744,3152885632,2792468292,4918590764,40,800,1387178900,2211951527,4810032100,3518792760,409145448,1135016133,292612888,1135016133]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r331,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r303,lpa0ce5ce140r214,lpa0ce5ce140r429,lpa0ce5ce140r430,lpa0ce5ce140r431,lpa0ce5ce140r428],[4,262349040,5191183404,5493351896,3268908744,3152885632,2792468292,4918590764,40,800,1387178900,3943516506,4810032100,3518792760,1135016133,409145448,292612888,1135016133]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r331,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r301,lpa0ce5ce140r302,lpa0ce5ce140r303,lpa0ce5ce140r214,lpa0ce5ce140r432,lpa0ce5ce140r433,lpa0ce5ce140r434,lpa0ce5ce140r428],[4,262349040,5191183404,5493351896,3268908744,3152885632,2792468292,4918590764,40,800,1387178900,4856790589,4810032100,3518792760,409145448,725870685,292612888,1135016133]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r96,lpa0ce5ce140r331,lpa0ce5ce140r19,lpa0ce5ce140r193,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r301,lpa0ce5ce140r435,lpa0ce5ce140r302,lpa0ce5ce140r214,lpa0ce5ce140r175,lpa0ce5ce140r432,lpa0ce5ce140r436,lpa0ce5ce140r437,lpa0ce5ce140r428],[4,5191183404,5493351896,3268908744,3152885632,2792468292,4918590764,40,800,1387178900,262349040,8747397107,3518792760,151967979,257177469,5072381140,292612888,1135016133]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r334,lpa0ce5ce140r335],[12,787047120,6378367416,120,18123011316,50207500648,40733246924,-10669266993,1227436344,877838664,53377899636,600,4161536300,15034073004,12484608900,600,19771000378,23721877668]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r336,lpa0ce5ce140r337],[8,524698080,10382364808,36246022632,4161536300,4252244944,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r338,lpa0ce5ce140r339],[8,524698080,14619149904,15814585112,4252244944,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r340,lpa0ce5ce140r341],[12,787047120,6378367416,120,18123011316,50207500648,40733246924,-10669266993,1227436344,877838664,53377899636,600,4161536300,15034073004,12484608900,600,19771000378,23721877668]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r342,lpa0ce5ce140r343],[8,524698080,10382364808,36246022632,4161536300,4252244944,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r344,lpa0ce5ce140r345],[8,524698080,14619149904,15814585112,4252244944,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r346,lpa0ce5ce140r347],[6,393523560,11860938834,3189183708,60,5107859380,12202427415,10378562756,-2369398788,613718172,438919332,26688949818,300,3563390224,6242304450,300,2082152644,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r303,lpa0ce5ce140r306,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r348,lpa0ce5ce140r349],[1,65587260,1297795601,4530752829,3594313765,531530618,10,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,8197888689,6148243455]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r350,lpa0ce5ce140r351],[3,196761780,299073038,2809317192,1594591854,30,3594313765,10782942045,10391201753,-1184699394,306859086,219459666,13344474909,150,3121152225,150,3121152225,4160844053]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r352,lpa0ce5ce140r353],[132,8657518320,228806617312,260940654348,70162041576,1320,31023390260,48809709660,212058477412,-28859222391,13501799784,9656225304,587156895996,6600,137330697900,6600,93070203780,77528044282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r354],[30,1967617800,59304694170,15945918540,300,25539296900,66211288462,62291116554,-11844917199,3068590860,2194596660,133444749090,1500,10398302774,17783723264,31211522250,1500,8306964]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r355,lpa0ce5ce140r356],[3,196761780,5930469417,1594591854,30,2553929690,7661789820,5189281378,-1184699394,306859086,219459666,13344474909,150,1781695112,3121152225,150,1041076322,3121152225]⟩]
private theorem lpa0ce5ce140k22:FQ.allOk 17 lpa0ce5ce140c22=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c23:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r357,lpa0ce5ce140r358],[3,196761780,5930469417,1594591854,30,2553929690,7661789820,5189281378,-1184699394,306859086,219459666,13344474909,150,1781695112,3121152225,150,1041076322,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r439,lpa0ce5ce140r440,lpa0ce5ce140r224],[1,65587260,1976823139,531530618,10,250,510785938,1559498480,-394899798,102286362,73153222,4448158303,50,1274946288,1040384075,50,517287420,1551170013]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r336,lpa0ce5ce140r337],[8,524698080,10382364808,36246022632,4161536300,4252244944,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r338,lpa0ce5ce140r339],[8,524698080,14619149904,15814585112,4252244944,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r340,lpa0ce5ce140r341],[12,787047120,6378367416,120,18123011316,50207500648,40733246924,-10669266993,1227436344,877838664,53377899636,600,4161536300,15034073004,12484608900,600,19771000378,23721877668]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r342,lpa0ce5ce140r343],[8,524698080,10382364808,36246022632,4161536300,4252244944,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r344,lpa0ce5ce140r345],[8,524698080,14619149904,15814585112,4252244944,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r346,lpa0ce5ce140r347],[6,393523560,11860938834,3189183708,60,5107859380,12202427415,10378562756,-2369398788,613718172,438919332,26688949818,300,3563390224,6242304450,300,2082152644,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r303,lpa0ce5ce140r306,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r348,lpa0ce5ce140r349],[1,65587260,1297795601,4530752829,3594313765,531530618,10,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,8197888689,6148243455]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r350,lpa0ce5ce140r351],[3,196761780,299073038,2809317192,1594591854,30,3594313765,10782942045,10391201753,-1184699394,306859086,219459666,13344474909,150,3121152225,150,3121152225,4160844053]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r352,lpa0ce5ce140r353],[132,8657518320,228806617312,260940654348,70162041576,1320,31023390260,48809709660,212058477412,-28859222391,13501799784,9656225304,587156895996,6600,137330697900,6600,93070203780,77528044282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r354],[30,1967617800,59304694170,15945918540,300,25539296900,66211288462,62291116554,-11844917199,3068590860,2194596660,133444749090,1500,10398302774,17783723264,31211522250,1500,8306964]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r441,lpa0ce5ce140r355,lpa0ce5ce140r356],[3,196761780,5930469417,1594591854,30,2553929690,7661789820,5189281378,-1184699394,306859086,219459666,13344474909,150,1781695112,3121152225,150,1041076322,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r442,lpa0ce5ce140r342,lpa0ce5ce140r343],[8,524698080,10382364808,36246022632,4161536300,4252244944,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r306,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r442,lpa0ce5ce140r344,lpa0ce5ce140r345],[8,524698080,14619149904,15814585112,4252244944,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r442,lpa0ce5ce140r346,lpa0ce5ce140r347],[6,393523560,11860938834,3189183708,60,5107859380,12202427415,10378562756,-2369398788,613718172,438919332,26688949818,300,3563390224,6242304450,300,2082152644,3121152225]⟩]
private theorem lpa0ce5ce140k23:FQ.allOk 17 lpa0ce5ce140c23=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c24:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r331,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r303,lpa0ce5ce140r306,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r442,lpa0ce5ce140r348,lpa0ce5ce140r349],[1,65587260,1297795601,4530752829,3594313765,531530618,10,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,8197888689,6148243455]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r442,lpa0ce5ce140r350,lpa0ce5ce140r351],[3,196761780,299073038,2809317192,1594591854,30,3594313765,10782942045,10391201753,-1184699394,306859086,219459666,13344474909,150,3121152225,150,3121152225,4160844053]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r222,lpa0ce5ce140r442,lpa0ce5ce140r352,lpa0ce5ce140r353],[132,8657518320,228806617312,260940654348,70162041576,1320,31023390260,48809709660,212058477412,-28859222391,13501799784,9656225304,587156895996,6600,137330697900,6600,93070203780,77528044282]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r323,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r4,lpa0ce5ce140r438,lpa0ce5ce140r333,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r442,lpa0ce5ce140r354],[30,1967617800,59304694170,15945918540,300,25539296900,66211288462,62291116554,-11844917199,3068590860,2194596660,133444749090,1500,10398302774,17783723264,31211522250,1500,8306964]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r306,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r443,lpa0ce5ce140r4,lpa0ce5ce140r444,lpa0ce5ce140r445,lpa0ce5ce140r330],[16,1049396160,37410886816,71659699204,8504489888,160,8323076600,-4161538300,8757311256,7018472717,1636581792,1170451552,8323073400,416153830,79493609448,832307660,69993599140,55549953766]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r306,lpa0ce5ce140r219,lpa0ce5ce140r324,lpa0ce5ce140r325,lpa0ce5ce140r175,lpa0ce5ce140r326,lpa0ce5ce140r225,lpa0ce5ce140r446,lpa0ce5ce140r443,lpa0ce5ce140r4,lpa0ce5ce140r444,lpa0ce5ce140r440],[26,1705268760,116226131439,13819796068,260,13524999475,-15511699630,34996799570,136719429286,-25779081378,2659445412,1901983772,13524994275,30143413311,1551169963,176818928449,3102339926,10347123894]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r216,lpa0ce5ce140r373,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r447,lpa0ce5ce140r4,lpa0ce5ce140r448,lpa0ce5ce140r386,lpa0ce5ce140r235],[16,1049396160,1636581792,37410886816,71659699204,8504489888,160,8323076600,-4161538300,8757311256,7018472717,1170451552,8323073400,416153830,79493609448,832307660,69993599140,68886814483]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r310,lpa0ce5ce140r219,lpa0ce5ce140r216,lpa0ce5ce140r212,lpa0ce5ce140r226,lpa0ce5ce140r225,lpa0ce5ce140r446,lpa0ce5ce140r447,lpa0ce5ce140r4,lpa0ce5ce140r448,lpa0ce5ce140r223],[26,1705268760,2659445412,116226131439,13819796068,260,13524999475,-15511699630,34996799570,136719429286,25779081378,1901983772,13524994275,30143413311,1551169963,176818928449,3102339926,25858824772]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r402,lpa0ce5ce140r249],[3,306859086,10669266993,1594591854,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r403,lpa0ce5ce140r253],[24,2454872688,35684874704,47443755336,12756734832,240,20431437520,48809709660,39940156784,-1574094240,1755677328,6356442927,106755799272,1200,24969217800,1200,12484608900,17681346043]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r254,lpa0ce5ce140r404],[6,613718172,11860938834,3189183708,60,5107859380,12202427415,9985039196,-393523560,438919332,2369398788,26688949818,300,3563390224,6242304450,300,4162832108,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r258,lpa0ce5ce140r405],[12,1227436344,6378367416,120,18123011316,50207500648,39946199804,-787047120,877838664,10669266993,53377899636,600,4161536300,15034073004,12484608900,600,33608584979,23721877668]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r406,lpa0ce5ce140r261],[3,306859086,10669266993,1594591854,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r407,lpa0ce5ce140r263],[24,2454872688,35684874704,47443755336,12756734832,240,20431437520,48809709660,39940156784,-1574094240,1755677328,6356442927,106755799272,1200,24969217800,1200,12484608900,17681346043]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r266,lpa0ce5ce140r408],[12,1227436344,6378367416,120,18123011316,50207500648,39946199804,-787047120,877838664,10669266993,53377899636,600,4161536300,15034073004,12484608900,600,33608584979,23721877668]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r409,lpa0ce5ce140r269],[3,306859086,10669266993,1594591854,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩]
private theorem lpa0ce5ce140k24:FQ.allOk 17 lpa0ce5ce140c24=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c25:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r410],[3,306859086,5930469417,1594591854,30,2553929690,6621405745,6032903673,-196761780,219459666,1184699394,13344474909,150,1040384075,1781695112,3121152225,150,647904]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r274,lpa0ce5ce140r411],[3,306859086,5930469417,1594591854,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r270,lpa0ce5ce140r412],[3,306859086,5930469417,1594591854,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r450,lpa0ce5ce140r378,lpa0ce5ce140r413],[3,306859086,5930469417,1594591854,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r451,lpa0ce5ce140r409,lpa0ce5ce140r269],[3,306859086,10669266993,1594591854,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r371,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r451,lpa0ce5ce140r410],[3,306859086,5930469417,1594591854,30,2553929690,6621405745,6032903673,-196761780,219459666,1184699394,13344474909,150,1040384075,1781695112,3121152225,150,647904]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r451,lpa0ce5ce140r274,lpa0ce5ce140r411],[3,306859086,5930469417,1594591854,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r4,lpa0ce5ce140r449,lpa0ce5ce140r45,lpa0ce5ce140r222,lpa0ce5ce140r451,lpa0ce5ce140r270,lpa0ce5ce140r412],[3,306859086,5930469417,1594591854,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r225,lpa0ce5ce140r447,lpa0ce5ce140r4,lpa0ce5ce140r452,lpa0ce5ce140r398,lpa0ce5ce140r238],[24,2454872688,42079384790,65378712504,12756734832,240,12484614900,14036945434,35868528852,39635763512,-1574094240,1755677328,12484610100,624230745,119240414172,1248461490,62879562408,86993431696]⟩,⟨[lpa0ce5ce140r191,lpa0ce5ce140r192,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r169,lpa0ce5ce140r359,lpa0ce5ce140r310,lpa0ce5ce140r388,lpa0ce5ce140r389,lpa0ce5ce140r390,lpa0ce5ce140r394,lpa0ce5ce140r225,lpa0ce5ce140r447,lpa0ce5ce140r4,lpa0ce5ce140r452,lpa0ce5ce140r242],[24,2454872688,21119530654,2499150096,12756734832,240,12484614900,34996799570,98748091260,81555471784,-1574094240,1755677328,15719890602,12484610100,624230745,119240414172,1248461490,2085948382]⟩]
private theorem lpa0ce5ce140k25:FQ.allOk 17 lpa0ce5ce140c25=true:=by decide +kernel
@[reducible] private noncomputable def lpa0ce5ce140c26:List FQ.C:=[⟨[lpa0ce5ce140r191,lpa0ce5ce140r165,lpa0ce5ce140r185,lpa0ce5ce140r2,lpa0ce5ce140r166,lpa0ce5ce140r174,lpa0ce5ce140r453,lpa0ce5ce140r454,lpa0ce5ce140r455,lpa0ce5ce140r456,lpa0ce5ce140r306,lpa0ce5ce140r457,lpa0ce5ce140r175,lpa0ce5ce140r458,lpa0ce5ce140r4,lpa0ce5ce140r459,lpa0ce5ce140r222,lpa0ce5ce140r460,lpa0ce5ce140r332],[1,65587260,1297795601,4530752829,531530618,10,3594313765,3594313765,8197888689,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,6148243455]⟩]
private theorem lpa0ce5ce140k26:FQ.allOk 18 lpa0ce5ce140c26=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x478gen71s0r17 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpa0ce5ce140k8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz re ut uk ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpa0ce5ce140k9 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpa0ce5ce140k9 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpa0ce5ce140k9 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpa0ce5ce140k9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uk hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv uk hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg z0x0 z0x1 d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (172) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg z0x0 z0x1 d0x0 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d2x0 d3x0
      ·rcases step53 k (122) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact False.elim (FQ.f9 lpa0ce5ce140k6 0 h.q.hv.1 h.q.ha h.b0 h.so hg z0x0 d0x0 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d3x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut av cm hg z0x0 z0x1 d0x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 5 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 cm hg z0x0 z0x1 d0x0 d3x0 d6x0 d6x1 d6x5
        ·rcases step53 k (129) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (18) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut av cm hg z0x0 z0x1 d0x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 cm hg z0x0 z0x1 d0x0 d5x0 d8x0 d8x1 d8x5
          ·rcases splitGap53 h.q.hp (by decide) (166) with d8x0|d8x0
           ·exact False.elim (FQ.f10 lpa0ce5ce140k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d7x0 d8x0)
           ·rcases splitMultiple53 h.hd (by decide) (19) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d8x0 d9x0
            ·rcases splitMultiple53 hwke (by decide) (215) with d10x0|d10x0
             ·exact False.elim (FQ.f10 lpa0ce5ce140k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d9x0 d10x0)
             ·rcases splitMultiple53 h.hd (by decide) (20) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d10x0 d11x0
              ·rcases splitGap53 h.q.hp (by decide) (184) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (21) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 12 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d12x0 d13x0
                ·rcases step53 k (158) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (22) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 14 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d14x0 d15x0
                  ·rcases step53 k (165) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (23) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut av cm hg z0x0 z0x1 d0x0 d16x0 d17x0 d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 cm hg z0x0 z0x1 d0x0 d15x0 d18x0 d18x1 d18x5
                    ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                     ·exact False.elim (FQ.f10 lpa0ce5ce140k7 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d17x0 d18x0)
                     ·rcases splitMultiple53 h.hd (by decide) (24) with d19x0|d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d18x0 d19x0
                      ·rcases splitMultiple53 hwke (by decide) (269) with d20x0|d20x0
                       ·exact False.elim (FQ.f10 lpa0ce5ce140k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d19x0 d20x0)
                       ·rcases splitMultiple53 h.hd (by decide) (25) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d20x0 d21x0
                        ·rcases splitGap53 h.q.hp (by decide) (228) with d22x0|d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d21x0 d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (26) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d22x0 d23x0
                          ·rcases step53 k (194) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d23x0 d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (27) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 7 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d24x0 d25x0
                            ·rcases step53 k (201) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d25x0 d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (28) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d26x0 d27x0
                              ·rcases splitGap53 h.q.hp (by decide) (254) with d28x0|d28x0
                               ·exact False.elim (FQ.f10 lpa0ce5ce140k7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d27x0 d28x0)
                               ·rcases splitMultiple53 h.hd (by decide) (29) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d28x0 d29x0
                                ·rcases splitMultiple53 hwke (by decide) (323) with d30x0|d30x0
                                 ·exact False.elim (FQ.f10 lpa0ce5ce140k7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d29x0 d30x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d30x0 d31x0
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d31x0 d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with d33x0|d33x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d32x0 d33x0
                                    ·rcases step53 k (230) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d33x0 d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with d35x0|d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k12 15 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d34x0 d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d35x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av cm hmin z0x0 z0x1 d0x0 d1x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f4 lpa0ce5ce140k2 0 hmin z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv cm hmin gr her z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 3 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 4 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz ut uv cm hmin gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz re ut ur ue hmin hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av cm hmin hk hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv ue cm hmin hk rv lmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact False.elim (FQ.f9 lpa0ce5ce140k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lpa0ce5ce140k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 hmin hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hmin hg high.eq wax0 wax1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hmin hg la high.eq wax0 wax1 wax3
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hgap (by decide) (38) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pole.1 uv hmin hg ie high.eq wax0 wax2 d0x0 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 la high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 hg la high.eq wax0 wax2 d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hmin hg high.eq wax0 wax2 d0x1 d0x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz av hmin lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lpa0ce5ce140k0 0 d0x0 d3x0)
       ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k13 15 ζ h.q.hc h.q.hi h.bi h.cz av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1682) with d7x0|d7x0
           ·rcases step53 w (341) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa0ce5ce140k26 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz yn ya hmin hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d8x0 d9x0
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·exact False.elim (FQ.f6 lpa0ce5ce140k3 0 high.eq g0x0 d4x0 d10x0 d11x0)
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·exact False.elim (FQ.f7 lpa0ce5ce140k4 0 high.eq g0x0 wax0 d4x0 d5x0 d12x0 d13x0)
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lpa0ce5ce140k4 1 h.q.he.2 high.eq wax0 d12x0 d13x0 d14x0)
                  ·rcases step53 k (253) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 4 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d7x0 d14x0 d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d15x0 d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (67) with d17x0|d17x0
                     ·exact False.elim (FQ.f7 lpa0ce5ce140k4 2 high.eq g0x0 wax0 d4x0 d5x0 d16x0 d17x0)
                     ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d17x0 d18x0
                      ·rcases splitMultiple53 hrp (by decide) (-57) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                        ·exact False.elim (FQ.f7 lpa0ce5ce140k4 3 high.eq g0x0 wax0 d4x0 d5x0 d19x0 d20x0)
                        ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lpa0ce5ce140k4 4 h.q.he.2 high.eq wax0 d19x0 d20x0 d21x0)
                         ·rcases step53 k (293) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 7 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d7x0 d21x0 d22x0
                          ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d22x0 d23x0
                           ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                            ·exact False.elim (FQ.f7 lpa0ce5ce140k4 5 high.eq g0x0 wax0 d4x0 d5x0 d23x0 d24x0)
                            ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d24x0 d25x0
                             ·rcases splitMultiple53 hgap (by decide) (64) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 10 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d25x0 d26x0
                              ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                               ·exact False.elim (FQ.f7 lpa0ce5ce140k4 6 high.eq g0x0 wax0 d4x0 d5x0 d26x0 d27x0)
                               ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                                ·exact False.elim (FQ.f6 lpa0ce5ce140k3 1 h.q.he.2 wax0 d26x0 d27x0 d28x0)
                                ·rcases step53 w (533) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d28x0 d29x0
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with d30x0|d30x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d29x0 d30x0
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with d31x0|d31x0
                                   ·exact False.elim (FQ.f7 lpa0ce5ce140k4 7 high.eq g0x0 wax0 d4x0 d5x0 d30x0 d31x0)
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d31x0 d32x0
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with d33x0|d33x0
                                     ·exact False.elim (FQ.f7 lpa0ce5ce140k4 8 high.eq g0x0 wax0 d4x0 d5x0 d32x0 d33x0)
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 14 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d7x0 d33x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k22 15 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d18x0 d19x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 0 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 1 ζ h.q.hc h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d9x0 d10x0
           ·rcases step53 w (341) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hmin hg high.eq wax0 wax1 wax2 d1x0 d2x0 d6x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d8x0 d9x0
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·exact False.elim (FQ.f6 lpa0ce5ce140k3 0 high.eq g0x0 d4x0 d10x0 d11x0)
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·exact False.elim (FQ.f7 lpa0ce5ce140k4 0 high.eq g0x0 wax0 d4x0 d5x0 d12x0 d13x0)
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lpa0ce5ce140k4 1 h.q.he.2 high.eq wax0 d12x0 d13x0 d14x0)
                  ·rcases step53 p (2002) with d15x0|d15x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 2 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d14x0 d16x0
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d16x0 d17x0
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 2 high.eq g0x0 wax0 d4x0 d5x0 d17x0 d18x0)
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d18x0 d19x0
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lpa0ce5ce140k4 3 high.eq g0x0 wax0 d4x0 d5x0 d20x0 d21x0)
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·exact False.elim (FQ.f7 lpa0ce5ce140k4 4 h.q.he.2 high.eq wax0 d20x0 d21x0 d22x0)
                          ·rcases step53 k (293) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 4 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d15x0 d22x0 d23x0
                           ·rcases splitMultiple53 h.hd (by decide) (22) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d23x0 d24x0
                            ·rcases splitMultiple53 hkpe (by decide) (77) with d25x0|d25x0
                             ·exact False.elim (FQ.f7 lpa0ce5ce140k4 5 high.eq g0x0 wax0 d4x0 d5x0 d24x0 d25x0)
                             ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d25x0 d26x0
                              ·rcases splitMultiple53 hgap (by decide) (64) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 7 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d15x0 d26x0 d27x0
                               ·rcases splitMultiple53 hkpe (by decide) (81) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lpa0ce5ce140k4 6 high.eq g0x0 wax0 d4x0 d5x0 d27x0 d28x0)
                                ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                                 ·exact False.elim (FQ.f6 lpa0ce5ce140k3 1 h.q.he.2 wax0 d27x0 d28x0 d29x0)
                                 ·rcases step53 w (533) with d30x0|d30x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d29x0 d30x0
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d30x0 d31x0
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with d32x0|d32x0
                                    ·exact False.elim (FQ.f7 lpa0ce5ce140k4 7 high.eq g0x0 wax0 d4x0 d5x0 d31x0 d32x0)
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with d33x0|d33x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d32x0 d33x0
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with d34x0|d34x0
                                      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 8 high.eq g0x0 wax0 d4x0 d5x0 d33x0 d34x0)
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 11 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d15x0 d34x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 12 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d15x0 d19x0 d20x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 2 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d14x0 d16x0
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d16x0 d17x0
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 2 high.eq g0x0 wax0 d4x0 d5x0 d17x0 d18x0)
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d18x0 d19x0
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lpa0ce5ce140k4 3 high.eq g0x0 wax0 d4x0 d5x0 d20x0 d21x0)
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·exact False.elim (FQ.f7 lpa0ce5ce140k4 4 h.q.he.2 high.eq wax0 d20x0 d21x0 d22x0)
                          ·rcases step53 p (2322) with d23x0|d23x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 5 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d22x0 d24x0
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d24x0 d25x0
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·exact False.elim (FQ.f7 lpa0ce5ce140k4 5 high.eq g0x0 wax0 d4x0 d5x0 d25x0 d26x0)
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d26x0 d27x0
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k23 15 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d23x0 d27x0 d28x0
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·exact False.elim (FQ.f7 lpa0ce5ce140k4 6 high.eq g0x0 wax0 d4x0 d5x0 d28x0 d29x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·exact False.elim (FQ.f6 lpa0ce5ce140k3 1 h.q.he.2 wax0 d28x0 d29x0 d30x0)
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d30x0 d31x0
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d31x0 d32x0
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·exact False.elim (FQ.f7 lpa0ce5ce140k4 7 high.eq g0x0 wax0 d4x0 d5x0 d32x0 d33x0)
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d33x0 d34x0
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·exact False.elim (FQ.f7 lpa0ce5ce140k4 8 high.eq g0x0 wax0 d4x0 d5x0 d34x0 d35x0)
                                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 3 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d23x0 d35x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 5 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d22x0 d24x0
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d24x0 d25x0
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·exact False.elim (FQ.f7 lpa0ce5ce140k4 5 high.eq g0x0 wax0 d4x0 d5x0 d25x0 d26x0)
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d26x0 d27x0
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 8 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d27x0 d28x0
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·exact False.elim (FQ.f7 lpa0ce5ce140k4 6 high.eq g0x0 wax0 d4x0 d5x0 d28x0 d29x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·exact False.elim (FQ.f6 lpa0ce5ce140k3 1 h.q.he.2 wax0 d28x0 d29x0 d30x0)
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d2x0 d6x0 d30x0 d31x0
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d31x0 d32x0
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·exact False.elim (FQ.f7 lpa0ce5ce140k4 7 high.eq g0x0 wax0 d4x0 d5x0 d32x0 d33x0)
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d33x0 d34x0
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·exact False.elim (FQ.f7 lpa0ce5ce140k4 8 high.eq g0x0 wax0 d4x0 d5x0 d34x0 d35x0)
                                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 12 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d35x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 13 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d19x0 d20x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 14 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 7 ζ h.q.hc h.q.hi h.bi h.cz high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d9x0 d10x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k14 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz um hmin lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz av hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0 d4x0
     ·exact False.elim (FQ.f1 lpa0ce5ce140k0 0 d0x0 d1x4)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz ut hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 2 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (828) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lpa0ce5ce140k6 3 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d4x0)
        ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 5 ζ h.q.hc h.q.he.2 h.bi h.cz ut high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d3x0 d5x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (FQ.f3 lpa0ce5ce140k1 0 h.q.hi d0x1 d1x0 d4x0)
        ·rcases step53 w (341) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hmin hg high.eq wax0 wax1 wax2 d0x0 d1x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d5x0 d6x0
          ·rcases splitMultiple53 hrp (by decide) (-46) with d7x0|d7x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
            ·exact False.elim (FQ.f6 lpa0ce5ce140k3 0 high.eq g0x0 d2x0 d7x0 d8x0)
            ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
              ·exact False.elim (FQ.f7 lpa0ce5ce140k4 0 high.eq g0x0 wax0 d2x0 d4x0 d9x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lpa0ce5ce140k4 1 h.q.he.2 high.eq wax0 d9x0 d10x0 d11x0)
               ·rcases step53 k (253) with d12x0|d12x0
                ·exact False.elim (FQ.f9 lpa0ce5ce140k6 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d11x0 d12x0)
                ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d12x0 d13x0
                 ·rcases splitMultiple53 hkpe (by decide) (67) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lpa0ce5ce140k4 2 high.eq g0x0 wax0 d2x0 d4x0 d13x0 d14x0)
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d14x0 d15x0
                   ·rcases splitMultiple53 hrp (by decide) (-57) with d16x0|d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (71) with d17x0|d17x0
                     ·exact False.elim (FQ.f7 lpa0ce5ce140k4 3 high.eq g0x0 wax0 d2x0 d4x0 d16x0 d17x0)
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 4 h.q.he.2 high.eq wax0 d16x0 d17x0 d18x0)
                      ·rcases step53 k (293) with d19x0|d19x0
                       ·exact False.elim (FQ.f9 lpa0ce5ce140k6 5 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d18x0 d19x0)
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d19x0 d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (77) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lpa0ce5ce140k4 5 high.eq g0x0 wax0 d2x0 d4x0 d20x0 d21x0)
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d21x0 d22x0
                          ·rcases splitMultiple53 hgap (by decide) (64) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 10 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d22x0 d23x0
                           ·rcases splitMultiple53 hkpe (by decide) (81) with d24x0|d24x0
                            ·exact False.elim (FQ.f7 lpa0ce5ce140k4 6 high.eq g0x0 wax0 d2x0 d4x0 d23x0 d24x0)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                             ·exact False.elim (FQ.f6 lpa0ce5ce140k3 1 h.q.he.2 wax0 d23x0 d24x0 d25x0)
                             ·rcases step53 w (533) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d25x0 d26x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d26x0 d27x0
                               ·rcases splitMultiple53 hkpe (by decide) (87) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lpa0ce5ce140k4 7 high.eq g0x0 wax0 d2x0 d4x0 d27x0 d28x0)
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d28x0 d29x0
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with d30x0|d30x0
                                  ·exact False.elim (FQ.f7 lpa0ce5ce140k4 8 high.eq g0x0 wax0 d2x0 d4x0 d29x0 d30x0)
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 14 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d4x0 d30x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k15 15 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d15x0 d16x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 0 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 8 ζ h.q.hc h.q.hi h.bi h.cz ut high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d6x0 d7x0
      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 9 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0)
     ·exact False.elim (FQ.f6 lpa0ce5ce140k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 1 ζ h.q.hc h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 1 ζ h.q.hc h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz av hmin lm high.eq high.w5 g0x0 wax0 y7 d0x0 d1x0 d2x0
       ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
        ·exact False.elim (FQ.f1 lpa0ce5ce140k0 0 d0x0 d3x0)
        ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz av hmin lm high.eq high.w2 g0x0 wax0 y7 d1x0 d2x0 d5x0
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 w (341) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz hmin hg high.eq wax0 y7 d1x0 d2x0 d6x0 d7x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x0 d7x0 d8x0
             ·rcases splitMultiple53 hkpe (by decide) (74) with d9x0|d9x0
              ·exact False.elim (FQ.f7 lpa0ce5ce140k4 10 high.eq g0x0 wax0 d4x0 d5x0 d8x0 d9x0)
              ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x0 d9x0 d10x0
               ·rcases splitMultiple53 hrp (by decide) (-49) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
                 ·exact False.elim (FQ.f6 lpa0ce5ce140k3 3 high.eq g0x0 d4x0 d11x0 d12x0)
                 ·rcases step53 w (405) with d13x0|d13x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 y7 d1x0 d2x0 d6x0 d12x0 d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x0 d13x0 d14x0
                   ·rcases splitMultiple53 hrp (by decide) (-54) with d15x0|d15x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                     ·exact False.elim (FQ.f6 lpa0ce5ce140k3 4 high.eq g0x0 d4x0 d15x0 d16x0)
                     ·rcases splitMultiple53 hkpe (by decide) (91) with d17x0|d17x0
                      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 11 high.eq g0x0 wax0 d4x0 d5x0 d16x0 d17x0)
                      ·rcases splitMultiple53 hgap (by decide) (56) with d18x0|d18x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x0 d17x0 d18x0
                       ·rcases splitMultiple53 h.hd (by decide) (21) with d19x0|d19x0
                        ·exact False.elim (FQ.f6 lpa0ce5ce140k3 5 high.eq g0x0 d4x0 d18x0 d19x0)
                        ·rcases step53 k (381) with d20x0|d20x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 10 ζ h.q.hc h.q.hL h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d4x0 d5x0 d6x0 d19x0 d20x0
                         ·rcases splitMultiple53 h.hd (by decide) (22) with d21x0|d21x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 eq7 y7 d1x0 d2x0 d6x0 d20x0 d21x0
                          ·rcases splitMultiple53 hkpe (by decide) (100) with d22x0|d22x0
                           ·exact False.elim (FQ.f7 lpa0ce5ce140k4 12 high.eq g0x0 wax0 d4x0 d5x0 d21x0 d22x0)
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d23x0|d23x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 y7 d1x0 d2x0 d6x0 d22x0 d23x0
                            ·rcases splitMultiple53 hgap (by decide) (64) with d24x0|d24x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d23x0 d24x0
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                              ·exact False.elim (FQ.f6 lpa0ce5ce140k3 6 high.eq g0x0 d4x0 d24x0 d25x0)
                              ·rcases step53 k (433) with d26x0|d26x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 14 ζ h.q.hc h.q.hL h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d4x0 d5x0 d6x0 d25x0 d26x0
                               ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k16 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 eq7 y7 d1x0 d2x0 d6x0 d26x0 d27x0
                                ·rcases splitMultiple53 hkpe (by decide) (113) with d28x0|d28x0
                                 ·exact False.elim (FQ.f7 lpa0ce5ce140k4 13 high.eq g0x0 wax0 d4x0 d5x0 d27x0 d28x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 y7 d1x0 d2x0 d6x0 d28x0 d29x0
                                  ·rcases splitMultiple53 hgap (by decide) (72) with d30x0|d30x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d29x0 d30x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d4x0 d5x0 d6x0 d30x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz high.w5 g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz um hmin lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz av hmin high.eq high.w2 g0x0 wax0 y7 d2x0 d4x0
      ·exact False.elim (FQ.f1 lpa0ce5ce140k0 0 d0x0 d1x4)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 e (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz ut hmin high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 7 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.bi h.cz ut hmin high.eq g0x0 wax0 y7 d0x0 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 cm hmin high.eq high.w2 g0x0 wax0 y7 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
       ·rcases step53 p (2108) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·exact False.elim (FQ.f9 lpa0ce5ce140k6 6 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d4x0)
         ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 7 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d3x0 d5x0
        ·rcases step53 e (0) with d4x0|d4x0
         ·exact False.elim (FQ.f3 lpa0ce5ce140k1 0 h.q.hi d0x1 d1x0 d4x0)
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact False.elim (FQ.f9 lpa0ce5ce140k6 6 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d5x0)
          ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d1x0 d5x0 d6x0
           ·rcases splitMultiple53 hkpe (by decide) (74) with d7x0|d7x0
            ·exact False.elim (FQ.f7 lpa0ce5ce140k4 10 high.eq g0x0 wax0 d2x0 d4x0 d6x0 d7x0)
            ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d7x0 d8x0
             ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d10x0|d10x0
               ·exact False.elim (FQ.f6 lpa0ce5ce140k3 3 high.eq g0x0 d2x0 d9x0 d10x0)
               ·rcases step53 w (405) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 y7 d0x0 d1x0 d10x0 d11x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d11x0 d12x0
                 ·rcases splitMultiple53 hrp (by decide) (-54) with d13x0|d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d14x0|d14x0
                   ·exact False.elim (FQ.f6 lpa0ce5ce140k3 4 high.eq g0x0 d2x0 d13x0 d14x0)
                   ·rcases splitMultiple53 hkpe (by decide) (91) with d15x0|d15x0
                    ·exact False.elim (FQ.f7 lpa0ce5ce140k4 11 high.eq g0x0 wax0 d2x0 d4x0 d14x0 d15x0)
                    ·rcases splitMultiple53 hgap (by decide) (56) with d16x0|d16x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d15x0 d16x0
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                      ·exact False.elim (FQ.f6 lpa0ce5ce140k3 5 high.eq g0x0 d2x0 d16x0 d17x0)
                      ·rcases step53 k (381) with d18x0|d18x0
                       ·exact False.elim (FQ.f9 lpa0ce5ce140k6 7 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d17x0 d18x0)
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d1x0 d18x0 d19x0
                        ·rcases splitMultiple53 hkpe (by decide) (100) with d20x0|d20x0
                         ·exact False.elim (FQ.f7 lpa0ce5ce140k4 12 high.eq g0x0 wax0 d2x0 d4x0 d19x0 d20x0)
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k17 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 y7 d0x0 d1x0 d20x0 d21x0
                          ·rcases splitMultiple53 hgap (by decide) (64) with d22x0|d22x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d4x0 d21x0 d22x0
                           ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                            ·exact False.elim (FQ.f6 lpa0ce5ce140k3 6 high.eq g0x0 d2x0 d22x0 d23x0)
                            ·rcases step53 k (433) with d24x0|d24x0
                             ·exact False.elim (FQ.f9 lpa0ce5ce140k6 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d23x0 d24x0)
                             ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d1x0 d24x0 d25x0
                              ·rcases splitMultiple53 hkpe (by decide) (113) with d26x0|d26x0
                               ·exact False.elim (FQ.f7 lpa0ce5ce140k4 13 high.eq g0x0 wax0 d2x0 d4x0 d25x0 d26x0)
                               ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 y7 d0x0 d1x0 d26x0 d27x0
                                ·rcases splitMultiple53 hgap (by decide) (72) with d28x0|d28x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d4x0 d27x0 d28x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d2x0 d4x0 d28x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa0ce5ce140k10 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut high.w5 g0x0 wax0 y7 d0x0 d1x0 d4x0 d12x0 d13x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d4x0 d8x0 d9x0
       ·exact False.elim (FQ.f7 lpa0ce5ce140k4 9 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0)
      ·exact False.elim (FQ.f6 lpa0ce5ce140k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hmin la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 9 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hmin la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 10 ζ h.q.hL h.q.hi h.bi h.cz av hmin lm high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d2x0 d3x0
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exact False.elim (FQ.f1 lpa0ce5ce140k0 0 d1x0 d4x0)
       ·rcases step53 r (341) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 11 ζ h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz un av hmin lm high.w2 g0x0 g0x1 y d0x0 d3x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz um hmin lm high.w5 g0x0 g0x1 y d0x0 d2x0 d3x0 d7x2
         ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 14 ζ h.q.hL h.q.hi h.bi h.cz av lm high.eq high.w2 g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d8x0
           ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
            ·rcases step53 k (385) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k18 15 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 0 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d10x0 d11x0
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 1 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
                ·exact False.elim (FQ.f6 lpa0ce5ce140k3 7 high.eq g0x0 d7x0 d12x0 d13x0)
                ·rcases splitMultiple53 hgap (by decide) (101) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 2 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                  ·exact False.elim (FQ.f6 lpa0ce5ce140k3 8 high.eq g0x0 d7x0 d14x0 d15x0)
                  ·rcases step53 p (1042) with d16x0|d16x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 3 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d15x0 d17x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 8 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d17x0 d18x0
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 14 high.eq g0x0 d0x0 d7x0 d8x0 d18x0 d19x0)
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d9x0 d16x0 d19x0 d20x0
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 10 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d20x0 d21x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·exact False.elim (FQ.f6 lpa0ce5ce140k3 9 high.eq g0x0 d7x0 d21x0 d22x0)
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 11 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d22x0 d23x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 12 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d23x0 d24x0
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·exact False.elim (FQ.f7 lpa0ce5ce140k4 15 high.eq g0x0 d0x0 d7x0 d8x0 d24x0 d25x0)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d9x0 d16x0 d25x0 d26x0
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·exact False.elim (FQ.f6 lpa0ce5ce140k3 10 high.eq g0x0 d7x0 d27x0 d28x0)
                               ·rcases step53 k (589) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 14 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d28x0 d29x0
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k24 15 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d29x0 d30x0
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with d32x0|d32x0
                                   ·exact False.elim (FQ.f6 lpa0ce5ce140k3 11 high.eq g0x0 d7x0 d31x0 d32x0)
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with d33x0|d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with d34x0|d34x0
                                     ·exact False.elim (FQ.f6 lpa0ce5ce140k3 12 high.eq g0x0 d7x0 d33x0 d34x0)
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 0 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d34x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 1 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d32x0 d33x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 2 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d30x0 d31x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 3 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d26x0 d27x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 3 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d15x0 d17x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 4 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d17x0 d18x0
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·exact False.elim (FQ.f7 lpa0ce5ce140k4 14 high.eq g0x0 d0x0 d7x0 d8x0 d18x0 d19x0)
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 5 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d9x0 d19x0 d20x0
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 6 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d20x0 d21x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·exact False.elim (FQ.f6 lpa0ce5ce140k3 9 high.eq g0x0 d7x0 d21x0 d22x0)
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 7 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d22x0 d23x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 8 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d23x0 d24x0
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·exact False.elim (FQ.f7 lpa0ce5ce140k4 15 high.eq g0x0 d0x0 d7x0 d8x0 d24x0 d25x0)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d9x0 d25x0 d26x0
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·exact False.elim (FQ.f6 lpa0ce5ce140k3 10 high.eq g0x0 d7x0 d27x0 d28x0)
                               ·rcases step53 p (1362) with d29x0|d29x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 10 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d28x0 d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 4 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d29x0 d30x0 d31x0
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·exact False.elim (FQ.f6 lpa0ce5ce140k3 11 high.eq g0x0 d7x0 d32x0 d33x0)
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·exact False.elim (FQ.f6 lpa0ce5ce140k3 12 high.eq g0x0 d7x0 d34x0 d35x0)
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 5 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d29x0 d35x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 6 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d29x0 d33x0 d34x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 7 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d29x0 d31x0 d32x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 10 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d28x0 d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 11 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d30x0 d31x0
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·exact False.elim (FQ.f6 lpa0ce5ce140k3 11 high.eq g0x0 d7x0 d32x0 d33x0)
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·exact False.elim (FQ.f6 lpa0ce5ce140k3 12 high.eq g0x0 d7x0 d34x0 d35x0)
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 12 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d35x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 13 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d33x0 d34x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 14 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d31x0 d32x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k19 15 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d26x0 d27x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 0 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz um lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d9x2
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 1 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz av lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d7x0
     ·exact False.elim (FQ.f1 lpa0ce5ce140k0 0 d1x0 d2x4)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with d3x0|d3x0
      ·rcases splitMultiple53 hkpe (by decide) (91) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 2 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut lm high.w2 g0x0 g0x1 y d0x0 d1x0 d3x0 d4x0
       ·rcases splitMultiple53 hrp (by decide) (-87) with d5x0|d5x0
        ·rcases splitMultiple53 hkpe (by decide) (92) with d6x0|d6x0
         ·exact False.elim (FQ.f9 lpa0ce5ce140k6 9 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d0x0 d1x1 d5x0 d6x0)
         ·rcases splitMultiple53 hrp (by decide) (-88) with d7x0|d7x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
           ·exact False.elim (FQ.f7 lpa0ce5ce140k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d7x0 d8x0)
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 3 ζ h.q.hL h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 4 ζ h.q.hL h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d2x0 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 5 ζ h.q.hL h.q.hi h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 6 ζ h.q.hL h.q.hi h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 7 ζ h.q.hL h.q.hi h.bi h.cz ut hmin high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 g0x1 y d0x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (341) with d3x0|d3x0
      ·exact False.elim (FQ.f7 lpa0ce5ce140k5 1 h.q.he.2 h.q.ha hmin lm g0x0 d1x1 d2x0 d3x0)
      ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitMultiple53 hgre (by decide) (1) with d5x0|d5x0
        ·rcases step53 p (428) with d6x0|d6x0
         ·rcases step53 k (385) with d7x0|d7x0
          ·exact False.elim (FQ.f9 lpa0ce5ce140k6 10 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d4x0 d7x0)
          ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d1x3 d2x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa0ce5ce140k25 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d6x0 d8x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact False.elim (FQ.f3 lpa0ce5ce140k1 0 h.q.hi d1x1 d2x0 d7x0)
          ·rcases step53 k (385) with d8x0|d8x0
           ·exact False.elim (FQ.f9 lpa0ce5ce140k6 10 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d4x0 d8x0)
           ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 10 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 11 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
              ·exact False.elim (FQ.f6 lpa0ce5ce140k3 7 high.eq g0x0 d5x0 d10x0 d11x0)
              ·rcases splitMultiple53 hgap (by decide) (101) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 12 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                ·exact False.elim (FQ.f6 lpa0ce5ce140k3 8 high.eq g0x0 d5x0 d12x0 d13x0)
                ·rcases step53 k (453) with d14x0|d14x0
                 ·exact False.elim (FQ.f9 lpa0ce5ce140k6 11 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d13x0 d14x0)
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 13 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d14x0 d15x0
                  ·rcases splitMultiple53 hkpe (by decide) (119) with d16x0|d16x0
                   ·exact False.elim (FQ.f7 lpa0ce5ce140k4 14 high.eq g0x0 d0x0 d5x0 d7x0 d15x0 d16x0)
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 14 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d16x0 d17x0
                    ·rcases splitMultiple53 hgap (by decide) (117) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k20 15 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                      ·exact False.elim (FQ.f6 lpa0ce5ce140k3 9 high.eq g0x0 d5x0 d18x0 d19x0)
                      ·rcases step53 k (521) with d20x0|d20x0
                       ·exact False.elim (FQ.f9 lpa0ce5ce140k6 12 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d19x0 d20x0)
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 0 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d20x0 d21x0
                        ·rcases splitMultiple53 hkpe (by decide) (136) with d22x0|d22x0
                         ·exact False.elim (FQ.f7 lpa0ce5ce140k4 15 high.eq g0x0 d0x0 d5x0 d7x0 d21x0 d22x0)
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 1 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d22x0 d23x0
                          ·rcases splitMultiple53 hrp (by decide) (-134) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                            ·exact False.elim (FQ.f6 lpa0ce5ce140k3 10 high.eq g0x0 d5x0 d24x0 d25x0)
                            ·rcases step53 k (589) with d26x0|d26x0
                             ·exact False.elim (FQ.f9 lpa0ce5ce140k6 13 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d25x0 d26x0)
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 2 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d26x0 d27x0
                              ·rcases splitMultiple53 hrp (by decide) (-145) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                                ·exact False.elim (FQ.f6 lpa0ce5ce140k3 11 high.eq g0x0 d5x0 d28x0 d29x0)
                                ·rcases splitMultiple53 hrp (by decide) (-150) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with d31x0|d31x0
                                  ·exact False.elim (FQ.f6 lpa0ce5ce140k3 12 high.eq g0x0 d5x0 d30x0 d31x0)
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 3 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d5x0 d7x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 4 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d29x0 d30x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 5 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d27x0 d28x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 6 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d23x0 d24x0
        ·exact False.elim (FQ.f7 lpa0ce5ce140k4 9 h.q.he.2 h.q.ha lm high.eq high.w2 d1x1 d5x0)
     ·exact False.elim (FQ.f6 lpa0ce5ce140k3 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 7 ζ h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 7 ζ h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av cm hmin la high.eq g0x0 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 9 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 cm hmin lm la high.eq g0x0 y d0x0 d0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um cm hmin high.eq g0x0 y d0x0 d0x1 d2x1 d2x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 11 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 cm hmin high.eq high.w2 g0x0 y d0x0 d0x1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av cm hmin lm high.eq high.w2 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpa0ce5ce140k21 13 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
