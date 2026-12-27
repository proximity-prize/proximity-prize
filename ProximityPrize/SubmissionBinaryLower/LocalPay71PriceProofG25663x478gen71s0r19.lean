import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofG25663x478gen71s0r19
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp6fbaac1672r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp6fbaac1672r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp6fbaac1672r2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp6fbaac1672r3:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp6fbaac1672r4:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp6fbaac1672r5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp6fbaac1672r6:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lp6fbaac1672r7:FQ.R:=.le (.mul (2) (.v 0)) (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3)))
private noncomputable def lp6fbaac1672r8:FQ.R:=.le (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.v 0)
private noncomputable def lp6fbaac1672r9:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp6fbaac1672r10:FQ.R:=.eq (.v 1) (.v 4)
private noncomputable def lp6fbaac1672r11:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 5))) (.mul (2) (.k 1))
private noncomputable def lp6fbaac1672r12:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 46)))
private noncomputable def lp6fbaac1672r13:FQ.R:=.le (.v 4) (.mul (16) (.k 17))
private noncomputable def lp6fbaac1672r14:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp6fbaac1672r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (6) (.v 4))
private noncomputable def lp6fbaac1672r16:FQ.R:=.le (.mul (4) (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp6fbaac1672r17:FQ.R:=.le (.mul (4) (.add (.k 81) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp6fbaac1672r18:FQ.R:=.le (.v 4) (.mul (16) (.k 24))
private noncomputable def lp6fbaac1672r19:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp6fbaac1672r20:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp6fbaac1672r21:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp6fbaac1672r22:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp6fbaac1672r23:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp6fbaac1672r24:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 49)))
private noncomputable def lp6fbaac1672r25:FQ.R:=.le (.v 4) (.mul (16) (.k 18))
private noncomputable def lp6fbaac1672r26:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 54)))
private noncomputable def lp6fbaac1672r27:FQ.R:=.le (.v 4) (.mul (16) (.k 20))
private noncomputable def lp6fbaac1672r28:FQ.R:=.le (.mul (4) (.add (.k 56) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r29:FQ.R:=.le (.v 4) (.mul (16) (.k 21))
private noncomputable def lp6fbaac1672r30:FQ.R:=.le (.mul (4) (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r31:FQ.R:=.eq (.v 1) (.mul (2) (.v 4))
private noncomputable def lp6fbaac1672r32:FQ.R:=.le (.mul (4) (.add (.k 96) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r33:FQ.R:=.le (.mul (4) (.add (.k 101) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r34:FQ.R:=.le (.v 4) (.mul (16) (.k 19))
private noncomputable def lp6fbaac1672r35:FQ.R:=.le (.mul (4) (.add (.k 117) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r36:FQ.R:=.le (.v 4) (.mul (16) (.k 22))
private noncomputable def lp6fbaac1672r37:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 134)))
private noncomputable def lp6fbaac1672r38:FQ.R:=.le (.v 4) (.mul (16) (.k 25))
private noncomputable def lp6fbaac1672r39:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 145)))
private noncomputable def lp6fbaac1672r40:FQ.R:=.le (.v 4) (.mul (16) (.k 27))
private noncomputable def lp6fbaac1672r41:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 150)))
private noncomputable def lp6fbaac1672r42:FQ.R:=.le (.v 4) (.mul (16) (.k 28))
private noncomputable def lp6fbaac1672r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (6) (.v 4))
private noncomputable def lp6fbaac1672r44:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lp6fbaac1672r45:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp6fbaac1672r46:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul (2) (.neg (.k 49)))
private noncomputable def lp6fbaac1672r47:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 61))
private noncomputable def lp6fbaac1672r48:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp6fbaac1672r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (6) (.v 6))
private noncomputable def lp6fbaac1672r50:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 49)))
private noncomputable def lp6fbaac1672r51:FQ.R:=.le (.mul (4) (.add (.k 61) (.k 1))) (.add (.add (.v 5) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp6fbaac1672r52:FQ.R:=.le (.v 6) (.mul (16) (.k 18))
private noncomputable def lp6fbaac1672r53:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 4)
private noncomputable def lp6fbaac1672r54:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 67))
private noncomputable def lp6fbaac1672r55:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul (2) (.neg (.k 57)))
private noncomputable def lp6fbaac1672r56:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 71))
private noncomputable def lp6fbaac1672r57:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 57)))
private noncomputable def lp6fbaac1672r58:FQ.R:=.le (.mul (4) (.add (.k 71) (.k 1))) (.add (.add (.v 5) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp6fbaac1672r59:FQ.R:=.le (.v 6) (.mul (16) (.k 21))
private noncomputable def lp6fbaac1672r60:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 4)
private noncomputable def lp6fbaac1672r61:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 77))
private noncomputable def lp6fbaac1672r62:FQ.R:=.le (.mul (4) (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r63:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 81))
private noncomputable def lp6fbaac1672r64:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 4)
private noncomputable def lp6fbaac1672r65:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 87))
private noncomputable def lp6fbaac1672r66:FQ.R:=.le (.mul (16) (.add (.k 26) (.k 1))) (.v 4)
private noncomputable def lp6fbaac1672r67:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 90))
private noncomputable def lp6fbaac1672r68:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp6fbaac1672r69:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 2))
private noncomputable def lp6fbaac1672r70:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lp6fbaac1672r71:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp6fbaac1672r72:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 5) (.mul (2) (.v 2))) (.v 1)) (.mul (3) (.v 0)))
private noncomputable def lp6fbaac1672r73:FQ.R:=.le (.mul (7) (.v 4)) (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0)))
private noncomputable def lp6fbaac1672r74:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 4)
private noncomputable def lp6fbaac1672r75:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 74))
private noncomputable def lp6fbaac1672r76:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 4)
private noncomputable def lp6fbaac1672r77:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 91))
private noncomputable def lp6fbaac1672r78:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 100))
private noncomputable def lp6fbaac1672r79:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 113))
private noncomputable def lp6fbaac1672r80:FQ.R:=.le (.mul (11) (.v 4)) (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0)))
private noncomputable def lp6fbaac1672r81:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 119))
private noncomputable def lp6fbaac1672r82:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 4)
private noncomputable def lp6fbaac1672r83:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 136))
private noncomputable def lp6fbaac1672r84:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp6fbaac1672r85:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp6fbaac1672r86:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp6fbaac1672r87:FQ.R:=.eq (.v 5) (.mul (2) (.v 6))
private noncomputable def lp6fbaac1672r88:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 88)))
private noncomputable def lp6fbaac1672r89:FQ.R:=.le (.v 6) (.mul (16) (.k 16))
private noncomputable def lp6fbaac1672r90:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def lp6fbaac1672r91:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 0))
private noncomputable def lp6fbaac1672r92:FQ.R:=.eq (.v 4) (.mul (2) (.v 2))
private noncomputable def lp6fbaac1672r93:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r94:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp6fbaac1672r95:FQ.R:=.le (.v 3) (.k 341)
private noncomputable def lp6fbaac1672r96:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp6fbaac1672r97:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp6fbaac1672r98:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lp6fbaac1672r99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.v 6)
private noncomputable def lp6fbaac1672r100:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 1)) (.add (.v 5) (.v 8))
private noncomputable def lp6fbaac1672r101:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r102:FQ.R:=.le (.v 4) (.k 122)
private noncomputable def lp6fbaac1672r103:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp6fbaac1672r104:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r105:FQ.R:=.le (.v 4) (.k 129)
private noncomputable def lp6fbaac1672r106:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r107:FQ.R:=.le (.v 4) (.k 158)
private noncomputable def lp6fbaac1672r108:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp6fbaac1672r109:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp6fbaac1672r110:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp6fbaac1672r111:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lp6fbaac1672r112:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lp6fbaac1672r113:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lp6fbaac1672r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lp6fbaac1672r115:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp6fbaac1672r116:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 5))) (.v 0))
private noncomputable def lp6fbaac1672r117:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 2))
private noncomputable def lp6fbaac1672r118:FQ.R:=.eq (.v 3) (.v 1)
private noncomputable def lp6fbaac1672r119:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 2)) (.v 6))) (.mul (6) (.v 1))
private noncomputable def lp6fbaac1672r120:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r121:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp6fbaac1672r122:FQ.R:=.le (.v 7) (.k 213)
private noncomputable def lp6fbaac1672r123:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp6fbaac1672r124:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp6fbaac1672r125:FQ.R:=.eq (.v 2) (.v 6)
private noncomputable def lp6fbaac1672r126:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 5))) (.mul (6) (.v 6))
private noncomputable def lp6fbaac1672r127:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 4)))
private noncomputable def lp6fbaac1672r128:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r129:FQ.R:=.le (.v 7) (.k 253)
private noncomputable def lp6fbaac1672r130:FQ.R:=.le (.v 7) (.k 293)
private noncomputable def lp6fbaac1672r131:FQ.R:=.le (.mul (7) (.v 1)) (.mul (4) (.add (.sub (.v 7) (.v 2)) (.v 6)))
private noncomputable def lp6fbaac1672r132:FQ.R:=.le (.v 7) (.k 277)
private noncomputable def lp6fbaac1672r133:FQ.R:=.le (.mul (7) (.v 6)) (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 5)))
private noncomputable def lp6fbaac1672r134:FQ.R:=.le (.v 7) (.k 381)
private noncomputable def lp6fbaac1672r135:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r136:FQ.R:=.le (.v 7) (.k 433)
private noncomputable def lp6fbaac1672r137:FQ.R:=.le (.mul (11) (.v 6)) (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8)))
private noncomputable def lp6fbaac1672r138:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 8)) (.v 0)) (.v 3))
private noncomputable def lp6fbaac1672r139:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 87)))
private noncomputable def lp6fbaac1672r140:FQ.R:=.le (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 0))) (.mul (4) (.k 92))
private noncomputable def lp6fbaac1672r141:FQ.R:=.eq (.v 2) (.mul (2) (.v 6))
private noncomputable def lp6fbaac1672r142:FQ.R:=.le (.mul (11) (.v 6)) (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 5)))
private noncomputable def lp6fbaac1672r143:FQ.R:=.le (.v 7) (.k 385)
private noncomputable def lp6fbaac1672r144:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r145:FQ.R:=.le (.v 7) (.k 453)
private noncomputable def lp6fbaac1672r146:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r147:FQ.R:=.le (.v 7) (.k 521)
private noncomputable def lp6fbaac1672r148:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 6)
private noncomputable def lp6fbaac1672r149:FQ.R:=.le (.v 7) (.k 589)
private noncomputable def lp6fbaac1672r150:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp6fbaac1672r151:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp6fbaac1672r152:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def lp6fbaac1672r153:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 9)) (.v 6))) (.v 7)
private noncomputable def lp6fbaac1672r154:FQ.R:=.le (.add (.mul (2) (.v 8)) (.v 3)) (.add (.v 6) (.v 9))
private noncomputable def lp6fbaac1672r155:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 7)
private noncomputable def lp6fbaac1672r156:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 166))
private noncomputable def lp6fbaac1672r157:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 7)
private noncomputable def lp6fbaac1672r158:FQ.R:=.le (.sub (.add (.v 5) (.v 6)) (.v 0)) (.mul (2) (.k 215))
private noncomputable def lp6fbaac1672r159:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 7)
private noncomputable def lp6fbaac1672r160:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 210))
private noncomputable def lp6fbaac1672r161:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 7)
private noncomputable def lp6fbaac1672r162:FQ.R:=.le (.sub (.add (.v 5) (.v 6)) (.v 0)) (.mul (2) (.k 269))
private noncomputable def lp6fbaac1672r163:FQ.R:=.le (.mul (16) (.add (.k 28) (.k 1))) (.v 7)
private noncomputable def lp6fbaac1672r164:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 254))
private noncomputable def lp6fbaac1672r165:FQ.R:=.le (.mul (16) (.add (.k 29) (.k 1))) (.v 7)
private noncomputable def lp6fbaac1672r166:FQ.R:=.le (.sub (.add (.v 5) (.v 6)) (.v 0)) (.mul (2) (.k 323))
private noncomputable def lp6fbaac1672r167:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lp6fbaac1672r168:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 8)) (.v 3)) (.v 9))
private noncomputable def lp6fbaac1672r169:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 9)) (.v 6))) (.mul (5) (.v 7))
private noncomputable def lp6fbaac1672r170:FQ.R:=.le (.sub (.sub (.mul (3) (.v 9)) (.mul (2) (.v 8))) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lp6fbaac1672r171:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def lp6fbaac1672r172:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 6)) (.v 7)) (.mul (3) (.v 8))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 8))
private noncomputable def lp6fbaac1672r173:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 2)) (.v 9))
private noncomputable def lp6fbaac1672r174:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 9)) (.v 7))) (.mul (5) (.v 4))
private noncomputable def lp6fbaac1672r175:FQ.R:=.le (.mul (4) (.add (.k 38) (.k 1))) (.add (.sub (.sub (.v 7) (.v 9)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp6fbaac1672r176:FQ.R:=.le (.v 4) (.mul (16) (.k 16))
private noncomputable def lp6fbaac1672r177:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 8)
private noncomputable def lp6fbaac1672r178:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 9))
private noncomputable def lp6fbaac1672r179:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 9)) (.v 5))) (.mul (5) (.v 6))
private noncomputable def lp6fbaac1672r180:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r181:FQ.R:=.le (.add (.add (.v 4) (.v 1)) (.mul (2) (.v 8))) (.mul (4) (.k 44))
private noncomputable def lp6fbaac1672r182:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (4814386393) (.sub (.v 0) (.v 1))) (.mul (4530750429) (.v 1))) (.mul (-4448158303) (.v 2))) (.mul (1579597192) (.v 3))) (.mul (2014714323) (.sub (.v 4) (.v 5)))) (.mul (-3594311115) (.v 6))) (.mul (-974329748) (.sub (.v 7) (.v 5)))) (.mul (65587260) (.v 8))) (.mul (200) (.v 9))) (.mul (10) (.v 10))) (.mul (102286362) (.v 11))) (.mul (73153222) (.v 12))) (.k 0)
private noncomputable def lp6fbaac1672r183:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp6fbaac1672r184:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp6fbaac1672r185:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp6fbaac1672r186:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp6fbaac1672r187:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp6fbaac1672r188:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lp6fbaac1672r189:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp6fbaac1672r190:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp6fbaac1672r191:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp6fbaac1672r192:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp6fbaac1672r193:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp6fbaac1672r194:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def lp6fbaac1672r195:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp6fbaac1672r196:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def lp6fbaac1672r197:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp6fbaac1672r198:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def lp6fbaac1672r199:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def lp6fbaac1672r200:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 13))
private noncomputable def lp6fbaac1672r201:FQ.R:=.le (.mul (-8) (.v 13)) (.v 12)
private noncomputable def lp6fbaac1672r202:FQ.R:=.le (.mul (3) (.v 13)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r203:FQ.R:=.le (.mul (-12) (.v 13)) (.v 12)
private noncomputable def lp6fbaac1672r204:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp6fbaac1672r205:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp6fbaac1672r206:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp6fbaac1672r207:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp6fbaac1672r208:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp6fbaac1672r209:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def lp6fbaac1672r210:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def lp6fbaac1672r211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (4814386393) (.sub (.v 0) (.v 1))) (.mul (4530750429) (.v 1))) (.mul (-4448158303) (.v 2))) (.mul (1579597192) (.v 3))) (.mul (2014714323) (.sub (.v 4) (.v 5)))) (.mul (-3594311115) (.v 6))) (.mul (-974329748) (.sub (.v 7) (.v 5)))) (.mul (65587260) (.v 8))) (.mul (2296515264) (.v 6))) (.mul (200) (.v 9))) (.mul (-1067524241) (.v 10))) (.mul (10) (.v 11))) (.mul (102286362) (.v 12))) (.mul (73153222) (.v 13))) (.k 0)
private noncomputable def lp6fbaac1672r212:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lp6fbaac1672r213:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp6fbaac1672r214:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp6fbaac1672r215:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp6fbaac1672r216:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lp6fbaac1672r217:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def lp6fbaac1672r218:FQ.R:=.le (.add (.mul (-12) (.v 14)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp6fbaac1672r219:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lp6fbaac1672r220:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def lp6fbaac1672r221:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r222:FQ.R:=.le (.sub (.v 10) (.v 14)) (.v 8)
private noncomputable def lp6fbaac1672r223:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lp6fbaac1672r224:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def lp6fbaac1672r225:FQ.R:=.le (.mul (2) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r226:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.v 14))) (.v 13)
private noncomputable def lp6fbaac1672r227:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp6fbaac1672r228:FQ.R:=.le (.mul (3) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r229:FQ.R:=.le (.mul (5) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r230:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r231:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp6fbaac1672r232:FQ.R:=.le (.mul (7) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r233:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp6fbaac1672r234:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp6fbaac1672r235:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp6fbaac1672r236:FQ.R:=.eq (.v 10) (.v 14)
private noncomputable def lp6fbaac1672r237:FQ.R:=.le (.mul (4) (.v 14)) (.v 12)
private noncomputable def lp6fbaac1672r238:FQ.R:=.le (.mul (9) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r239:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp6fbaac1672r240:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 14))
private noncomputable def lp6fbaac1672r241:FQ.R:=.le (.mul (0) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r242:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp6fbaac1672r243:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10))) (.v 6))
private noncomputable def lp6fbaac1672r244:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp6fbaac1672r245:FQ.R:=.le (.v 14) (.mul (16) (.k 16))
private noncomputable def lp6fbaac1672r246:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp6fbaac1672r247:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 14))
private noncomputable def lp6fbaac1672r248:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lp6fbaac1672r249:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r250:FQ.R:=.le (.mul (2) (.add (.neg (.k 46)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r251:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lp6fbaac1672r252:FQ.R:=.le (.mul (-8) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r253:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r254:FQ.R:=.le (.mul (2) (.add (.neg (.k 54)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r255:FQ.R:=.eq (.v 10) (.mul (2) (.v 14))
private noncomputable def lp6fbaac1672r256:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lp6fbaac1672r257:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r258:FQ.R:=.le (.mul (11) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r259:FQ.R:=.le (.mul (16) (.add (.k 27) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r260:FQ.R:=.le (.mul (2) (.add (.neg (.k 150)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r261:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r262:FQ.R:=.le (.mul (2) (.add (.neg (.k 134)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r263:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp6fbaac1672r264:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp6fbaac1672r265:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp6fbaac1672r266:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lp6fbaac1672r267:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 172))
private noncomputable def lp6fbaac1672r268:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp6fbaac1672r269:FQ.R:=.le (.add (.k 122) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r270:FQ.R:=.le (.v 14) (.mul (16) (.k 17))
private noncomputable def lp6fbaac1672r271:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp6fbaac1672r272:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp6fbaac1672r273:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r274:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r275:FQ.R:=.le (.v 14) (.mul (16) (.k 18))
private noncomputable def lp6fbaac1672r276:FQ.R:=.le (.mul (2) (.add (.k 166) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp6fbaac1672r277:FQ.R:=.le (.v 14) (.mul (16) (.k 19))
private noncomputable def lp6fbaac1672r278:FQ.R:=.le (.mul (2) (.add (.k 215) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp6fbaac1672r279:FQ.R:=.le (.v 14) (.mul (16) (.k 20))
private noncomputable def lp6fbaac1672r280:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r281:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 184))
private noncomputable def lp6fbaac1672r282:FQ.R:=.le (.mul (2) (.add (.k 184) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp6fbaac1672r283:FQ.R:=.le (.v 14) (.mul (16) (.k 21))
private noncomputable def lp6fbaac1672r284:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r285:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r286:FQ.R:=.le (.v 14) (.mul (16) (.k 22))
private noncomputable def lp6fbaac1672r287:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r288:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def lp6fbaac1672r289:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r290:FQ.R:=.le (.v 14) (.mul (16) (.k 23))
private noncomputable def lp6fbaac1672r291:FQ.R:=.le (.mul (2) (.add (.k 210) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp6fbaac1672r292:FQ.R:=.le (.v 14) (.mul (16) (.k 24))
private noncomputable def lp6fbaac1672r293:FQ.R:=.le (.mul (2) (.add (.k 269) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp6fbaac1672r294:FQ.R:=.le (.v 14) (.mul (16) (.k 25))
private noncomputable def lp6fbaac1672r295:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r296:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 228))
private noncomputable def lp6fbaac1672r297:FQ.R:=.le (.mul (2) (.add (.k 228) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp6fbaac1672r298:FQ.R:=.le (.v 14) (.mul (16) (.k 26))
private noncomputable def lp6fbaac1672r299:FQ.R:=.le (.mul (16) (.add (.k 26) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r300:FQ.R:=.le (.v 3) (.k 194)
private noncomputable def lp6fbaac1672r301:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r302:FQ.R:=.le (.v 14) (.mul (16) (.k 27))
private noncomputable def lp6fbaac1672r303:FQ.R:=.le (.v 3) (.k 201)
private noncomputable def lp6fbaac1672r304:FQ.R:=.le (.add (.k 201) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r305:FQ.R:=.le (.v 14) (.mul (16) (.k 28))
private noncomputable def lp6fbaac1672r306:FQ.R:=.le (.mul (2) (.add (.k 254) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp6fbaac1672r307:FQ.R:=.le (.v 14) (.mul (16) (.k 29))
private noncomputable def lp6fbaac1672r308:FQ.R:=.le (.mul (2) (.add (.k 323) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp6fbaac1672r309:FQ.R:=.le (.v 14) (.mul (16) (.k 30))
private noncomputable def lp6fbaac1672r310:FQ.R:=.le (.mul (16) (.add (.k 30) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r311:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 272))
private noncomputable def lp6fbaac1672r312:FQ.R:=.le (.mul (2) (.add (.k 272) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp6fbaac1672r313:FQ.R:=.le (.v 14) (.mul (16) (.k 31))
private noncomputable def lp6fbaac1672r314:FQ.R:=.le (.mul (16) (.add (.k 31) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r315:FQ.R:=.le (.v 3) (.k 230)
private noncomputable def lp6fbaac1672r316:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r317:FQ.R:=.le (.v 14) (.mul (16) (.k 32))
private noncomputable def lp6fbaac1672r318:FQ.R:=.le (.mul (16) (.add (.k 32) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r319:FQ.R:=.le (.mul (2) (.v 14)) (.v 10)
private noncomputable def lp6fbaac1672r320:FQ.R:=.le (.v 15) (.v 14)
private noncomputable def lp6fbaac1672r321:FQ.R:=.le (.mul (-5) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r322:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp6fbaac1672r323:FQ.R:=.le (.v 15) (.mul (2) (.v 14))
private noncomputable def lp6fbaac1672r324:FQ.R:=.le (.mul (2) (.v 14)) (.v 12)
private noncomputable def lp6fbaac1672r325:FQ.R:=.le (.mul (2) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r326:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 12)
private noncomputable def lp6fbaac1672r327:FQ.R:=.le (.v 15) (.mul (3) (.v 14))
private noncomputable def lp6fbaac1672r328:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul (3) (.v 15))) (.v 13)
private noncomputable def lp6fbaac1672r329:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lp6fbaac1672r330:FQ.R:=.le (.k 256) (.v 15)
private noncomputable def lp6fbaac1672r331:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def lp6fbaac1672r332:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def lp6fbaac1672r333:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp6fbaac1672r334:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def lp6fbaac1672r335:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp6fbaac1672r336:FQ.R:=.le (.mul (-9) (.v 15)) (.v 13)
private noncomputable def lp6fbaac1672r337:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp6fbaac1672r338:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lp6fbaac1672r339:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 14))
private noncomputable def lp6fbaac1672r340:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def lp6fbaac1672r341:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp6fbaac1672r342:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lp6fbaac1672r343:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp6fbaac1672r344:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 15))
private noncomputable def lp6fbaac1672r345:FQ.R:=.le (.mul (-3) (.v 15)) (.v 13)
private noncomputable def lp6fbaac1672r346:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 38))
private noncomputable def lp6fbaac1672r347:FQ.R:=.le (.mul (4) (.add (.k 44) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r348:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def lp6fbaac1672r349:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def lp6fbaac1672r350:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def lp6fbaac1672r351:FQ.R:=.le (.mul (-4) (.v 15)) (.v 13)
private noncomputable def lp6fbaac1672r352:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp6fbaac1672r353:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp6fbaac1672r354:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def lp6fbaac1672r355:FQ.R:=.le (.v 15) (.mul (16) (.k 16))
private noncomputable def lp6fbaac1672r356:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp6fbaac1672r357:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def lp6fbaac1672r358:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 14)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lp6fbaac1672r359:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 15)
private noncomputable def lp6fbaac1672r360:FQ.R:=.le (.v 3) (.k 253)
private noncomputable def lp6fbaac1672r361:FQ.R:=.le (.add (.k 253) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r362:FQ.R:=.le (.v 15) (.mul (16) (.k 19))
private noncomputable def lp6fbaac1672r363:FQ.R:=.le (.mul (4) (.add (.k 67) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r364:FQ.R:=.le (.v 15) (.mul (16) (.k 20))
private noncomputable def lp6fbaac1672r365:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 15)
private noncomputable def lp6fbaac1672r366:FQ.R:=.le (.v 3) (.k 293)
private noncomputable def lp6fbaac1672r367:FQ.R:=.le (.add (.k 293) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r368:FQ.R:=.le (.v 15) (.mul (16) (.k 22))
private noncomputable def lp6fbaac1672r369:FQ.R:=.le (.mul (4) (.add (.k 77) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r370:FQ.R:=.le (.v 15) (.mul (16) (.k 23))
private noncomputable def lp6fbaac1672r371:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 15)
private noncomputable def lp6fbaac1672r372:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul (2) (.v 6))) (.mul (4) (.k 64))
private noncomputable def lp6fbaac1672r373:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 15)
private noncomputable def lp6fbaac1672r374:FQ.R:=.le (.v 7) (.k 533)
private noncomputable def lp6fbaac1672r375:FQ.R:=.le (.add (.k 533) (.k 1)) (.v 7)
private noncomputable def lp6fbaac1672r376:FQ.R:=.le (.v 15) (.mul (16) (.k 25))
private noncomputable def lp6fbaac1672r377:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r378:FQ.R:=.le (.v 15) (.mul (16) (.k 26))
private noncomputable def lp6fbaac1672r379:FQ.R:=.le (.mul (4) (.add (.k 90) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r380:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 15)
private noncomputable def lp6fbaac1672r381:FQ.R:=.le (.mul (2) (.add (.neg (.k 57)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r382:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 15)
private noncomputable def lp6fbaac1672r383:FQ.R:=.le (.mul (2) (.add (.neg (.k 49)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r384:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 14)) (.mul (3) (.v 6)))
private noncomputable def lp6fbaac1672r385:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp6fbaac1672r386:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def lp6fbaac1672r387:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp6fbaac1672r388:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp6fbaac1672r389:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def lp6fbaac1672r390:FQ.R:=.le (.mul (4) (.add (.k 74) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r391:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r392:FQ.R:=.le (.v 7) (.k 405)
private noncomputable def lp6fbaac1672r393:FQ.R:=.le (.add (.k 405) (.k 1)) (.v 7)
private noncomputable def lp6fbaac1672r394:FQ.R:=.le (.mul (4) (.add (.k 91) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r395:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 56))
private noncomputable def lp6fbaac1672r396:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lp6fbaac1672r397:FQ.R:=.le (.v 3) (.k 381)
private noncomputable def lp6fbaac1672r398:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.v 14))
private noncomputable def lp6fbaac1672r399:FQ.R:=.le (.add (.k 381) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r400:FQ.R:=.le (.mul (4) (.add (.k 100) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r401:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r402:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 64))
private noncomputable def lp6fbaac1672r403:FQ.R:=.le (.v 3) (.k 433)
private noncomputable def lp6fbaac1672r404:FQ.R:=.le (.add (.k 433) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r405:FQ.R:=.le (.mul (4) (.add (.k 113) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r406:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 72))
private noncomputable def lp6fbaac1672r407:FQ.R:=.le (.mul (4) (.add (.k 72) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r408:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6)))
private noncomputable def lp6fbaac1672r409:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lp6fbaac1672r410:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r411:FQ.R:=.le (.mul (8) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r412:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.v 14))
private noncomputable def lp6fbaac1672r413:FQ.R:=.eq (.v 10) (.mul (2) (.v 15))
private noncomputable def lp6fbaac1672r414:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.v 15))
private noncomputable def lp6fbaac1672r415:FQ.R:=.le (.v 4) (.k 341)
private noncomputable def lp6fbaac1672r416:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def lp6fbaac1672r417:FQ.R:=.le (.v 3) (.k 385)
private noncomputable def lp6fbaac1672r418:FQ.R:=.le (.add (.k 385) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r419:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 96))
private noncomputable def lp6fbaac1672r420:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 101))
private noncomputable def lp6fbaac1672r421:FQ.R:=.le (.v 3) (.k 453)
private noncomputable def lp6fbaac1672r422:FQ.R:=.le (.add (.k 453) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r423:FQ.R:=.le (.mul (4) (.add (.k 119) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r424:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 117))
private noncomputable def lp6fbaac1672r425:FQ.R:=.le (.v 3) (.k 521)
private noncomputable def lp6fbaac1672r426:FQ.R:=.le (.add (.k 521) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r427:FQ.R:=.le (.mul (4) (.add (.k 136) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r428:FQ.R:=.le (.v 3) (.k 589)
private noncomputable def lp6fbaac1672r429:FQ.R:=.le (.add (.k 589) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r430:FQ.R:=.le (.mul (16) (.add (.k 28) (.k 1))) (.v 14)
private noncomputable def lp6fbaac1672r431:FQ.R:=.le (.mul (2) (.add (.neg (.k 145)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r432:FQ.R:=.le (.sub (.sub (.v 4) (.v 10)) (.v 6)) (.mul (2) (.neg (.k 86)))
private noncomputable def lp6fbaac1672r433:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 91))
private noncomputable def lp6fbaac1672r434:FQ.R:=.le (.mul (4) (.add (.k 92) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp6fbaac1672r435:FQ.R:=.le (.mul (2) (.add (.neg (.k 88)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r436:FQ.R:=.le (.mul (2) (.add (.neg (.k 87)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r437:FQ.R:=.le (.mul (2) (.add (.neg (.k 86)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp6fbaac1672r438:FQ.R:=.eq (.v 10) (.mul (3) (.v 14))
private noncomputable def lp6fbaac1672r439:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.v 14))
private noncomputable def lp6fbaac1672r440:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.v 14))
private noncomputable def lp6fbaac1672r441:FQ.R:=.le (.mul (17) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp6fbaac1672r442:FQ.R:=.le (.mul (4) (.v 14)) (.v 10)
private noncomputable def lp6fbaac1672r443:FQ.R:=.le (.mul (4) (.v 14)) (.v 8)
private noncomputable def lp6fbaac1672r444:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 12)
private noncomputable def lp6fbaac1672r445:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def lp6fbaac1672r446:FQ.R:=.le (.mul (-5) (.v 15)) (.v 13)
private noncomputable def lp6fbaac1672r447:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp6fbaac1672r448:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def lp6fbaac1672r449:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def lp6fbaac1672r450:FQ.R:=.le (.mul (2) (.v 15)) (.v 13)
private noncomputable def lp6fbaac1672r451:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def lp6fbaac1672r452:FQ.R:=.le (.mul (9) (.v 15)) (.v 13)
private noncomputable def lp6fbaac1672r453:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 8)
private noncomputable def lp6fbaac1672r454:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def lp6fbaac1672r455:FQ.R:=.le (.add (.mul (-3) (.v 15)) (.mul (3) (.v 16))) (.v 13)
private noncomputable def lp6fbaac1672r456:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 16)
private noncomputable def lp6fbaac1672r457:FQ.R:=.le (.v 16) (.k 1682)
private noncomputable def lp6fbaac1672r458:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 15)
private noncomputable def lp6fbaac1672r459:FQ.R:=.le (.v 16) (.k 2002)
private noncomputable def lp6fbaac1672r460:FQ.R:=.le (.v 16) (.k 2322)
private noncomputable def lp6fbaac1672r461:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 16))
private noncomputable def lp6fbaac1672r462:FQ.R:=.le (.v 16) (.k 828)
private noncomputable def lp6fbaac1672r463:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp6fbaac1672r464:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp6fbaac1672r465:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 16))
private noncomputable def lp6fbaac1672r466:FQ.R:=.le (.v 16) (.k 2108)
private noncomputable def lp6fbaac1672r467:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 16)
private noncomputable def lp6fbaac1672r468:FQ.R:=.le (.v 16) (.k 1042)
private noncomputable def lp6fbaac1672r469:FQ.R:=.le (.v 16) (.k 1362)
private noncomputable def lp6fbaac1672r470:FQ.R:=.le (.v 16) (.k 428)
private noncomputable def lp6fbaac1672r471:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def lp6fbaac1672r472:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def lp6fbaac1672r473:FQ.R:=.le (.k 256) (.v 16)
private noncomputable def lp6fbaac1672r474:FQ.R:=.le (.v 16) (.v 10)
private noncomputable def lp6fbaac1672r475:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 16))
private noncomputable def lp6fbaac1672r476:FQ.R:=.le (.mul (-4) (.v 16)) (.v 13)
private noncomputable def lp6fbaac1672r477:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 17)
private noncomputable def lp6fbaac1672r478:FQ.R:=.le (.v 17) (.k 1682)
@[reducible] private noncomputable def lp6fbaac1672c0:List FQ.C:=[⟨[lp6fbaac1672r0,lp6fbaac1672r1],[1,1]⟩]
private theorem lp6fbaac1672k0:FQ.allOk 1 lp6fbaac1672c0=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c1:List FQ.C:=[⟨[lp6fbaac1672r2,lp6fbaac1672r3,lp6fbaac1672r4,lp6fbaac1672r5],[2,1,1,3]⟩]
private theorem lp6fbaac1672k1:FQ.allOk 3 lp6fbaac1672c1=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c2:List FQ.C:=[⟨[lp6fbaac1672r6,lp6fbaac1672r7,lp6fbaac1672r8],[1,1,1]⟩]
private theorem lp6fbaac1672k2:FQ.allOk 4 lp6fbaac1672c2=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c3:List FQ.C:=[⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r11,lp6fbaac1672r12,lp6fbaac1672r13],[-1,1,1,3,1]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r15,lp6fbaac1672r16,lp6fbaac1672r17,lp6fbaac1672r18],[16,1,4,4,6]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r20,lp6fbaac1672r21,lp6fbaac1672r22,lp6fbaac1672r23],[2,1,1,1,-3,1]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r11,lp6fbaac1672r24,lp6fbaac1672r25],[-1,1,1,3,1]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r11,lp6fbaac1672r26,lp6fbaac1672r27],[-1,1,1,3,1]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r11,lp6fbaac1672r28,lp6fbaac1672r29],[1,2,2,3,2]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r11,lp6fbaac1672r30,lp6fbaac1672r18],[1,2,2,3,2]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r11,lp6fbaac1672r32,lp6fbaac1672r25],[1,2,2,3,4]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r11,lp6fbaac1672r33,lp6fbaac1672r34],[1,2,2,3,4]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r11,lp6fbaac1672r35,lp6fbaac1672r36],[1,2,2,3,4]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r11,lp6fbaac1672r37,lp6fbaac1672r38],[-1,1,1,3,2]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r11,lp6fbaac1672r39,lp6fbaac1672r40],[-1,1,1,3,2]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r11,lp6fbaac1672r41,lp6fbaac1672r42],[-1,1,1,3,2]⟩]
private theorem lp6fbaac1672k3:FQ.allOk 6 lp6fbaac1672c3=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c4:List FQ.C:=[⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r43,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r46,lp6fbaac1672r47],[-2,6,-1,6,16,10,4]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r48,lp6fbaac1672r49,lp6fbaac1672r50,lp6fbaac1672r51,lp6fbaac1672r52],[16,-4,1,8,4,6]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r43,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r53,lp6fbaac1672r54],[4,8,-3,8,48,10,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r43,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r55,lp6fbaac1672r56],[-2,6,-1,6,16,10,4]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r48,lp6fbaac1672r49,lp6fbaac1672r57,lp6fbaac1672r58,lp6fbaac1672r59],[16,-4,1,8,4,6]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r43,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r60,lp6fbaac1672r61],[4,8,-3,8,48,10,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r43,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r62,lp6fbaac1672r63],[3,6,-1,6,16,5,4]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r43,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r64,lp6fbaac1672r65],[4,8,-3,8,48,10,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r43,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r66,lp6fbaac1672r67],[4,8,-3,8,48,10,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r68,lp6fbaac1672r69,lp6fbaac1672r70,lp6fbaac1672r71,lp6fbaac1672r72],[80,24,7,14,3,12,17]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r73,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r74,lp6fbaac1672r75],[4,8,3,8,48,13,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r73,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r76,lp6fbaac1672r77],[4,8,3,8,48,13,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r73,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r60,lp6fbaac1672r78],[4,8,3,8,48,13,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r10,lp6fbaac1672r73,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r64,lp6fbaac1672r79],[4,8,3,8,48,13,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r80,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r76,lp6fbaac1672r81],[4,8,3,8,48,17,12]⟩,⟨[lp6fbaac1672r9,lp6fbaac1672r31,lp6fbaac1672r80,lp6fbaac1672r44,lp6fbaac1672r45,lp6fbaac1672r82,lp6fbaac1672r83],[4,8,3,8,48,17,12]⟩]
private theorem lp6fbaac1672k4:FQ.allOk 7 lp6fbaac1672c4=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c5:List FQ.C:=[⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r86,lp6fbaac1672r87,lp6fbaac1672r88,lp6fbaac1672r89],[5,3,3,3,1,2,6,4]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r90,lp6fbaac1672r91,lp6fbaac1672r92,lp6fbaac1672r93,lp6fbaac1672r94,lp6fbaac1672r95],[7,6,16,2,-8,3,3,12]⟩]
private theorem lp6fbaac1672k5:FQ.allOk 7 lp6fbaac1672c5=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c6:List FQ.C:=[⟨[lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r96,lp6fbaac1672r97,lp6fbaac1672r98,lp6fbaac1672r99,lp6fbaac1672r100,lp6fbaac1672r101,lp6fbaac1672r102,lp6fbaac1672r103],[32,4,8,8,8,-1,4,9,20,24]⟩,⟨[lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r96,lp6fbaac1672r97,lp6fbaac1672r98,lp6fbaac1672r99,lp6fbaac1672r100,lp6fbaac1672r104,lp6fbaac1672r105,lp6fbaac1672r103],[32,4,8,8,8,-1,4,9,20,24]⟩,⟨[lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r96,lp6fbaac1672r97,lp6fbaac1672r98,lp6fbaac1672r99,lp6fbaac1672r100,lp6fbaac1672r106,lp6fbaac1672r107,lp6fbaac1672r103],[32,4,8,8,8,-1,4,9,20,24]⟩,⟨[lp6fbaac1672r2,lp6fbaac1672r108,lp6fbaac1672r96,lp6fbaac1672r85,lp6fbaac1672r109,lp6fbaac1672r110,lp6fbaac1672r98,lp6fbaac1672r111,lp6fbaac1672r112,lp6fbaac1672r113],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lp6fbaac1672r2,lp6fbaac1672r108,lp6fbaac1672r96,lp6fbaac1672r85,lp6fbaac1672r109,lp6fbaac1672r110,lp6fbaac1672r98,lp6fbaac1672r111,lp6fbaac1672r112,lp6fbaac1672r114],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r115,lp6fbaac1672r116,lp6fbaac1672r117,lp6fbaac1672r118,lp6fbaac1672r119,lp6fbaac1672r120,lp6fbaac1672r121,lp6fbaac1672r122],[14,10,4,12,8,-3,6,6,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r125,lp6fbaac1672r126,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r128,lp6fbaac1672r129],[14,4,12,8,-3,6,6,10,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r125,lp6fbaac1672r126,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r106,lp6fbaac1672r130],[14,4,12,8,-3,6,6,10,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r115,lp6fbaac1672r116,lp6fbaac1672r117,lp6fbaac1672r118,lp6fbaac1672r131,lp6fbaac1672r120,lp6fbaac1672r121,lp6fbaac1672r132],[14,13,4,12,8,3,6,6,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r125,lp6fbaac1672r133,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r106,lp6fbaac1672r134],[14,4,12,8,3,6,6,13,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r125,lp6fbaac1672r133,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r135,lp6fbaac1672r136],[14,4,12,8,3,6,6,13,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r86,lp6fbaac1672r87,lp6fbaac1672r137,lp6fbaac1672r138,lp6fbaac1672r139,lp6fbaac1672r140],[15,9,9,41,3,22,4,16,34,16]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r141,lp6fbaac1672r142,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r101,lp6fbaac1672r143],[14,4,12,8,3,6,6,17,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r141,lp6fbaac1672r142,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r144,lp6fbaac1672r145],[14,4,12,8,3,6,6,17,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r141,lp6fbaac1672r142,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r146,lp6fbaac1672r147],[14,4,12,8,3,6,6,17,12]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r123,lp6fbaac1672r124,lp6fbaac1672r141,lp6fbaac1672r142,lp6fbaac1672r127,lp6fbaac1672r121,lp6fbaac1672r148,lp6fbaac1672r149],[14,4,12,8,3,6,6,17,12]⟩]
private theorem lp6fbaac1672k6:FQ.allOk 9 lp6fbaac1672c6=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c7:List FQ.C:=[⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r150,lp6fbaac1672r151,lp6fbaac1672r152,lp6fbaac1672r153,lp6fbaac1672r154,lp6fbaac1672r155,lp6fbaac1672r156],[10,14,6,6,2,2,12,1,6,11,10]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r150,lp6fbaac1672r151,lp6fbaac1672r152,lp6fbaac1672r153,lp6fbaac1672r154,lp6fbaac1672r157,lp6fbaac1672r158],[20,28,12,12,4,4,24,-3,12,27,20]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r150,lp6fbaac1672r151,lp6fbaac1672r152,lp6fbaac1672r153,lp6fbaac1672r154,lp6fbaac1672r159,lp6fbaac1672r160],[10,14,6,6,2,2,12,1,6,11,10]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r150,lp6fbaac1672r151,lp6fbaac1672r152,lp6fbaac1672r153,lp6fbaac1672r154,lp6fbaac1672r161,lp6fbaac1672r162],[20,28,12,12,4,4,24,-3,12,27,20]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r150,lp6fbaac1672r151,lp6fbaac1672r152,lp6fbaac1672r153,lp6fbaac1672r154,lp6fbaac1672r163,lp6fbaac1672r164],[10,14,6,6,2,2,12,1,6,11,10]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r150,lp6fbaac1672r151,lp6fbaac1672r152,lp6fbaac1672r153,lp6fbaac1672r154,lp6fbaac1672r165,lp6fbaac1672r166],[20,28,12,12,4,4,24,-3,12,27,20]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r84,lp6fbaac1672r85,lp6fbaac1672r150,lp6fbaac1672r151,lp6fbaac1672r167,lp6fbaac1672r152,lp6fbaac1672r168,lp6fbaac1672r169,lp6fbaac1672r170],[10,42,18,18,6,6,1,16,-18,3,10]⟩,⟨[lp6fbaac1672r14,lp6fbaac1672r19,lp6fbaac1672r96,lp6fbaac1672r85,lp6fbaac1672r171,lp6fbaac1672r172,lp6fbaac1672r173,lp6fbaac1672r174,lp6fbaac1672r121,lp6fbaac1672r175,lp6fbaac1672r176],[8,8,4,4,2,2,-1,1,8,5,3]⟩,⟨[lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r96,lp6fbaac1672r97,lp6fbaac1672r98,lp6fbaac1672r177,lp6fbaac1672r178,lp6fbaac1672r179,lp6fbaac1672r180,lp6fbaac1672r101,lp6fbaac1672r181],[72,24,8,8,8,40,-4,-1,16,13,20]⟩]
private theorem lp6fbaac1672k7:FQ.allOk 10 lp6fbaac1672c7=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c8:List FQ.C:=[⟨[lp6fbaac1672r182,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r184,lp6fbaac1672r185,lp6fbaac1672r186,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r189,lp6fbaac1672r190,lp6fbaac1672r191,lp6fbaac1672r192,lp6fbaac1672r193],[1,65587260,936438834,659694617,80,283635964,10,480,200,1040384655,2553926460,-1579596872,102286362,73153222]⟩]
private theorem lp6fbaac1672k8:FQ.allOk 13 lp6fbaac1672c8=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c9:List FQ.C:=[⟨[lp6fbaac1672r182,lp6fbaac1672r183,lp6fbaac1672r194,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r150,lp6fbaac1672r185,lp6fbaac1672r186,lp6fbaac1672r195,lp6fbaac1672r188,lp6fbaac1672r196,lp6fbaac1672r197,lp6fbaac1672r190,lp6fbaac1672r198,lp6fbaac1672r199],[2,131174520,204572724,3953646978,3400159504,800,567271928,20,1040384175,400,96,1040384175,5107853880,-789798596,146306444]⟩,⟨[lp6fbaac1672r182,lp6fbaac1672r183,lp6fbaac1672r194,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r150,lp6fbaac1672r185,lp6fbaac1672r186,lp6fbaac1672r188,lp6fbaac1672r189,lp6fbaac1672r196,lp6fbaac1672r190,lp6fbaac1672r200,lp6fbaac1672r201],[1,65587260,102286362,936439314,659695577,400,283635964,10,200,1040384175,102286458,2553926940,-394899298,73153222]⟩,⟨[lp6fbaac1672r182,lp6fbaac1672r183,lp6fbaac1672r194,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r150,lp6fbaac1672r185,lp6fbaac1672r186,lp6fbaac1672r188,lp6fbaac1672r189,lp6fbaac1672r196,lp6fbaac1672r190,lp6fbaac1672r202,lp6fbaac1672r203],[1,65587260,102286362,936439314,659695577,400,283635964,10,200,1040384175,204572868,2553926940,394899298,73153222]⟩,⟨[lp6fbaac1672r182,lp6fbaac1672r183,lp6fbaac1672r194,lp6fbaac1672r2,lp6fbaac1672r204,lp6fbaac1672r185,lp6fbaac1672r186,lp6fbaac1672r188,lp6fbaac1672r205,lp6fbaac1672r196,lp6fbaac1672r206,lp6fbaac1672r207,lp6fbaac1672r208,lp6fbaac1672r209,lp6fbaac1672r210],[4,262349040,409145448,18123000116,4346476684,1134543856,40,800,4161536700,727730211,14377244460,1707694376,4161538300,1136875659,292612888]⟩]
private theorem lp6fbaac1672k9:FQ.allOk 14 lp6fbaac1672c9=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c10:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r205,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r218,lp6fbaac1672r219],[1,65587260,102286362,1297795851,936438914,187144880,96491084,10,5286263480,200,4062193967,2264453688,226102051,1206227077,73153222,1136875659]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r219],[1,65587260,102286362,1297795851,368765898,567673016,851308980,10,2538208,200,1042922383,1704982651,2715862869,30755192,73153222,1891693555]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r223,lp6fbaac1672r224,lp6fbaac1672r225,lp6fbaac1672r226,lp6fbaac1672r193],[1,408039277,2260459453,567673016,851308980,10,2538208,200,1042922383,65587260,104279932,1001936981,889756574,188704474,73153222,102286362]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r223,lp6fbaac1672r224,lp6fbaac1672r227,lp6fbaac1672r226,lp6fbaac1672r228],[1,102286362,1259348257,4530750429,283635964,10,3407774128,200,4448158303,65587260,616352534,1001936981,38447594,2553926940,73153222,614358964]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r223,lp6fbaac1672r224,lp6fbaac1672r227,lp6fbaac1672r229,lp6fbaac1672r230],[1,102286362,1259348257,4530750429,283635964,10,3407774128,200,4448158303,65587260,1552457574,1001936981,38447594,2553926940,394899298,73153222]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r231,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r223,lp6fbaac1672r224,lp6fbaac1672r227,lp6fbaac1672r232,lp6fbaac1672r221],[1,102286362,1259348257,7938524557,3407774128,283635964,10,200,1040384175,65587260,1757030394,1001936981,38447594,2553926940,394899298,73153222]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r189,lp6fbaac1672r216,lp6fbaac1672r233,lp6fbaac1672r234,lp6fbaac1672r235,lp6fbaac1672r236,lp6fbaac1672r237,lp6fbaac1672r238],[1,65587260,962663602,567673016,851308980,10,402284701,200,1442668876,205,144873025,123020768,449024679,1067524241,102286362,73153222]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r231,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r236,lp6fbaac1672r240,lp6fbaac1672r241,lp6fbaac1672r242,lp6fbaac1672r243,lp6fbaac1672r244,lp6fbaac1672r245],[3,196761780,306859086,2001693998,3128767149,1703019048,2553926940,30,600,-580814387,92265576,219459666,3121153725,1891693555,9910145508,187372579]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r247,lp6fbaac1672r193,lp6fbaac1672r230,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r249,lp6fbaac1672r250],[1,65587260,1976823489,283635964,10,510785388,1559495830,-394899298,102286362,73153222,4448158303,200,1274944888,1040384175,517287070,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r247,lp6fbaac1672r193,lp6fbaac1672r230,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r249,lp6fbaac1672r250],[2,131174520,3953646978,567271928,20,1040384575,1021570776,3118991660,-789798596,204572724,146306444,1040384175,8896316606,2549889776,1034574140,3102339926]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r253,lp6fbaac1672r254],[1,65587260,102286362,1976823489,283635964,10,510785388,1559495830,394899298,73153222,4448158303,200,1274944888,1040384175,517287118,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r253,lp6fbaac1672r254],[2,131174520,204572724,3953646978,567271928,20,1040384575,1021570776,3118991660,789798596,146306444,1040384175,8896316606,2549889776,1034574236,3102339926]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r259,lp6fbaac1672r260],[1,102286362,1976823489,283635964,10,510785388,1493908570,-65587260,73153222,394899298,4448158303,200,1274944888,1040384175,1034329110,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r261,lp6fbaac1672r262],[1,102286362,1976823489,283635964,10,510785388,1493908570,-65587260,73153222,394899298,4448158303,200,1274944888,1040384175,1034329110,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r259,lp6fbaac1672r260],[2,204572724,3953646978,567271928,20,1040384575,1021570776,2987817140,-131174520,146306444,789798596,1040384175,8896316606,2549889776,2068658220,3102339926]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r261,lp6fbaac1672r262],[2,204572724,3953646978,567271928,20,1040384575,1021570776,2987817140,-131174520,146306444,789798596,1040384175,8896316606,2549889776,2068658220,3102339926]⟩]
private theorem lp6fbaac1672k10:FQ.allOk 15 lp6fbaac1672c10=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c11:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r265,lp6fbaac1672r218,lp6fbaac1672r266],[2,131174520,204572724,2595591702,2250886640,1634454372,1576442816,1892023454,2459295382,20,400,693589450,444765998,2405016050,929763,146306444,2270032266]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r267],[6,393523560,613718172,19041208306,13906909676,11481988368,7926957002,9628772786,60,1200,2080768350,15208235529,20720367990,-368617695,438919332,13562756718,11254433200]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r268,lp6fbaac1672r245],[24,2454872688,5785194724,42227783100,3024098276,17631900308,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r249,lp6fbaac1672r244],[2,131174520,204572724,2595591702,1634454372,1576442816,1892023454,2459295382,20,400,693589450,2405016050,439849095,146306444,2270032266,4916903,2250886640]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r269,lp6fbaac1672r270,lp6fbaac1672r4],[8,818290896,10382366808,36246003432,1387180500,2269087712,80,1600,2774357800,524698080,307580752,2989044071,585225776,4161538300,24592953820,11047161607,32810908624]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r249,lp6fbaac1672r271,lp6fbaac1672r272,lp6fbaac1672r242],[2,204572724,2595591702,2250886640,1892023454,2459295382,20,400,131174520,2536190570,439849095,146306444,2270032266,4916903,-940864922,-2270032266,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r273,lp6fbaac1672r244],[2,131174520,204572724,2595591702,1634454372,1576442816,1892023454,2459295382,20,400,693589450,2405016050,439849095,146306444,2270032266,4916903,2250886640]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r274,lp6fbaac1672r275,lp6fbaac1672r4],[8,818290896,10382366808,36246003432,1387180500,2269087712,80,1600,2774357800,524698080,307580752,2989044071,585225776,4161538300,24592953820,11047161607,32810908624]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r273,lp6fbaac1672r271,lp6fbaac1672r272,lp6fbaac1672r242],[2,204572724,2595591702,2250886640,1892023454,2459295382,20,400,131174520,2536190570,439849095,146306444,2270032266,4916903,-940864922,-2270032266,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r276,lp6fbaac1672r277],[12,1227436344,2892597362,21113891550,1512049138,8815950154,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r278,lp6fbaac1672r279],[24,2454872688,5785194724,42227783100,3024098276,17631900308,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r280,lp6fbaac1672r281],[6,393523560,613718172,19041208306,13906909676,11481988368,7926957002,9628772786,60,1200,2080768350,20720367990,2444990605,438919332,13562756718,12394627229,11254433200]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r282,lp6fbaac1672r283],[12,1227436344,2892597362,21113891550,1512049138,8815950154,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r284,lp6fbaac1672r244],[2,131174520,204572724,2595591702,1634454372,1576442816,1892023454,2459295382,20,400,693589450,2405016050,439849095,146306444,2270032266,4916903,2250886640]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r285,lp6fbaac1672r286],[9,920577258,11680162659,19761681444,5303208355,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r287,lp6fbaac1672r288],[6,393523560,613718172,7786775106,13906909676,5854771768,7926957002,9628772786,60,1200,2080768350,9465934790,1038186455,438919332,7935540118,2546998179,5627216600]⟩]
private theorem lp6fbaac1672k11:FQ.allOk 16 lp6fbaac1672c11=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c12:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r289,lp6fbaac1672r290,lp6fbaac1672r4],[8,818290896,10382366808,36246003432,1387180500,2269087712,80,1600,2774357800,524698080,307580752,2989044071,585225776,4161538300,24592953820,11047161607,32810908624]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r287,lp6fbaac1672r271,lp6fbaac1672r272,lp6fbaac1672r242],[2,204572724,2595591702,2250886640,1892023454,2459295382,20,400,131174520,2536190570,439849095,146306444,2270032266,4916903,-940864922,-2270032266,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r291,lp6fbaac1672r292],[12,1227436344,2892597362,21113891550,1512049138,8815950154,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r293,lp6fbaac1672r294],[24,2454872688,5785194724,42227783100,3024098276,17631900308,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r295,lp6fbaac1672r296],[6,393523560,613718172,19041208306,13906909676,11481988368,7926957002,9628772786,60,1200,2080768350,20720367990,2444990605,438919332,13562756718,12394627229,11254433200]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r297,lp6fbaac1672r298],[12,1227436344,2892597362,21113891550,1512049138,8815950154,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r299,lp6fbaac1672r300],[6,393523560,613718172,7786775106,13906909676,5854771768,7926957002,9628772786,60,1200,2080768350,9465934790,1038186455,438919332,7935540118,2546998179,5627216600]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r301,lp6fbaac1672r302],[9,920577258,11680162659,19761681444,5303208355,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r259,lp6fbaac1672r303],[6,393523560,613718172,7786775106,13906909676,5854771768,7926957002,9628772786,60,1200,2080768350,9465934790,1038186455,438919332,7935540118,2546998179,5627216600]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r304,lp6fbaac1672r305],[9,920577258,11680162659,19761681444,5303208355,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r306,lp6fbaac1672r307],[12,1227436344,2892597362,21113891550,1512049138,8815950154,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r308,lp6fbaac1672r309],[24,2454872688,5785194724,42227783100,3024098276,17631900308,24439163444,240,2028216288,4800,8999145496,1574094240,9082474995,1755677328,12023243772,25361905700,34179569859]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r310,lp6fbaac1672r311],[6,393523560,613718172,19041208306,13906909676,11481988368,7926957002,9628772786,60,1200,2080768350,20720367990,2444990605,438919332,13562756718,12394627229,11254433200]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r312,lp6fbaac1672r313],[12,1227436344,2892597362,21113891550,1512049138,8815950154,12219581722,120,1014108144,2400,4499572748,787047120,1370999285,877838664,6011621886,12680952850,13919546717]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r314,lp6fbaac1672r315],[6,393523560,613718172,7786775106,13906909676,5854771768,7926957002,9628772786,60,1200,2080768350,9465934790,1038186455,438919332,7935540118,2546998179,5627216600]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r316,lp6fbaac1672r317],[9,920577258,11680162659,19761681444,5303208355,7855932031,90,16465632234,1800,8609696603,590285340,8201960377,2380683076,658378998,8609696603,8027242970,3590133273]⟩]
private theorem lp6fbaac1672k12:FQ.allOk 16 lp6fbaac1672c12=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c13:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r217,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r318],[2,131174520,204572724,2595591702,2250886640,1634454372,1576442816,1892023454,2459295382,20,400,693589450,2405016050,439849095,146306444,2270032266,4916903]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r220,lp6fbaac1672r221,lp6fbaac1672r266,lp6fbaac1672r319],[2,204572724,2595591702,2250886640,1634454372,1576442816,1892023454,2459295382,20,400,693589450,131174520,2541107473,439849095,146306444,2270032266,2536190570]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r234,lp6fbaac1672r193,lp6fbaac1672r320,lp6fbaac1672r321,lp6fbaac1672r322],[2,131174520,2595591702,737531796,1135346032,1702617960,20,5076416,400,2085844766,2808499963,5431725738,246041536,204572724,1891693555,146306444,1891693555]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r231,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r234,lp6fbaac1672r323,lp6fbaac1672r324,lp6fbaac1672r325,lp6fbaac1672r322],[2,131174520,2595591702,742608212,5076416,1135346032,1702617960,20,400,2080768350,2350096964,5431725738,246041536,1891693555,204572724,146306444,1891693555]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r234,lp6fbaac1672r326,lp6fbaac1672r327,lp6fbaac1672r238,lp6fbaac1672r322],[2,131174520,2595591702,737531796,1135346032,1702617960,20,5076416,400,2085844766,1482548517,5431725738,246041536,204572724,1687120831,146306444,1891693555]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r189,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r234,lp6fbaac1672r235,lp6fbaac1672r326,lp6fbaac1672r319,lp6fbaac1672r328,lp6fbaac1672r322],[3,1399522763,2357037401,1703019048,2553926940,30,600,627287735,2493864790,196761780,548282922,369062304,1250739707,306859086,855141393,219459666,965238084]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r331,lp6fbaac1672r332,lp6fbaac1672r333,lp6fbaac1672r334,lp6fbaac1672r335,lp6fbaac1672r193,lp6fbaac1672r336],[14,918221640,6459598378,16836731196,26302595362,6854411786,140,2800,4855126150,1459919048,18183999998,11709543536,3372219120,-16564669686,3753387489,1432009068,1024145108]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r337,lp6fbaac1672r338,lp6fbaac1672r339,lp6fbaac1672r340,lp6fbaac1672r242],[2,131174520,204572724,344705062,940864922,19145626,4142910094,208408742,20,400,3057377,2405016050,2250886640,-2270032266,439849095,146306444,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r341,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r338,lp6fbaac1672r339,lp6fbaac1672r340,lp6fbaac1672r342,lp6fbaac1672r343],[2,131174520,204572724,2595591702,2250886640,940864922,1892023454,2459295382,20,2080769150,3057377,2405016050,-2270032266,439849095,146306444,400,2270032266]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r331,lp6fbaac1672r332,lp6fbaac1672r334,lp6fbaac1672r344,lp6fbaac1672r193,lp6fbaac1672r345],[2,131174520,1019148886,674443824,1634454372,3468466270,882852566,20,400,693589450,206700338,2405016050,1576442816,-2270032266,439849095,204572724,146306444]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r233,lp6fbaac1672r338,lp6fbaac1672r240,lp6fbaac1672r241,lp6fbaac1672r242,lp6fbaac1672r346],[2,131174520,204572724,898049358,6606763672,1135346032,1702617960,20,400,1136213984,1648338628,2085844766,-1891693555,61510384,146306444,2080769150,1891693555]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r217,lp6fbaac1672r337,lp6fbaac1672r338,lp6fbaac1672r240,lp6fbaac1672r241,lp6fbaac1672r242,lp6fbaac1672r1,lp6fbaac1672r249],[2,131174520,204572724,325559436,940864922,4162055720,189263116,20,400,2405016050,2270032266,-2270032266,439849095,146306444,2080769150,19145626,1197851]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r231,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r240,lp6fbaac1672r241,lp6fbaac1672r242,lp6fbaac1672r244,lp6fbaac1672r347,lp6fbaac1672r270],[8,524698080,818290896,25515915248,8343379064,4541384128,6810471840,80,1600,-7566774220,-6593354512,2137735091,585225776,8323076600,26427054688,7566774220,4913611839]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r217,lp6fbaac1672r338,lp6fbaac1672r240,lp6fbaac1672r241,lp6fbaac1672r242,lp6fbaac1672r244,lp6fbaac1672r273],[2,131174520,204572724,2595591702,940864922,2270032266,1892023454,2459295382,20,400,2405016050,-2270032266,439849095,146306444,2080769150,2250886640,1197851]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r341,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r338,lp6fbaac1672r240,lp6fbaac1672r241,lp6fbaac1672r342,lp6fbaac1672r343],[2,131174520,204572724,2595591702,2250886640,940864922,1892023454,2459295382,20,2080769150,1197851,2405016050,-2270032266,439849095,146306444,400,2270032266]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r342,lp6fbaac1672r4,lp6fbaac1672r352],[12,787047120,212360974,14414862090,3403631568,120,9307019778,2764988,3102339926,6129424656,24918629812,-4738791576,1227436344,877838664,7718224617,44070879858,7718222217]⟩]
private theorem lp6fbaac1672k13:FQ.allOk 16 lp6fbaac1672c13=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c14:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r353,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r94],[3,196761780,4890086292,850907892,30,1040384175,691247,2553926540,6621395445,1040385375,6229657453,-1184697894,306859086,219459666,8142549234,600,1339461013]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r354,lp6fbaac1672r355],[3,196761780,299076038,2809316742,850907892,30,3594311515,10782934545,10391195753,-1184697894,306859086,219459666,13344474909,600,3121152525,3121153725,4160847053]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r330,lp6fbaac1672r331,lp6fbaac1672r334,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r357],[1,65587260,1297795851,4530750429,3594311515,283635964,10,8197881689,6121098789,-3594311515,-394899298,102286362,73153222,4448158303,200,1040384175,6148238455]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r359,lp6fbaac1672r360],[12,787047120,3403631568,120,18123001716,50207466848,40733217724,-10669262043,1227436344,877838664,53377899636,2400,4161538300,15034066404,12484610100,19770999878,23721881868]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r361,lp6fbaac1672r362],[8,524698080,10382366808,36246003432,4161538300,2269087712,80,-4161538300,217117328,2989044071,818290896,585225776,35585266424,1600,8323073400,24592953820,20492284858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r363,lp6fbaac1672r364],[132,8657518320,228806785312,260940700548,37439947248,1320,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,587156895996,26400,137330711100,93070197780,77528083282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r365,lp6fbaac1672r366],[12,787047120,3403631568,120,18123001716,50207466848,40733217724,-10669262043,1227436344,877838664,53377899636,2400,4161538300,15034066404,12484610100,19770999878,23721881868]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r367,lp6fbaac1672r368],[8,524698080,10382366808,36246003432,4161538300,2269087712,80,-4161538300,217117328,2989044071,818290896,585225776,35585266424,1600,8323073400,24592953820,20492284858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r369,lp6fbaac1672r370],[132,8657518320,228806785312,260940700548,37439947248,1320,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,587156895996,26400,137330711100,93070197780,77528083282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r371,lp6fbaac1672r372],[2,131174520,3953646978,567271928,20,1702617960,4067469305,3459515252,-789798596,204572724,146306444,8896316606,400,1187795408,2080768350,694050548,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r331,lp6fbaac1672r334,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r373,lp6fbaac1672r374],[1,65587260,1297795851,4530750429,3594311515,283635964,10,6121098789,-3594311515,-394899298,102286362,73153222,4448158303,200,1040384175,8197881689,6148238455]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r375,lp6fbaac1672r376],[3,196761780,299076038,2809316742,850907892,30,3594311515,10782934545,10391195753,-1184697894,306859086,219459666,13344474909,600,3121152525,3121153725,4160847053]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r377,lp6fbaac1672r378],[132,8657518320,228806785312,260940700548,37439947248,1320,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,587156895996,26400,137330711100,93070197780,77528083282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r379],[10,655872600,19768234890,2836359640,100,8513089800,22070399154,20763681518,-3948301733,1022863620,731532220,44481583030,2000,3466105258,5927917088,10403841750,2764988]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r380,lp6fbaac1672r381],[1,65587260,1976823489,283635964,10,851308980,2553926940,1729757626,-394899298,102286362,73153222,4448158303,200,593897704,1040384175,347025274,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r382,lp6fbaac1672r383],[1,65587260,1976823489,283635964,10,851308980,2553926940,1729757626,-394899298,102286362,73153222,4448158303,200,593897704,1040384175,347025274,1040384575]⟩]
private theorem lp6fbaac1672k14:FQ.allOk 16 lp6fbaac1672c14=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c15:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r341,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r247,lp6fbaac1672r193,lp6fbaac1672r230,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r343],[9,590285340,10035561586,2552723676,90,9363457575,2073741,-7755849815,6148238455,18688972359,-3554093682,920577258,658378998,40033424727,1800,616314251,7755849815]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r334,lp6fbaac1672r353,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r248,lp6fbaac1672r384],[3,196761780,26225426049,42064914414,4890086292,850907892,30,1040384175,691247,1513542365,13592251287,6229657453,-1184697894,306859086,219459666,600,7444012832]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r236,lp6fbaac1672r247,lp6fbaac1672r193,lp6fbaac1672r230,lp6fbaac1672r251,lp6fbaac1672r385,lp6fbaac1672r94],[6,393523560,17915110394,10388618902,1701815784,60,3121153725,1382494,3027084730,9269392180,12459314906,-2369395788,613718172,438919332,3121152525,3027084730,10813859836]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r330,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r386,lp6fbaac1672r4,lp6fbaac1672r45],[6,393523560,2591548754,9269392180,1701815784,60,3121153725,1382494,3027084730,12459314906,-2369395788,613718172,438919332,3121152525,12296476910,14392472908,16806178714]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r236,lp6fbaac1672r247,lp6fbaac1672r193,lp6fbaac1672r230,lp6fbaac1672r271,lp6fbaac1672r272,lp6fbaac1672r242],[3,196761780,3893387553,7444012832,850907892,30,600,691247,1513542365,6148238455,6229657453,-1184697894,306859086,219459666,-11248478911,1513542365,3121153725]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r330,lp6fbaac1672r331,lp6fbaac1672r334,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r357],[2,131174520,2595591702,9061500858,7188623030,567271928,20,1040384575,16395763378,12242197578,-7188623030,-789798596,204572724,146306444,1040384175,8896316606,12296476910]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r354,lp6fbaac1672r355],[6,393523560,598152076,5618633484,1701815784,60,3121153725,7188623030,21565869090,20782391506,-2369395788,613718172,438919332,3121152525,26688949818,6242307450,8321694106]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r361,lp6fbaac1672r362],[8,524698080,10382366808,36246003432,4161538300,2269087712,80,4161538300,-4161538300,217117328,2989044071,818290896,585225776,4161536700,35585266424,24592953820,20492284858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r363,lp6fbaac1672r364],[132,8657518320,228806785312,260940700548,37439947248,1320,68665381950,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,68665355550,587156895996,93070197780,77528083282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r367,lp6fbaac1672r368],[8,524698080,10382366808,36246003432,4161538300,2269087712,80,4161538300,-4161538300,217117328,2989044071,818290896,585225776,4161536700,35585266424,24592953820,20492284858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r369,lp6fbaac1672r370],[132,8657518320,228806785312,260940700548,37439947248,1320,68665381950,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,68665355550,587156895996,93070197780,77528083282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r371,lp6fbaac1672r372],[2,131174520,3953646978,567271928,20,1040384575,1702617960,4067469305,3459515252,-789798596,204572724,146306444,1040384175,8896316606,1187795408,694050548,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r331,lp6fbaac1672r334,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r373,lp6fbaac1672r374],[2,131174520,2595591702,9061500858,7188623030,567271928,20,1040384575,12242197578,-7188623030,-789798596,204572724,146306444,1040384175,8896316606,16395763378,12296476910]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r375,lp6fbaac1672r376],[6,393523560,598152076,5618633484,1701815784,60,3121153725,7188623030,21565869090,20782391506,-2369395788,613718172,438919332,3121152525,26688949818,6242307450,8321694106]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r377,lp6fbaac1672r378],[132,8657518320,228806785312,260940700548,37439947248,1320,68665381950,31023399260,48809631660,212058129412,-28859157891,13501799784,9656225304,68665355550,587156895996,93070197780,77528083282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r379],[10,655872600,19768234890,2836359640,100,5201922875,8513089800,22070399154,20763681518,-3948301733,1022863620,731532220,5201920875,44481583030,3466105258,5927917088,2764988]⟩]
private theorem lp6fbaac1672k15:FQ.allOk 16 lp6fbaac1672c15=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c16:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r380,lp6fbaac1672r381],[2,131174520,3953646978,567271928,20,1040384575,1702617960,5107853880,3459515252,-789798596,204572724,146306444,1040384175,8896316606,1187795408,694050548,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r382,lp6fbaac1672r383],[2,131174520,3953646978,567271928,20,1040384575,1702617960,5107853880,3459515252,-789798596,204572724,146306444,1040384175,8896316606,1187795408,694050548,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r216,lp6fbaac1672r233,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r247,lp6fbaac1672r193,lp6fbaac1672r230,lp6fbaac1672r251,lp6fbaac1672r388,lp6fbaac1672r389],[12,787047120,23684513763,3403631568,120,6242307450,2764988,43895886989,18538784360,43131738180,24918629812,-4738791576,1227436344,877838664,6242305050,12484614900,9482012647]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r342,lp6fbaac1672r4,lp6fbaac1672r352],[12,787047120,1227436344,212360974,14414862090,3403631568,120,9307019778,2765564,3102339926,6129424656,24918629812,4738791576,877838664,7718224617,44070879858,7718222217]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r94],[3,196761780,306859086,4890086292,850907892,30,1040384175,691391,2553926540,6621395445,1040385375,6229657453,1184697894,219459666,8142549234,600,1339461013]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r216,lp6fbaac1672r217,lp6fbaac1672r338,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r357],[1,65587260,102286362,1297795851,4530750429,3594311515,283635964,10,8197881737,6121098789,-3594311515,394899298,73153222,4448158303,200,1040384175,6148238455]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r354,lp6fbaac1672r245],[3,196761780,306859086,299076038,2809316742,850907892,30,3594311515,10782934545,10391195753,1184697894,219459666,13344474909,600,3121152525,3121153725,4160846909]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r390,lp6fbaac1672r270],[8,524698080,818290896,14619160304,15814587912,2269087712,80,-6204679852,4086283104,12475966640,1608024421,585225776,35585266424,1600,8323073400,6204679852,6719892797]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r217,lp6fbaac1672r338,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r391,lp6fbaac1672r392],[1,65587260,102286362,1297795851,4530750429,3594311515,283635964,10,6121098789,-3594311515,394899298,73153222,4448158303,200,1040384175,8197881737,6148238455]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r393,lp6fbaac1672r277],[3,196761780,306859086,299076038,2809316742,850907892,30,3594311515,10782934545,10391195753,1184697894,219459666,13344474909,600,3121152525,3121153725,4160846909]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r394,lp6fbaac1672r395],[2,131174520,204572724,398606064,3953646978,567271928,20,1702617960,4067469305,3459515252,690648504,146306444,8896316606,400,2080768350,396600368,643784207]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r284,lp6fbaac1672r397],[12,787047120,1227436344,3403631568,120,18123001716,50207466848,40733217724,10669262043,877838664,53377899636,2400,4161538300,15034066404,12484610100,25701470921,23721881868]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r398,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r399,lp6fbaac1672r286],[8,524698080,818290896,10382366808,36246003432,4161538300,2269087712,80,-4161538300,217117328,2989044071,585225776,35585266424,1600,8323073400,24592953820,26640522929]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r400,lp6fbaac1672r290],[132,8657518320,13501799784,228806785312,260940700548,37439947248,1320,31023399260,48809631660,212058129412,28859157891,9656225304,587156895996,26400,137330711100,93070197780,100795626391]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r401,lp6fbaac1672r402],[2,131174520,204572724,3953646978,567271928,20,1702617960,4067469305,3459515252,789798596,146306444,8896316606,400,1187795408,2080768350,694050644,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r261,lp6fbaac1672r403],[12,787047120,1227436344,3403631568,120,18123001716,50207466848,40733217724,10669262043,877838664,53377899636,2400,4161538300,15034066404,12484610100,25701470921,23721881868]⟩]
private theorem lp6fbaac1672k16:FQ.allOk 16 lp6fbaac1672c16=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c17:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r398,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r404,lp6fbaac1672r294],[8,524698080,818290896,10382366808,36246003432,4161538300,2269087712,80,-4161538300,217117328,2989044071,585225776,35585266424,1600,8323073400,24592953820,26640522929]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r405,lp6fbaac1672r298],[132,8657518320,13501799784,228806785312,260940700548,37439947248,1320,31023399260,48809631660,212058129412,28859157891,9656225304,587156895996,26400,137330711100,93070197780,100795626391]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r299,lp6fbaac1672r406],[2,131174520,204572724,3953646978,567271928,20,1702617960,4067469305,3459515252,789798596,146306444,8896316606,400,1187795408,2080768350,694050644,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r407],[2,131174520,204572724,3953646978,567271928,20,1702617960,4414494627,4153565896,789798596,146306444,8896316606,400,694050644,1187795408,2080768350,691391]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r273,lp6fbaac1672r383],[1,65587260,102286362,1976823489,283635964,10,851308980,2553926940,1729757626,394899298,73153222,4448158303,200,593897704,1040384175,347025322,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r341,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r343],[9,590285340,920577258,10035561586,2552723676,90,9363457575,2074173,-7755849815,6148238455,18688972359,3554093682,658378998,40033424727,1800,616314251,7755849815]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r248,lp6fbaac1672r408],[3,196761780,306859086,26225426049,42064914414,4890086292,850907892,30,1040384175,691391,1513542365,13592251287,6229657453,1184697894,219459666,600,7444012832]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r385,lp6fbaac1672r94],[6,393523560,613718172,17915110394,10388618902,1701815784,60,3121153725,1382782,3027084730,9269392180,12459314906,2369395788,438919332,3121152525,3027084730,10813859836]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r409,lp6fbaac1672r4,lp6fbaac1672r45],[6,393523560,613718172,2591548754,9269392180,1701815784,60,3121153725,1382782,3027084730,12459314906,2369395788,438919332,3121152525,12296476910,14392472908,16806178714]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r271,lp6fbaac1672r272,lp6fbaac1672r242],[3,306859086,3893387553,7444012832,850907892,30,600,196761780,691391,1513542365,6148238455,6032895673,1184697894,219459666,-11248478911,1513542365,3121153725]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r398,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r410,lp6fbaac1672r245],[8,524698080,818290896,10382366808,36246003432,4161538300,2269087712,80,4161538300,-4161538300,217117328,2989044071,585225776,4161536700,35585266424,24592953820,26640522929]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r390,lp6fbaac1672r270],[8,524698080,818290896,14619160304,15814587912,2269087712,80,4161538300,-6204679852,4086283104,12475966640,1608024421,585225776,4161536700,35585266424,6204679852,6719892797]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r217,lp6fbaac1672r338,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r391,lp6fbaac1672r392],[2,131174520,204572724,2595591702,9061500858,7188623030,567271928,20,1040384575,12242197578,-7188623030,789798596,146306444,1040384175,8896316606,16395763474,12296476910]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r393,lp6fbaac1672r277],[6,393523560,613718172,598152076,5618633484,1701815784,60,3121153725,7188623030,21565869090,20782391506,2369395788,438919332,3121152525,26688949818,6242307450,8321693818]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r280,lp6fbaac1672r395],[2,131174520,204572724,3953646978,567271928,20,1040384575,1702617960,4067469305,3459515252,789798596,146306444,1040384175,8896316606,1187795408,694050644,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r398,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r399,lp6fbaac1672r286],[8,524698080,818290896,10382366808,36246003432,4161538300,2269087712,80,4161538300,-4161538300,217117328,2989044071,585225776,4161536700,35585266424,24592953820,26640522929]⟩]
private theorem lp6fbaac1672k17:FQ.allOk 16 lp6fbaac1672c17=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c18:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r400,lp6fbaac1672r290],[132,8657518320,13501799784,228806785312,260940700548,37439947248,1320,68665381950,31023399260,48809631660,212058129412,28859157891,9656225304,68665355550,587156895996,93070197780,100795626391]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r401,lp6fbaac1672r402],[2,131174520,204572724,3953646978,567271928,20,1040384575,1702617960,4067469305,3459515252,789798596,146306444,1040384175,8896316606,1187795408,694050644,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r398,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r404,lp6fbaac1672r294],[8,524698080,818290896,10382366808,36246003432,4161538300,2269087712,80,4161538300,-4161538300,217117328,2989044071,585225776,4161536700,35585266424,24592953820,26640522929]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r405,lp6fbaac1672r298],[132,8657518320,13501799784,228806785312,260940700548,37439947248,1320,68665381950,31023399260,48809631660,212058129412,28859157891,9656225304,68665355550,587156895996,93070197780,100795626391]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r299,lp6fbaac1672r406],[2,131174520,204572724,3953646978,567271928,20,1040384575,1702617960,4067469305,3459515252,789798596,146306444,1040384175,8896316606,1187795408,694050644,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r407],[2,131174520,204572724,3953646978,567271928,20,1040384575,1702617960,4414494627,4153565896,789798596,146306444,1040384175,8896316606,694050644,1187795408,691391]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r273,lp6fbaac1672r383],[2,131174520,204572724,3953646978,567271928,20,1040384575,1702617960,5107853880,3459515252,789798596,146306444,1040384175,8896316606,1187795408,694050644,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r216,lp6fbaac1672r233,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r388,lp6fbaac1672r389],[12,787047120,1227436344,23684513763,3403631568,120,6242307450,2765564,43895886989,18538784360,43131738180,24918629812,4738791576,877838664,6242305050,12484614900,9482012647]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r236,lp6fbaac1672r221,lp6fbaac1672r411],[15,983808900,1534295430,10768579682,28521706077,4254539460,150,3000,12213823851,1130646258,1537753105,8698358083,24964427991,13344476109,31148287265,1097298330,5923489470]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r337,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r412],[2,204572724,1019148886,674443824,1634454372,3468466270,882852566,20,400,693589450,470247229,1576442816,-2270032266,-2536190570,-131174520,146306444,439849095]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r332,lp6fbaac1672r334,lp6fbaac1672r413,lp6fbaac1672r256,lp6fbaac1672r345,lp6fbaac1672r414,lp6fbaac1672r193],[2,1019148886,674443824,1634454372,3468466270,882852566,20,400,693589450,234970858,1576442816,-2270032266,-2536190570,-131174520,146306444,439849095,204572724]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r342,lp6fbaac1672r4,lp6fbaac1672r352],[6,613718172,7101250558,1701815784,60,4759690376,1294808,1232628502,-1061804870,3277073302,12065791346,-393523560,438919332,2369395788,4018383039,21929259442,4018381839]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r96,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r187,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r353,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r248,lp6fbaac1672r415],[1,102286362,638854688,7744372946,283635964,10,4890086292,1976823489,7289801592,658941163,2553926940,-1633827671,-65587260,73153222,394899298,200,5467189343]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r416,lp6fbaac1672r245,lp6fbaac1672r242],[1,102286362,446486871,1976823489,283635964,10,851308980,2553926940,2704554941,-65587260,73153222,394899298,4448158303,200,1040384575,1386963632,1040384175]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r341,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r343],[3,306859086,3550625279,850907892,30,3121152525,647404,616314251,-530902435,1638536651,6032895673,-196761780,219459666,1184697894,13344474909,600,2379845188]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r264,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r249,lp6fbaac1672r94],[3,306859086,4890086292,850907892,30,1040384175,2553926540,6621395445,1040385375,6032895673,-196761780,219459666,1184697894,8142549234,600,647404,1339461013]⟩]
private theorem lp6fbaac1672k18:FQ.allOk 16 lp6fbaac1672c18=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c19:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r249,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r417],[12,1227436344,3403631568,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,33608588929,4161538300,15034066404,12484610100,23721881868]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r418,lp6fbaac1672r270],[3,306859086,10669262043,850907892,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r273,lp6fbaac1672r419],[2,204572724,3953646978,567271928,20,1702617960,4067469305,3328340732,-131174520,146306444,789798596,8896316606,400,1187795408,2080768350,1387611036,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r391,lp6fbaac1672r420],[2,204572724,3953646978,567271928,20,-1551169963,1021570776,2987817140,-131174520,146306444,789798596,8896316606,400,2549889776,2080768350,2068658220,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r253,lp6fbaac1672r421],[12,1227436344,3403631568,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,4161538300,15034066404,12484610100,33608588929,23721881868]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r422,lp6fbaac1672r279],[3,306859086,10669262043,850907892,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r423,lp6fbaac1672r283],[8,818290896,11894971568,15814587912,2269087712,80,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,35585266424,1600,8323073400,4161538300,5893786181]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r284,lp6fbaac1672r424],[2,204572724,3953646978,567271928,20,-1551169963,1021570776,2987817140,-131174520,146306444,789798596,8896316606,400,2549889776,2080768350,2068658220,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r287,lp6fbaac1672r425],[12,1227436344,3403631568,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,4161538300,15034066404,12484610100,33608588929,23721881868]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r426,lp6fbaac1672r290],[3,306859086,10669262043,850907892,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r242,lp6fbaac1672r427,lp6fbaac1672r292],[8,818290896,11894971568,15814587912,2269087712,80,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,35585266424,1600,8323073400,4161538300,5893786181]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r295,lp6fbaac1672r428],[12,1227436344,3403631568,120,18123001716,50207466848,39946170604,-787047120,877838664,10669262043,53377899636,2400,4161538300,15034066404,12484610100,33608588929,23721881868]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r429,lp6fbaac1672r298],[3,306859086,10669262043,850907892,30,974329748,1882604669,2873701289,-196761780,219459666,13344474909,600,1040384575,202095920,3121152525,4738791576,6712640662]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r430],[3,306859086,5930470467,850907892,30,2553926940,6621396245,6032895673,-196761780,219459666,1184697894,13344474909,600,1040384575,1781693112,3121152525,647404]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r299,lp6fbaac1672r431],[1,102286362,1976823489,283635964,10,851308980,2553926940,1664170366,-65587260,73153222,394899298,4448158303,200,593897704,1040384175,693805518,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r341,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r249,lp6fbaac1672r45,lp6fbaac1672r343],[9,920577258,10035561586,2552723676,90,9363457575,-7755849815,6148238455,18098687019,-590285340,658378998,3554093682,40033424727,1800,1942212,616314251,7755849815]⟩]
private theorem lp6fbaac1672k19:FQ.allOk 16 lp6fbaac1672c19=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c20:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r264,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r248,lp6fbaac1672r249,lp6fbaac1672r408],[3,306859086,8102424333,4890086292,850907892,30,1040384175,4530750429,10575043223,6032895673,-196761780,219459666,1184697894,12304090734,600,647404,2913262403]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r96,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r409,lp6fbaac1672r432,lp6fbaac1672r433],[46,4705172652,394395169896,90933880494,13047254344,460,23928845225,1216646964,141372340562,173124840824,-3017013960,3365048212,32822727176,23928836025,33521089586,124602445770,58629437872]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r385,lp6fbaac1672r249,lp6fbaac1672r94],[6,613718172,17915110394,10388618902,1701815784,60,3121153725,3027084730,9269392180,12065791346,-393523560,438919332,2369395788,3121152525,3027084730,1294808,10813859836]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r263,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r409,lp6fbaac1672r4,lp6fbaac1672r249,lp6fbaac1672r45],[6,613718172,2591548754,9269392180,1701815784,60,3121153725,3027084730,12065791346,-393523560,438919332,2369395788,3121152525,12296476910,14392472908,1294808,16806178714]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r385,lp6fbaac1672r409,lp6fbaac1672r4,lp6fbaac1672r434,lp6fbaac1672r435],[66,6750899892,188816104298,18719973624,660,34332690975,47196841068,81742047816,-4328759160,4828112652,16792666680,34332677775,29172877012,55106712008,238471735990,37082747952,78779475066]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r385,lp6fbaac1672r409,lp6fbaac1672r4,lp6fbaac1672r394,lp6fbaac1672r436],[66,6750899892,188816104298,18719973624,660,34332690975,47196841068,81742047816,-4328759160,4828112652,16792666680,34332677775,29172877012,55106712008,238471735990,37082747952,78779475066]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r385,lp6fbaac1672r409,lp6fbaac1672r4,lp6fbaac1672r437],[6,613718172,26154857470,1701815784,60,3121153725,9270686988,7661780820,7431095256,-393523560,438919332,2369395788,3121152525,7146958268,514822552,26174127266,13904088270]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r271,lp6fbaac1672r272,lp6fbaac1672r242],[3,306859086,3893387553,7444012832,850907892,30,600,647404,1513542365,6148238455,6032895673,-196761780,219459666,1184697894,-11248478911,1513542365,3121153725]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r416,lp6fbaac1672r245],[2,204572724,892973742,3953646978,567271928,20,1040384575,1702617960,5107853880,5409109882,-131174520,146306444,789798596,1040384175,8896316606,2080769150,2773927264]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r418,lp6fbaac1672r270],[6,613718172,21338524086,1701815784,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r273,lp6fbaac1672r419],[2,204572724,3953646978,567271928,20,1040384575,1702617960,4067469305,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,1040384575]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r391,lp6fbaac1672r420],[2,204572724,3953646978,567271928,20,1040384575,-1551169963,1021570776,2987817140,-131174520,146306444,789798596,1040384175,8896316606,2549889776,2068658220,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r422,lp6fbaac1672r279],[6,613718172,21338524086,1701815784,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r423,lp6fbaac1672r283],[8,818290896,11894971568,15814587912,2269087712,80,4161538300,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,4161536700,35585266424,4161538300,5893786181]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r284,lp6fbaac1672r424],[2,204572724,3953646978,567271928,20,1040384575,-1551169963,1021570776,2987817140,-131174520,146306444,789798596,1040384175,8896316606,2549889776,2068658220,1551169963]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r426,lp6fbaac1672r290],[6,613718172,21338524086,1701815784,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩]
private theorem lp6fbaac1672k20:FQ.allOk 16 lp6fbaac1672c20=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c21:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r427,lp6fbaac1672r292],[8,818290896,11894971568,15814587912,2269087712,80,4161538300,6810471840,16269877220,13313362928,-524698080,585225776,2118809809,4161536700,35585266424,4161538300,5893786181]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r429,lp6fbaac1672r298],[6,613718172,21338524086,1701815784,60,3121153725,1948659496,3765209338,5747402578,-393523560,438919332,3121152525,26688949818,2080769150,404191840,9477583152,13425281324]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r430],[6,613718172,11860940934,1701815784,60,3121153725,5107853880,13242792490,12065791346,-393523560,438919332,2369395788,3121152525,26688949818,2080769150,3563386224,1294808]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r4,lp6fbaac1672r45,lp6fbaac1672r299,lp6fbaac1672r431],[2,204572724,3953646978,567271928,20,1040384575,1702617960,5107853880,3328340732,-131174520,146306444,789798596,1040384175,8896316606,1187795408,1387611036,2080769150]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r216,lp6fbaac1672r233,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r388,lp6fbaac1672r389],[12,1227436344,23684513763,3403631568,120,6242307450,2589616,43895886989,18538784360,43131738180,24131582692,-787047120,877838664,4738791576,6242305050,12484614900,9482012647]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r337,lp6fbaac1672r338,lp6fbaac1672r438,lp6fbaac1672r257,lp6fbaac1672r439],[2,204572724,1019148886,674443824,1634454372,3468466270,882852566,20,400,693589450,131174520,236168709,1576442816,-2270032266,-2536190570,146306444,439849095]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r337,lp6fbaac1672r338,lp6fbaac1672r438,lp6fbaac1672r257,lp6fbaac1672r440,lp6fbaac1672r193,lp6fbaac1672r4,lp6fbaac1672r242],[6,598152076,1078141818,10782799116,60,1200,393523560,2677014,946315580,6242307450,-3403360710,-4580361854,438919332,751757937,613718172,1719720018,6242307450]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r341,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r438,lp6fbaac1672r257,lp6fbaac1672r440,lp6fbaac1672r193,lp6fbaac1672r342,lp6fbaac1672r343],[2,2595591702,2250886640,940864922,1892023454,2459295382,20,2080769150,131174520,892338,-2270032266,-2536190570,146306444,439849095,204572724,400,2270032266]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r239,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r438,lp6fbaac1672r257,lp6fbaac1672r440,lp6fbaac1672r193,lp6fbaac1672r271,lp6fbaac1672r272,lp6fbaac1672r242],[3,3893387553,7444012832,850907892,30,600,196761780,1338507,1513542365,6148238455,6032895673,219459666,-1184697894,306859086,-11248478911,1513542365,3121153725]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r215,lp6fbaac1672r264,lp6fbaac1672r222,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r438,lp6fbaac1672r257,lp6fbaac1672r441],[15,1534295430,10768579682,28521706077,4254539460,150,3000,12213823851,1130646258,983808900,4395886575,8698358083,24964427991,13344476109,30164478365,1097298330,5923489470]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r264,lp6fbaac1672r216,lp6fbaac1672r387,lp6fbaac1672r337,lp6fbaac1672r338,lp6fbaac1672r353,lp6fbaac1672r442,lp6fbaac1672r443,lp6fbaac1672r257],[4,409145448,2394001506,4050453222,3826753373,1357091539,40,800,1387178900,235645728,995079053,1802102845,-204044586,942169194,118308420,262349040,292612888]⟩]
private theorem lp6fbaac1672k21:FQ.allOk 16 lp6fbaac1672c21=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c22:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r356,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r331,lp6fbaac1672r234,lp6fbaac1672r444,lp6fbaac1672r445,lp6fbaac1672r446,lp6fbaac1672r447],[4,262349040,5191183404,4501773280,3268908744,3152885632,3784046908,4918590764,40,800,1387178900,2211951527,4810032100,3518792760,409145448,725870685,292612888,1135016133]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r356,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r331,lp6fbaac1672r234,lp6fbaac1672r448,lp6fbaac1672r449,lp6fbaac1672r450,lp6fbaac1672r447],[4,262349040,5191183404,4501773280,3268908744,3152885632,3784046908,4918590764,40,800,1387178900,3943516506,4810032100,3518792760,1135016133,409145448,292612888,1135016133]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r356,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r329,lp6fbaac1672r330,lp6fbaac1672r331,lp6fbaac1672r234,lp6fbaac1672r444,lp6fbaac1672r451,lp6fbaac1672r452,lp6fbaac1672r447],[4,262349040,5191183404,4501773280,3268908744,3152885632,3784046908,4918590764,40,800,1387178900,4856790589,4810032100,3518792760,409145448,725870685,292612888,1135016133]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r96,lp6fbaac1672r356,lp6fbaac1672r19,lp6fbaac1672r214,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r329,lp6fbaac1672r453,lp6fbaac1672r330,lp6fbaac1672r234,lp6fbaac1672r193,lp6fbaac1672r444,lp6fbaac1672r454,lp6fbaac1672r455,lp6fbaac1672r447],[4,5191183404,4501773280,3268908744,3152885632,3784046908,4918590764,40,800,1387178900,262349040,8747397107,3518792760,151967979,257177469,5072381140,292612888,1135016133]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r359,lp6fbaac1672r360],[12,787047120,3403631568,120,18123011316,50207500648,40733246924,-10669266993,1227436344,877838664,53377899636,600,4161536300,15034073004,12484608900,600,19771000378,23721877668]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r361,lp6fbaac1672r362],[8,524698080,10382364808,36246022632,4161536300,2269087712,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r363,lp6fbaac1672r364],[8,524698080,14619149904,15814585112,2269087712,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r365,lp6fbaac1672r366],[12,787047120,3403631568,120,18123011316,50207500648,40733246924,-10669266993,1227436344,877838664,53377899636,600,4161536300,15034073004,12484608900,600,19771000378,23721877668]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r367,lp6fbaac1672r368],[8,524698080,10382364808,36246022632,4161536300,2269087712,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r369,lp6fbaac1672r370],[8,524698080,14619149904,15814585112,2269087712,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r371,lp6fbaac1672r372],[6,393523560,11860938834,1701815784,60,5107859380,12202427415,10378562756,-2369398788,613718172,438919332,26688949818,300,3563390224,6242304450,300,2082152644,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r331,lp6fbaac1672r334,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r373,lp6fbaac1672r374],[1,65587260,1297795601,4530752829,3594313765,283635964,10,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,8197888689,6148243455]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r375,lp6fbaac1672r376],[3,196761780,299073038,2809317192,850907892,30,3594313765,10782942045,10391201753,-1184699394,306859086,219459666,13344474909,150,3121152225,150,3121152225,4160844053]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r377,lp6fbaac1672r378],[132,8657518320,228806617312,260940654348,37439947248,1320,31023390260,48809709660,212058477412,-28859222391,13501799784,9656225304,587156895996,6600,137330697900,6600,93070203780,77528044282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r379],[30,1967617800,59304694170,8509078920,300,25539296900,66211288462,62291116554,-11844917199,3068590860,2194596660,133444749090,1500,10398302774,17783723264,31211522250,1500,8306964]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r380,lp6fbaac1672r381],[3,196761780,5930469417,850907892,30,2553929690,7661789820,5189281378,-1184699394,306859086,219459666,13344474909,150,1781695112,3121152225,150,1041076322,3121152225]⟩]
private theorem lp6fbaac1672k22:FQ.allOk 17 lp6fbaac1672c22=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c23:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r382,lp6fbaac1672r383],[3,196761780,5930469417,850907892,30,2553929690,7661789820,5189281378,-1184699394,306859086,219459666,13344474909,150,1781695112,3121152225,150,1041076322,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r457,lp6fbaac1672r458,lp6fbaac1672r250],[1,65587260,1976823139,283635964,10,250,510785938,1559498480,-394899798,102286362,73153222,4448158303,50,1274946288,1040384075,50,517287420,1551170013]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r361,lp6fbaac1672r362],[8,524698080,10382364808,36246022632,4161536300,2269087712,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r363,lp6fbaac1672r364],[8,524698080,14619149904,15814585112,2269087712,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r365,lp6fbaac1672r366],[12,787047120,3403631568,120,18123011316,50207500648,40733246924,-10669266993,1227436344,877838664,53377899636,600,4161536300,15034073004,12484608900,600,19771000378,23721877668]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r367,lp6fbaac1672r368],[8,524698080,10382364808,36246022632,4161536300,2269087712,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r369,lp6fbaac1672r370],[8,524698080,14619149904,15814585112,2269087712,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r371,lp6fbaac1672r372],[6,393523560,11860938834,1701815784,60,5107859380,12202427415,10378562756,-2369398788,613718172,438919332,26688949818,300,3563390224,6242304450,300,2082152644,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r331,lp6fbaac1672r334,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r373,lp6fbaac1672r374],[1,65587260,1297795601,4530752829,3594313765,283635964,10,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,8197888689,6148243455]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r375,lp6fbaac1672r376],[3,196761780,299073038,2809317192,850907892,30,3594313765,10782942045,10391201753,-1184699394,306859086,219459666,13344474909,150,3121152225,150,3121152225,4160844053]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r377,lp6fbaac1672r378],[132,8657518320,228806617312,260940654348,37439947248,1320,31023390260,48809709660,212058477412,-28859222391,13501799784,9656225304,587156895996,6600,137330697900,6600,93070203780,77528044282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r379],[30,1967617800,59304694170,8509078920,300,25539296900,66211288462,62291116554,-11844917199,3068590860,2194596660,133444749090,1500,10398302774,17783723264,31211522250,1500,8306964]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r459,lp6fbaac1672r380,lp6fbaac1672r381],[3,196761780,5930469417,850907892,30,2553929690,7661789820,5189281378,-1184699394,306859086,219459666,13344474909,150,1781695112,3121152225,150,1041076322,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r460,lp6fbaac1672r367,lp6fbaac1672r368],[8,524698080,10382364808,36246022632,4161536300,2269087712,80,-4161534300,217125328,2989045071,818290896,585225776,35585266424,400,8323072600,400,24592973820,20492298858]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r334,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r460,lp6fbaac1672r369,lp6fbaac1672r370],[8,524698080,14619149904,15814585112,2269087712,80,-6204678052,4086287504,12475987840,-1608028371,818290896,585225776,35585266424,400,8323072600,400,6204680052,5168720718]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r460,lp6fbaac1672r371,lp6fbaac1672r372],[6,393523560,11860938834,1701815784,60,5107859380,12202427415,10378562756,-2369398788,613718172,438919332,26688949818,300,3563390224,6242304450,300,2082152644,3121152225]⟩]
private theorem lp6fbaac1672k23:FQ.allOk 17 lp6fbaac1672c23=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c24:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r356,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r331,lp6fbaac1672r334,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r460,lp6fbaac1672r373,lp6fbaac1672r374],[1,65587260,1297795601,4530752829,3594313765,283635964,10,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,8197888689,6148243455]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r460,lp6fbaac1672r375,lp6fbaac1672r376],[3,196761780,299073038,2809317192,850907892,30,3594313765,10782942045,10391201753,-1184699394,306859086,219459666,13344474909,150,3121152225,150,3121152225,4160844053]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r242,lp6fbaac1672r460,lp6fbaac1672r377,lp6fbaac1672r378],[132,8657518320,228806617312,260940654348,37439947248,1320,31023390260,48809709660,212058477412,-28859222391,13501799784,9656225304,587156895996,6600,137330697900,6600,93070203780,77528044282]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r348,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r4,lp6fbaac1672r456,lp6fbaac1672r358,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r460,lp6fbaac1672r379],[30,1967617800,59304694170,8509078920,300,25539296900,66211288462,62291116554,-11844917199,3068590860,2194596660,133444749090,1500,10398302774,17783723264,31211522250,1500,8306964]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r334,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r461,lp6fbaac1672r4,lp6fbaac1672r462,lp6fbaac1672r463,lp6fbaac1672r355],[16,1049396160,37410886816,71659699204,4538175424,160,8323076600,-4161538300,8757311256,7018472717,1636581792,1170451552,8323073400,416153830,79493609448,832307660,69993599140,55549953766]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r334,lp6fbaac1672r246,lp6fbaac1672r349,lp6fbaac1672r350,lp6fbaac1672r193,lp6fbaac1672r351,lp6fbaac1672r251,lp6fbaac1672r464,lp6fbaac1672r461,lp6fbaac1672r4,lp6fbaac1672r462,lp6fbaac1672r458],[26,1705268760,116226131439,7374535064,260,13524999475,-15511699630,34996799570,136719429286,-25779081378,2659445412,1901983772,13524994275,30143413311,1551169963,176818928449,3102339926,10347123894]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r236,lp6fbaac1672r398,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r465,lp6fbaac1672r4,lp6fbaac1672r466,lp6fbaac1672r410,lp6fbaac1672r245],[16,1049396160,1636581792,37410886816,71659699204,4538175424,160,8323076600,-4161538300,8757311256,7018472717,1170451552,8323073400,416153830,79493609448,832307660,69993599140,68886814483]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r338,lp6fbaac1672r246,lp6fbaac1672r236,lp6fbaac1672r232,lp6fbaac1672r252,lp6fbaac1672r251,lp6fbaac1672r464,lp6fbaac1672r465,lp6fbaac1672r4,lp6fbaac1672r466,lp6fbaac1672r249],[26,1705268760,2659445412,116226131439,7374535064,260,13524999475,-15511699630,34996799570,136719429286,25779081378,1901983772,13524994275,30143413311,1551169963,176818928449,3102339926,25858824772]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r422,lp6fbaac1672r279],[3,306859086,10669266993,850907892,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r423,lp6fbaac1672r283],[24,2454872688,35684874704,47443755336,6807263136,240,20431437520,48809709660,39940156784,-1574094240,1755677328,6356442927,106755799272,1200,24969217800,1200,12484608900,17681346043]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r284,lp6fbaac1672r424],[6,613718172,11860938834,1701815784,60,5107859380,12202427415,9985039196,-393523560,438919332,2369398788,26688949818,300,3563390224,6242304450,300,4162832108,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r287,lp6fbaac1672r425],[12,1227436344,3403631568,120,18123011316,50207500648,39946199804,-787047120,877838664,10669266993,53377899636,600,4161536300,15034073004,12484608900,600,33608584979,23721877668]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r426,lp6fbaac1672r290],[3,306859086,10669266993,850907892,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r427,lp6fbaac1672r292],[24,2454872688,35684874704,47443755336,6807263136,240,20431437520,48809709660,39940156784,-1574094240,1755677328,6356442927,106755799272,1200,24969217800,1200,12484608900,17681346043]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r295,lp6fbaac1672r428],[12,1227436344,3403631568,120,18123011316,50207500648,39946199804,-787047120,877838664,10669266993,53377899636,600,4161536300,15034073004,12484608900,600,33608584979,23721877668]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r429,lp6fbaac1672r298],[3,306859086,10669266993,850907892,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩]
private theorem lp6fbaac1672k24:FQ.allOk 17 lp6fbaac1672c24=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c25:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r430],[3,306859086,5930469417,850907892,30,2553929690,6621405745,6032903673,-196761780,219459666,1184699394,13344474909,150,1040384075,1781695112,3121152225,150,647904]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r259,lp6fbaac1672r260],[3,306859086,5930469417,850907892,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r299,lp6fbaac1672r431],[3,306859086,5930469417,850907892,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r468,lp6fbaac1672r261,lp6fbaac1672r262],[3,306859086,5930469417,850907892,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r469,lp6fbaac1672r429,lp6fbaac1672r298],[3,306859086,10669266993,850907892,30,974330498,1882608169,2873705289,-196761780,219459666,13344474909,150,1040384075,202095920,3121152225,150,4738797576,6712648662]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r396,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r469,lp6fbaac1672r430],[3,306859086,5930469417,850907892,30,2553929690,6621405745,6032903673,-196761780,219459666,1184699394,13344474909,150,1040384075,1781695112,3121152225,150,647904]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r469,lp6fbaac1672r259,lp6fbaac1672r260],[3,306859086,5930469417,850907892,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r4,lp6fbaac1672r467,lp6fbaac1672r45,lp6fbaac1672r242,lp6fbaac1672r469,lp6fbaac1672r299,lp6fbaac1672r431],[3,306859086,5930469417,850907892,30,2553929690,7661789820,4992519598,-196761780,219459666,1184699394,13344474909,150,1781695112,3121152225,150,2081416054,3121152225]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r251,lp6fbaac1672r465,lp6fbaac1672r4,lp6fbaac1672r470,lp6fbaac1672r418,lp6fbaac1672r270],[24,2454872688,42079384790,65378712504,6807263136,240,12484614900,14036945434,35868528852,39635763512,-1574094240,1755677328,12484610100,624230745,119240414172,1248461490,62879562408,86993431696]⟩,⟨[lp6fbaac1672r211,lp6fbaac1672r212,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r188,lp6fbaac1672r387,lp6fbaac1672r338,lp6fbaac1672r255,lp6fbaac1672r256,lp6fbaac1672r257,lp6fbaac1672r258,lp6fbaac1672r251,lp6fbaac1672r465,lp6fbaac1672r4,lp6fbaac1672r470,lp6fbaac1672r273],[24,2454872688,21119530654,2499150096,6807263136,240,12484614900,34996799570,98748091260,81555471784,-1574094240,1755677328,15719890602,12484610100,624230745,119240414172,1248461490,2085948382]⟩]
private theorem lp6fbaac1672k25:FQ.allOk 17 lp6fbaac1672c25=true:=by decide +kernel
@[reducible] private noncomputable def lp6fbaac1672c26:List FQ.C:=[⟨[lp6fbaac1672r211,lp6fbaac1672r183,lp6fbaac1672r213,lp6fbaac1672r2,lp6fbaac1672r185,lp6fbaac1672r192,lp6fbaac1672r471,lp6fbaac1672r472,lp6fbaac1672r473,lp6fbaac1672r474,lp6fbaac1672r334,lp6fbaac1672r475,lp6fbaac1672r193,lp6fbaac1672r476,lp6fbaac1672r4,lp6fbaac1672r477,lp6fbaac1672r242,lp6fbaac1672r478,lp6fbaac1672r357],[1,65587260,1297795601,4530752829,283635964,10,3594313765,3594313765,8197888689,6121102789,-3594313515,-394899798,102286362,73153222,4448158303,50,1040384075,50,6148243455]⟩]
private theorem lp6fbaac1672k26:FQ.allOk 18 lp6fbaac1672c26=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x478gen71s0r19 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp6fbaac1672k8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz un ut ue erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp6fbaac1672k9 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp6fbaac1672k9 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp6fbaac1672k9 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp6fbaac1672k9 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz ut uk hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv uk hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg z0x0 z0x1 d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (172) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg z0x0 z0x1 d0x0 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d2x0 d3x0
      ·rcases step53 k (122) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact False.elim (FQ.f9 lp6fbaac1672k6 0 h.q.hv.1 h.q.ha h.b0 h.so hg z0x0 d0x0 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d3x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut av cm hg z0x0 z0x1 d0x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 5 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 cm hg z0x0 z0x1 d0x0 d3x0 d6x0 d6x1 d6x5
        ·rcases step53 k (129) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact False.elim (FQ.f9 lp6fbaac1672k6 1 h.q.hv.1 h.q.ha h.b0 h.so hg z0x0 d0x0 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d5x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (18) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut av cm hg z0x0 z0x1 d0x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 cm hg z0x0 z0x1 d0x0 d5x0 d8x0 d8x1 d8x5
          ·rcases splitGap53 h.q.hp (by decide) (166) with d8x0|d8x0
           ·exact False.elim (FQ.f10 lp6fbaac1672k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d7x0 d8x0)
           ·rcases splitMultiple53 h.hd (by decide) (19) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d8x0 d9x0
            ·rcases splitMultiple53 hwke (by decide) (215) with d10x0|d10x0
             ·exact False.elim (FQ.f10 lp6fbaac1672k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d9x0 d10x0)
             ·rcases splitMultiple53 h.hd (by decide) (20) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d10x0 d11x0
              ·rcases splitGap53 h.q.hp (by decide) (184) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (21) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 12 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d12x0 d13x0
                ·rcases step53 k (158) with d14x0|d14x0
                 ·rcases step53 i (0) with d15x0|d15x0
                  ·exact False.elim (FQ.f9 lp6fbaac1672k6 2 h.q.hv.1 h.q.ha h.b0 h.so hg z0x0 d0x0 d13x0 d14x0 d15x0)
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d13x0 d15x0
                 ·rcases splitMultiple53 h.hd (by decide) (22) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 14 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d14x0 d15x0
                  ·rcases step53 k (165) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (23) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut av cm hg z0x0 z0x1 d0x0 d16x0 d17x0 d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 cm hg z0x0 z0x1 d0x0 d15x0 d18x0 d18x1 d18x5
                    ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                     ·exact False.elim (FQ.f10 lp6fbaac1672k7 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d17x0 d18x0)
                     ·rcases splitMultiple53 h.hd (by decide) (24) with d19x0|d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d18x0 d19x0
                      ·rcases splitMultiple53 hwke (by decide) (269) with d20x0|d20x0
                       ·exact False.elim (FQ.f10 lp6fbaac1672k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d19x0 d20x0)
                       ·rcases splitMultiple53 h.hd (by decide) (25) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d20x0 d21x0
                        ·rcases splitGap53 h.q.hp (by decide) (228) with d22x0|d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d21x0 d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (26) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d22x0 d23x0
                          ·rcases step53 k (194) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d23x0 d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (27) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 7 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d24x0 d25x0
                            ·rcases step53 k (201) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d25x0 d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (28) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d26x0 d27x0
                              ·rcases splitGap53 h.q.hp (by decide) (254) with d28x0|d28x0
                               ·exact False.elim (FQ.f10 lp6fbaac1672k7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d27x0 d28x0)
                               ·rcases splitMultiple53 h.hd (by decide) (29) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d28x0 d29x0
                                ·rcases splitMultiple53 hwke (by decide) (323) with d30x0|d30x0
                                 ·exact False.elim (FQ.f10 lp6fbaac1672k7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d0x0 d29x0 d30x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d30x0 d31x0
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d31x0 d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with d33x0|d33x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av cm z0x0 z0x1 d0x0 d32x0 d33x0
                                    ·rcases step53 k (230) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d33x0 d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with d35x0|d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k12 15 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d34x0 d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg z0x0 z0x1 d0x0 d35x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av cm hmin z0x0 z0x1 d0x0 d1x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f4 lp6fbaac1672k2 0 hmin z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv cm hmin gr her z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 3 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 4 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz ut uv cm hmin gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz un ut ue hmin ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av cm hmin hk hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv ue cm hmin hk rv lmu g0x0 y d0x0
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
   ·exact False.elim (FQ.f9 lp6fbaac1672k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lp6fbaac1672k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pole.1 hmin hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hmin hg high.eq wax0 wax1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hmin hg la high.eq wax0 wax1 wax3
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 htri (by decide) (11) with d1x0|d1x0
     ·exact False.elim (FQ.f10 lp6fbaac1672k7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg high.eq wax0 d1x0)
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases splitMultiple53 hgap (by decide) (38) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin hg ie high.eq wax0 wax2 d0x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
        ·exact False.elim (FQ.f10 lp6fbaac1672k7 7 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 hg la high.eq wax0 wax2 d0x0 d2x0 d4x0
      ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases splitMultiple53 hkpe (by decide) (44) with d4x0|d4x0
        ·exact False.elim (FQ.f10 lp6fbaac1672k7 8 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d2x0 d3x0 d4x0)
        ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pole.1 hg high.eq wax0 wax2 d0x0 d2x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hmin hg high.eq wax0 wax2 d0x1 d0x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k13 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz av hmin lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lp6fbaac1672k0 0 d0x0 d3x0)
       ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 0 ζ h.q.hc h.q.hi h.bi h.cz av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1682) with d7x0|d7x0
           ·rcases step53 w (341) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp6fbaac1672k26 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz yn ya hmin hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d8x0 d9x0
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·exact False.elim (FQ.f6 lp6fbaac1672k3 0 high.eq g0x0 d4x0 d10x0 d11x0)
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·exact False.elim (FQ.f7 lp6fbaac1672k4 0 high.eq g0x0 wax0 d4x0 d5x0 d12x0 d13x0)
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lp6fbaac1672k4 1 h.q.he.2 high.eq wax0 d12x0 d13x0 d14x0)
                  ·rcases step53 k (253) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 4 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d7x0 d14x0 d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d15x0 d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (67) with d17x0|d17x0
                     ·exact False.elim (FQ.f7 lp6fbaac1672k4 2 high.eq g0x0 wax0 d4x0 d5x0 d16x0 d17x0)
                     ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d17x0 d18x0
                      ·rcases splitMultiple53 hrp (by decide) (-57) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                        ·exact False.elim (FQ.f7 lp6fbaac1672k4 3 high.eq g0x0 wax0 d4x0 d5x0 d19x0 d20x0)
                        ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lp6fbaac1672k4 4 h.q.he.2 high.eq wax0 d19x0 d20x0 d21x0)
                         ·rcases step53 k (293) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 7 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d7x0 d21x0 d22x0
                          ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d22x0 d23x0
                           ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                            ·exact False.elim (FQ.f7 lp6fbaac1672k4 5 high.eq g0x0 wax0 d4x0 d5x0 d23x0 d24x0)
                            ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d24x0 d25x0
                             ·rcases splitMultiple53 hgap (by decide) (64) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 10 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d25x0 d26x0
                              ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                               ·exact False.elim (FQ.f7 lp6fbaac1672k4 6 high.eq g0x0 wax0 d4x0 d5x0 d26x0 d27x0)
                               ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                                ·exact False.elim (FQ.f6 lp6fbaac1672k3 1 h.q.he.2 wax0 d26x0 d27x0 d28x0)
                                ·rcases step53 w (533) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d28x0 d29x0
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with d30x0|d30x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d29x0 d30x0
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with d31x0|d31x0
                                   ·exact False.elim (FQ.f7 lp6fbaac1672k4 7 high.eq g0x0 wax0 d4x0 d5x0 d30x0 d31x0)
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d7x0 d31x0 d32x0
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with d33x0|d33x0
                                     ·exact False.elim (FQ.f7 lp6fbaac1672k4 8 high.eq g0x0 wax0 d4x0 d5x0 d32x0 d33x0)
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 14 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d7x0 d33x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k22 15 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d18x0 d19x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 0 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 1 ζ h.q.hc h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d7x0 d9x0 d10x0
           ·rcases step53 w (341) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hmin hg high.eq wax0 wax1 wax2 d1x0 d2x0 d6x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d8x0 d9x0
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·exact False.elim (FQ.f6 lp6fbaac1672k3 0 high.eq g0x0 d4x0 d10x0 d11x0)
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·exact False.elim (FQ.f7 lp6fbaac1672k4 0 high.eq g0x0 wax0 d4x0 d5x0 d12x0 d13x0)
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lp6fbaac1672k4 1 h.q.he.2 high.eq wax0 d12x0 d13x0 d14x0)
                  ·rcases step53 p (2002) with d15x0|d15x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 3 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d14x0 d16x0
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d16x0 d17x0
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lp6fbaac1672k4 2 high.eq g0x0 wax0 d4x0 d5x0 d17x0 d18x0)
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d18x0 d19x0
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lp6fbaac1672k4 3 high.eq g0x0 wax0 d4x0 d5x0 d20x0 d21x0)
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·exact False.elim (FQ.f7 lp6fbaac1672k4 4 h.q.he.2 high.eq wax0 d20x0 d21x0 d22x0)
                          ·rcases step53 k (293) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 4 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d15x0 d22x0 d23x0
                           ·rcases splitMultiple53 h.hd (by decide) (22) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d23x0 d24x0
                            ·rcases splitMultiple53 hkpe (by decide) (77) with d25x0|d25x0
                             ·exact False.elim (FQ.f7 lp6fbaac1672k4 5 high.eq g0x0 wax0 d4x0 d5x0 d24x0 d25x0)
                             ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d25x0 d26x0
                              ·rcases splitMultiple53 hgap (by decide) (64) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 7 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d15x0 d26x0 d27x0
                               ·rcases splitMultiple53 hkpe (by decide) (81) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lp6fbaac1672k4 6 high.eq g0x0 wax0 d4x0 d5x0 d27x0 d28x0)
                                ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                                 ·exact False.elim (FQ.f6 lp6fbaac1672k3 1 h.q.he.2 wax0 d27x0 d28x0 d29x0)
                                 ·rcases step53 w (533) with d30x0|d30x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d29x0 d30x0
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d30x0 d31x0
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with d32x0|d32x0
                                    ·exact False.elim (FQ.f7 lp6fbaac1672k4 7 high.eq g0x0 wax0 d4x0 d5x0 d31x0 d32x0)
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with d33x0|d33x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d15x0 d32x0 d33x0
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with d34x0|d34x0
                                      ·exact False.elim (FQ.f7 lp6fbaac1672k4 8 high.eq g0x0 wax0 d4x0 d5x0 d33x0 d34x0)
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 11 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d15x0 d34x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 12 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d15x0 d19x0 d20x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 3 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d14x0 d16x0
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d16x0 d17x0
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lp6fbaac1672k4 2 high.eq g0x0 wax0 d4x0 d5x0 d17x0 d18x0)
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d18x0 d19x0
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lp6fbaac1672k4 3 high.eq g0x0 wax0 d4x0 d5x0 d20x0 d21x0)
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·exact False.elim (FQ.f7 lp6fbaac1672k4 4 h.q.he.2 high.eq wax0 d20x0 d21x0 d22x0)
                          ·rcases step53 p (2322) with d23x0|d23x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 6 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d22x0 d24x0
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d24x0 d25x0
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·exact False.elim (FQ.f7 lp6fbaac1672k4 5 high.eq g0x0 wax0 d4x0 d5x0 d25x0 d26x0)
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d26x0 d27x0
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k23 15 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d5x0 d6x0 d23x0 d27x0 d28x0
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·exact False.elim (FQ.f7 lp6fbaac1672k4 6 high.eq g0x0 wax0 d4x0 d5x0 d28x0 d29x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·exact False.elim (FQ.f6 lp6fbaac1672k3 1 h.q.he.2 wax0 d28x0 d29x0 d30x0)
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d30x0 d31x0
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d31x0 d32x0
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·exact False.elim (FQ.f7 lp6fbaac1672k4 7 high.eq g0x0 wax0 d4x0 d5x0 d32x0 d33x0)
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x1 d6x0 d23x0 d33x0 d34x0
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·exact False.elim (FQ.f7 lp6fbaac1672k4 8 high.eq g0x0 wax0 d4x0 d5x0 d34x0 d35x0)
                                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 3 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x1 d4x0 d5x0 d6x0 d23x0 d35x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 6 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d22x0 d24x0
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d24x0 d25x0
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·exact False.elim (FQ.f7 lp6fbaac1672k4 5 high.eq g0x0 wax0 d4x0 d5x0 d25x0 d26x0)
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d26x0 d27x0
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 9 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d27x0 d28x0
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·exact False.elim (FQ.f7 lp6fbaac1672k4 6 high.eq g0x0 wax0 d4x0 d5x0 d28x0 d29x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·exact False.elim (FQ.f6 lp6fbaac1672k3 1 h.q.he.2 wax0 d28x0 d29x0 d30x0)
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 wax1 wax2 d1x0 d2x0 d6x0 d30x0 d31x0
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d31x0 d32x0
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·exact False.elim (FQ.f7 lp6fbaac1672k4 7 high.eq g0x0 wax0 d4x0 d5x0 d32x0 d33x0)
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d6x0 d33x0 d34x0
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·exact False.elim (FQ.f7 lp6fbaac1672k4 8 high.eq g0x0 wax0 d4x0 d5x0 d34x0 d35x0)
                                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 13 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d35x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 14 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d19x0 d20x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k14 15 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 8 ζ h.q.hc h.q.hi h.bi h.cz high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0 d9x0 d10x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 0 ζ h.q.hc h.q.hi h.bi h.cz um hmin high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz av hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0 d4x0
     ·exact False.elim (FQ.f1 lp6fbaac1672k0 0 d0x0 d1x4)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 2 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz ut hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 3 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (828) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp6fbaac1672k6 5 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d4x0)
        ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 5 ζ h.q.hc h.q.he.2 h.bi h.cz ut high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d3x0 d5x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact False.elim (FQ.f3 lp6fbaac1672k1 0 h.q.hi d0x1 d1x0 d4x0)
        ·rcases step53 w (341) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hmin hg high.eq wax0 wax1 wax2 d0x0 d1x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d5x0 d6x0
          ·rcases splitMultiple53 hrp (by decide) (-46) with d7x0|d7x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
            ·exact False.elim (FQ.f6 lp6fbaac1672k3 0 high.eq g0x0 d2x0 d7x0 d8x0)
            ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
              ·exact False.elim (FQ.f7 lp6fbaac1672k4 0 high.eq g0x0 wax0 d2x0 d4x0 d9x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp6fbaac1672k4 1 h.q.he.2 high.eq wax0 d9x0 d10x0 d11x0)
               ·rcases step53 k (253) with d12x0|d12x0
                ·exact False.elim (FQ.f9 lp6fbaac1672k6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d11x0 d12x0)
                ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d12x0 d13x0
                 ·rcases splitMultiple53 hkpe (by decide) (67) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lp6fbaac1672k4 2 high.eq g0x0 wax0 d2x0 d4x0 d13x0 d14x0)
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d14x0 d15x0
                   ·rcases splitMultiple53 hrp (by decide) (-57) with d16x0|d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (71) with d17x0|d17x0
                     ·exact False.elim (FQ.f7 lp6fbaac1672k4 3 high.eq g0x0 wax0 d2x0 d4x0 d16x0 d17x0)
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lp6fbaac1672k4 4 h.q.he.2 high.eq wax0 d16x0 d17x0 d18x0)
                      ·rcases step53 k (293) with d19x0|d19x0
                       ·exact False.elim (FQ.f9 lp6fbaac1672k6 7 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d18x0 d19x0)
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d19x0 d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (77) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lp6fbaac1672k4 5 high.eq g0x0 wax0 d2x0 d4x0 d20x0 d21x0)
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d21x0 d22x0
                          ·rcases splitMultiple53 hgap (by decide) (64) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 11 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d22x0 d23x0
                           ·rcases splitMultiple53 hkpe (by decide) (81) with d24x0|d24x0
                            ·exact False.elim (FQ.f7 lp6fbaac1672k4 6 high.eq g0x0 wax0 d2x0 d4x0 d23x0 d24x0)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                             ·exact False.elim (FQ.f6 lp6fbaac1672k3 1 h.q.he.2 wax0 d23x0 d24x0 d25x0)
                             ·rcases step53 w (533) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d25x0 d26x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d26x0 d27x0
                               ·rcases splitMultiple53 hkpe (by decide) (87) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lp6fbaac1672k4 7 high.eq g0x0 wax0 d2x0 d4x0 d27x0 d28x0)
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d28x0 d29x0
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with d30x0|d30x0
                                  ·exact False.elim (FQ.f7 lp6fbaac1672k4 8 high.eq g0x0 wax0 d2x0 d4x0 d29x0 d30x0)
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k15 15 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d4x0 d30x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 0 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d15x0 d16x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 1 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 9 ζ h.q.hc h.q.hi h.bi h.cz ut high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d6x0 d7x0
      ·exact False.elim (FQ.f7 lp6fbaac1672k4 9 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0)
     ·exact False.elim (FQ.f6 lp6fbaac1672k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 2 ζ h.q.hc h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 2 ζ h.q.hc h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz av hmin lm high.w5 g0x0 wax0 y7 d0x0 d1x0 d2x0
       ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
        ·exact False.elim (FQ.f1 lp6fbaac1672k0 0 d0x0 d3x0)
        ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz av hmin lm high.eq high.w2 g0x0 wax0 y7 d1x0 d2x0 d5x0
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 w (341) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz hmin hg high.eq wax0 y7 d1x0 d2x0 d6x0 d7x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x0 d7x0 d8x0
             ·rcases splitMultiple53 hkpe (by decide) (74) with d9x0|d9x0
              ·exact False.elim (FQ.f7 lp6fbaac1672k4 10 high.eq g0x0 wax0 d4x0 d5x0 d8x0 d9x0)
              ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz high.eq high.w5 g0x0 wax0 y7 d1x0 d2x0 d6x0 d9x0 d10x0
               ·rcases splitMultiple53 hrp (by decide) (-49) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
                 ·exact False.elim (FQ.f6 lp6fbaac1672k3 3 high.eq g0x0 d4x0 d11x0 d12x0)
                 ·rcases step53 w (405) with d13x0|d13x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz hg high.eq wax0 y7 d1x0 d2x0 d6x0 d12x0 d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x0 d13x0 d14x0
                   ·rcases splitMultiple53 hrp (by decide) (-54) with d15x0|d15x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                     ·exact False.elim (FQ.f6 lp6fbaac1672k3 4 high.eq g0x0 d4x0 d15x0 d16x0)
                     ·rcases splitMultiple53 hkpe (by decide) (91) with d17x0|d17x0
                      ·exact False.elim (FQ.f7 lp6fbaac1672k4 11 high.eq g0x0 wax0 d4x0 d5x0 d16x0 d17x0)
                      ·rcases splitMultiple53 hgap (by decide) (56) with d18x0|d18x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d6x0 d17x0 d18x0
                       ·rcases splitMultiple53 h.hd (by decide) (21) with d19x0|d19x0
                        ·exact False.elim (FQ.f6 lp6fbaac1672k3 5 high.eq g0x0 d4x0 d18x0 d19x0)
                        ·rcases step53 k (381) with d20x0|d20x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 11 ζ h.q.hc h.q.hL h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d4x0 d5x0 d6x0 d19x0 d20x0
                         ·rcases splitMultiple53 h.hd (by decide) (22) with d21x0|d21x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 eq7 y7 d1x0 d2x0 d6x0 d20x0 d21x0
                          ·rcases splitMultiple53 hkpe (by decide) (100) with d22x0|d22x0
                           ·exact False.elim (FQ.f7 lp6fbaac1672k4 12 high.eq g0x0 wax0 d4x0 d5x0 d21x0 d22x0)
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d23x0|d23x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 y7 d1x0 d2x0 d6x0 d22x0 d23x0
                            ·rcases splitMultiple53 hgap (by decide) (64) with d24x0|d24x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d23x0 d24x0
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                              ·exact False.elim (FQ.f6 lp6fbaac1672k3 6 high.eq g0x0 d4x0 d24x0 d25x0)
                              ·rcases step53 k (433) with d26x0|d26x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k16 15 ζ h.q.hc h.q.hL h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d4x0 d5x0 d6x0 d25x0 d26x0
                               ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz high.eq g0x0 eq7 y7 d1x0 d2x0 d6x0 d26x0 d27x0
                                ·rcases splitMultiple53 hkpe (by decide) (113) with d28x0|d28x0
                                 ·exact False.elim (FQ.f7 lp6fbaac1672k4 13 high.eq g0x0 wax0 d4x0 d5x0 d27x0 d28x0)
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.w5 g0x0 wax0 y7 d1x0 d2x0 d6x0 d28x0 d29x0
                                  ·rcases splitMultiple53 hgap (by decide) (72) with d30x0|d30x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d29x0 d30x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d4x0 d5x0 d6x0 d30x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz high.w5 g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz um hmin high.eq high.w5 g0x0 wax0 y7 d1x0 d2x0 d5x0 d6x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz av hmin high.eq high.w2 g0x0 wax0 y7 d2x0 d4x0
      ·exact False.elim (FQ.f1 lp6fbaac1672k0 0 d0x0 d1x4)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 e (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz ut hmin high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 8 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.bi h.cz ut hmin high.eq g0x0 wax0 y7 d0x0 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 cm hmin high.eq high.w2 g0x0 wax0 y7 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
       ·rcases step53 p (2108) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·exact False.elim (FQ.f9 lp6fbaac1672k6 8 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d4x0)
         ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 7 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d3x0 d5x0
        ·rcases step53 e (0) with d4x0|d4x0
         ·exact False.elim (FQ.f3 lp6fbaac1672k1 0 h.q.hi d0x1 d1x0 d4x0)
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact False.elim (FQ.f9 lp6fbaac1672k6 8 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d5x0)
          ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d1x0 d5x0 d6x0
           ·rcases splitMultiple53 hkpe (by decide) (74) with d7x0|d7x0
            ·exact False.elim (FQ.f7 lp6fbaac1672k4 10 high.eq g0x0 wax0 d2x0 d4x0 d6x0 d7x0)
            ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut high.eq high.w5 g0x0 wax0 y7 d0x0 d1x0 d7x0 d8x0
             ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d10x0|d10x0
               ·exact False.elim (FQ.f6 lp6fbaac1672k3 3 high.eq g0x0 d2x0 d9x0 d10x0)
               ·rcases step53 w (405) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 y7 d0x0 d1x0 d10x0 d11x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d11x0 d12x0
                 ·rcases splitMultiple53 hrp (by decide) (-54) with d13x0|d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d14x0|d14x0
                   ·exact False.elim (FQ.f6 lp6fbaac1672k3 4 high.eq g0x0 d2x0 d13x0 d14x0)
                   ·rcases splitMultiple53 hkpe (by decide) (91) with d15x0|d15x0
                    ·exact False.elim (FQ.f7 lp6fbaac1672k4 11 high.eq g0x0 wax0 d2x0 d4x0 d14x0 d15x0)
                    ·rcases splitMultiple53 hgap (by decide) (56) with d16x0|d16x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d4x0 d14x0 d16x0
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                      ·exact False.elim (FQ.f6 lp6fbaac1672k3 5 high.eq g0x0 d2x0 d16x0 d17x0)
                      ·rcases step53 k (381) with d18x0|d18x0
                       ·exact False.elim (FQ.f9 lp6fbaac1672k6 9 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d17x0 d18x0)
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k17 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d1x0 d18x0 d19x0
                        ·rcases splitMultiple53 hkpe (by decide) (100) with d20x0|d20x0
                         ·exact False.elim (FQ.f7 lp6fbaac1672k4 12 high.eq g0x0 wax0 d2x0 d4x0 d19x0 d20x0)
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 y7 d0x0 d1x0 d20x0 d21x0
                          ·rcases splitMultiple53 hgap (by decide) (64) with d22x0|d22x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d4x0 d21x0 d22x0
                           ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                            ·exact False.elim (FQ.f6 lp6fbaac1672k3 6 high.eq g0x0 d2x0 d22x0 d23x0)
                            ·rcases step53 k (433) with d24x0|d24x0
                             ·exact False.elim (FQ.f9 lp6fbaac1672k6 10 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d23x0 d24x0)
                             ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d1x0 d24x0 d25x0
                              ·rcases splitMultiple53 hkpe (by decide) (113) with d26x0|d26x0
                               ·exact False.elim (FQ.f7 lp6fbaac1672k4 13 high.eq g0x0 wax0 d2x0 d4x0 d25x0 d26x0)
                               ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 y7 d0x0 d1x0 d26x0 d27x0
                                ·rcases splitMultiple53 hgap (by decide) (72) with d28x0|d28x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d4x0 d27x0 d28x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d2x0 d4x0 d28x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 11 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut high.w5 g0x0 wax0 y7 d0x0 d1x0 d4x0 d12x0 d13x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d4x0 d8x0 d9x0
       ·exact False.elim (FQ.f7 lp6fbaac1672k4 9 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0)
      ·exact False.elim (FQ.f6 lp6fbaac1672k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hmin la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hmin la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 11 ζ h.q.hL h.q.hi h.bi h.cz av hmin lm high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d2x0 d3x0
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exact False.elim (FQ.f1 lp6fbaac1672k0 0 d1x0 d4x0)
       ·rcases step53 r (341) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 12 ζ h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz un av hmin lm high.w2 g0x0 g0x1 y d0x0 d3x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 14 ζ h.q.hL h.q.hi h.bi h.cz um hmin lm high.eq high.w5 g0x0 g0x1 y d0x0 d2x0 d3x0 d7x2
         ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k18 15 ζ h.q.hL h.q.hi h.bi h.cz av lm high.eq high.w2 g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d8x0
           ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
            ·rcases step53 k (385) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 0 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 1 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d10x0 d11x0
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 2 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
                ·exact False.elim (FQ.f6 lp6fbaac1672k3 7 high.eq g0x0 d7x0 d12x0 d13x0)
                ·rcases splitMultiple53 hgap (by decide) (101) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 3 ζ h.q.hL h.q.hi h.bi h.cz high.eq high.w5 g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                  ·exact False.elim (FQ.f6 lp6fbaac1672k3 8 high.eq g0x0 d7x0 d14x0 d15x0)
                  ·rcases step53 p (1042) with d16x0|d16x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 4 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d15x0 d17x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 8 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d17x0 d18x0
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·exact False.elim (FQ.f7 lp6fbaac1672k4 14 high.eq g0x0 d0x0 d7x0 d8x0 d18x0 d19x0)
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d9x0 d16x0 d19x0 d20x0
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 10 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d20x0 d21x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·exact False.elim (FQ.f6 lp6fbaac1672k3 9 high.eq g0x0 d7x0 d21x0 d22x0)
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 11 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d22x0 d23x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 12 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d23x0 d24x0
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·exact False.elim (FQ.f7 lp6fbaac1672k4 15 high.eq g0x0 d0x0 d7x0 d8x0 d24x0 d25x0)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d9x0 d16x0 d25x0 d26x0
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·exact False.elim (FQ.f6 lp6fbaac1672k3 10 high.eq g0x0 d7x0 d27x0 d28x0)
                               ·rcases step53 k (589) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 14 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d28x0 d29x0
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k24 15 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d29x0 d30x0
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with d32x0|d32x0
                                   ·exact False.elim (FQ.f6 lp6fbaac1672k3 11 high.eq g0x0 d7x0 d31x0 d32x0)
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with d33x0|d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with d34x0|d34x0
                                     ·exact False.elim (FQ.f6 lp6fbaac1672k3 12 high.eq g0x0 d7x0 d33x0 d34x0)
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 0 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d16x0 d34x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 1 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d32x0 d33x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 2 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d30x0 d31x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 3 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d16x0 d26x0 d27x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 4 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d15x0 d17x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 5 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d17x0 d18x0
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·exact False.elim (FQ.f7 lp6fbaac1672k4 14 high.eq g0x0 d0x0 d7x0 d8x0 d18x0 d19x0)
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 6 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d9x0 d19x0 d20x0
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 7 ζ h.q.hL h.q.hi h.bi h.cz high.eq high.w5 g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d20x0 d21x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·exact False.elim (FQ.f6 lp6fbaac1672k3 9 high.eq g0x0 d7x0 d21x0 d22x0)
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 8 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d22x0 d23x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 9 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d23x0 d24x0
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·exact False.elim (FQ.f7 lp6fbaac1672k4 15 high.eq g0x0 d0x0 d7x0 d8x0 d24x0 d25x0)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 10 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d9x0 d25x0 d26x0
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·exact False.elim (FQ.f6 lp6fbaac1672k3 10 high.eq g0x0 d7x0 d27x0 d28x0)
                               ·rcases step53 p (1362) with d29x0|d29x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 11 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d28x0 d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 4 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d4x1 d7x0 d8x0 d9x0 d29x0 d30x0 d31x0
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·exact False.elim (FQ.f6 lp6fbaac1672k3 11 high.eq g0x0 d7x0 d32x0 d33x0)
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·exact False.elim (FQ.f6 lp6fbaac1672k3 12 high.eq g0x0 d7x0 d34x0 d35x0)
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 5 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d7x0 d8x0 d9x0 d29x0 d35x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 6 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d29x0 d33x0 d34x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 7 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d4x1 d8x0 d9x0 d29x0 d31x0 d32x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 11 ζ h.q.hL h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d28x0 d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 12 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d2x0 d3x0 d7x0 d8x0 d9x0 d30x0 d31x0
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·exact False.elim (FQ.f6 lp6fbaac1672k3 11 high.eq g0x0 d7x0 d32x0 d33x0)
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·exact False.elim (FQ.f6 lp6fbaac1672k3 12 high.eq g0x0 d7x0 d34x0 d35x0)
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 13 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d7x0 d8x0 d9x0 d35x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 12 ζ h.q.hL h.q.hi h.bi h.cz high.w5 g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d33x0 d34x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 14 ζ h.q.hL h.q.hi h.bi h.cz lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d31x0 d32x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 13 ζ h.q.hL h.q.hi h.bi h.cz high.w5 g0x0 g0x1 y d0x0 d2x0 d3x0 d8x0 d9x0 d26x0 d27x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k19 15 ζ h.q.hL h.q.hi h.bi h.cz um high.eq high.w5 g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d8x0 d9x2
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 0 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz av lm high.eq g0x0 g0x1 y d0x0 d2x0 d3x0 d6x0 d7x0
     ·exact False.elim (FQ.f1 lp6fbaac1672k0 0 d1x0 d2x4)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with d3x0|d3x0
      ·rcases splitMultiple53 hkpe (by decide) (91) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 1 ζ h.q.hL h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d3x0 d4x0
       ·rcases splitMultiple53 hrp (by decide) (-87) with d5x0|d5x0
        ·rcases splitMultiple53 hkpe (by decide) (92) with d6x0|d6x0
         ·exact False.elim (FQ.f9 lp6fbaac1672k6 11 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d0x0 d1x1 d5x0 d6x0)
         ·rcases splitMultiple53 hrp (by decide) (-88) with d7x0|d7x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
           ·exact False.elim (FQ.f7 lp6fbaac1672k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d7x0 d8x0)
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 2 ζ h.q.hL h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 3 ζ h.q.hL h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d2x0 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 4 ζ h.q.hL h.q.hi h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 5 ζ h.q.hL h.q.hi h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 6 ζ h.q.hL h.q.hi h.bi h.cz ut hmin high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 g0x1 y d0x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (341) with d3x0|d3x0
      ·exact False.elim (FQ.f7 lp6fbaac1672k5 1 h.q.he.2 h.q.ha hmin lm g0x0 d1x1 d2x0 d3x0)
      ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitMultiple53 hgre (by decide) (1) with d5x0|d5x0
        ·rcases step53 p (428) with d6x0|d6x0
         ·rcases step53 k (385) with d7x0|d7x0
          ·exact False.elim (FQ.f9 lp6fbaac1672k6 12 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d4x0 d7x0)
          ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d1x3 d2x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp6fbaac1672k25 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d6x0 d8x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact False.elim (FQ.f3 lp6fbaac1672k1 0 h.q.hi d1x1 d2x0 d7x0)
          ·rcases step53 k (385) with d8x0|d8x0
           ·exact False.elim (FQ.f9 lp6fbaac1672k6 12 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d4x0 d8x0)
           ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 9 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 10 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
              ·exact False.elim (FQ.f6 lp6fbaac1672k3 7 high.eq g0x0 d5x0 d10x0 d11x0)
              ·rcases splitMultiple53 hgap (by decide) (101) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 11 ζ h.q.hL h.q.hi h.bi h.cz ut high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                ·exact False.elim (FQ.f6 lp6fbaac1672k3 8 high.eq g0x0 d5x0 d12x0 d13x0)
                ·rcases step53 k (453) with d14x0|d14x0
                 ·exact False.elim (FQ.f9 lp6fbaac1672k6 13 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d13x0 d14x0)
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 12 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d14x0 d15x0
                  ·rcases splitMultiple53 hkpe (by decide) (119) with d16x0|d16x0
                   ·exact False.elim (FQ.f7 lp6fbaac1672k4 14 high.eq g0x0 d0x0 d5x0 d7x0 d15x0 d16x0)
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d16x0 d17x0
                    ·rcases splitMultiple53 hgap (by decide) (117) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 14 ζ h.q.hL h.q.hi h.bi h.cz ut high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                      ·exact False.elim (FQ.f6 lp6fbaac1672k3 9 high.eq g0x0 d5x0 d18x0 d19x0)
                      ·rcases step53 k (521) with d20x0|d20x0
                       ·exact False.elim (FQ.f9 lp6fbaac1672k6 14 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d19x0 d20x0)
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k20 15 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d20x0 d21x0
                        ·rcases splitMultiple53 hkpe (by decide) (136) with d22x0|d22x0
                         ·exact False.elim (FQ.f7 lp6fbaac1672k4 15 high.eq g0x0 d0x0 d5x0 d7x0 d21x0 d22x0)
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 0 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d22x0 d23x0
                          ·rcases splitMultiple53 hrp (by decide) (-134) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                            ·exact False.elim (FQ.f6 lp6fbaac1672k3 10 high.eq g0x0 d5x0 d24x0 d25x0)
                            ·rcases step53 k (589) with d26x0|d26x0
                             ·exact False.elim (FQ.f9 lp6fbaac1672k6 15 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d25x0 d26x0)
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 1 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d5x0 d7x0 d26x0 d27x0
                              ·rcases splitMultiple53 hrp (by decide) (-145) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                                ·exact False.elim (FQ.f6 lp6fbaac1672k3 11 high.eq g0x0 d5x0 d28x0 d29x0)
                                ·rcases splitMultiple53 hrp (by decide) (-150) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with d31x0|d31x0
                                  ·exact False.elim (FQ.f6 lp6fbaac1672k3 12 high.eq g0x0 d5x0 d30x0 d31x0)
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 2 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d5x0 d7x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 14 ζ h.q.hL h.q.hi h.bi h.cz ut high.w5 g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d29x0 d30x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 3 ζ h.q.hL h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d27x0 d28x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp6fbaac1672k10 15 ζ h.q.hL h.q.hi h.bi h.cz ut high.w5 g0x0 g0x1 y d0x0 d1x0 d2x0 d7x0 d23x0 d24x0
        ·exact False.elim (FQ.f7 lp6fbaac1672k4 9 h.q.he.2 h.q.ha lm high.eq high.w2 d1x1 d5x0)
     ·exact False.elim (FQ.f6 lp6fbaac1672k3 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 4 ζ h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 4 ζ h.q.hL h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av cm hmin la high.eq g0x0 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 6 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 cm hmin lm la high.eq g0x0 y d0x0 d0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um cm hmin high.eq g0x0 y d0x0 d0x1 d2x1 d2x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 8 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 cm hmin high.eq high.w2 g0x0 y d0x0 d0x1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av cm hmin lm high.eq high.w2 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp6fbaac1672k21 10 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x478gen71s0r19

section ProofsLocalPay72PriceProofG25663x474taltr5
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpf2fb06bcb7r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpf2fb06bcb7r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpf2fb06bcb7r2:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpf2fb06bcb7r3:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpf2fb06bcb7r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpf2fb06bcb7r5:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpf2fb06bcb7r6:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpf2fb06bcb7r7:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpf2fb06bcb7r8:FQ.R:=.le (.mul (2) (.add (.k 2368) (.k 1))) (.sub (.add (.v 0) (.v 1)) (.v 2))
private noncomputable def lpf2fb06bcb7r9:FQ.R:=.le (.sub (.v 3) (.v 2)) (.mul (2) (.k 832))
private noncomputable def lpf2fb06bcb7r10:FQ.R:=.le (.add (.sub (.v 0) (.v 3)) (.v 1)) (.mul (4) (.k 768))
private noncomputable def lpf2fb06bcb7r11:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.v 3))
private noncomputable def lpf2fb06bcb7r12:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 0) (.v 1)) (.v 2))
private noncomputable def lpf2fb06bcb7r13:FQ.R:=.le (.v 3) (.mul (16) (.k 128))
private noncomputable def lpf2fb06bcb7r14:FQ.R:=.eq (.v 0) (.v 1)
private noncomputable def lpf2fb06bcb7r15:FQ.R:=.le (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul (2) (.neg (.k 188)))
private noncomputable def lpf2fb06bcb7r16:FQ.R:=.le (.mul (2) (.add (.k 837) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lpf2fb06bcb7r17:FQ.R:=.le (.v 1) (.mul (16) (.k 128))
private noncomputable def lpf2fb06bcb7r18:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 0) (.mul (2) (.v 1))) (.v 2)) (.mul (3) (.v 3)))
private noncomputable def lpf2fb06bcb7r19:FQ.R:=.le (.mul (2) (.add (.k 838) (.k 1))) (.sub (.v 1) (.v 3))
private noncomputable def lpf2fb06bcb7r20:FQ.R:=.le (.add (.sub (.sub (.v 0) (.v 1)) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 187))
private noncomputable def lpf2fb06bcb7r21:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpf2fb06bcb7r22:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpf2fb06bcb7r23:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpf2fb06bcb7r24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpf2fb06bcb7r25:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpf2fb06bcb7r26:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpf2fb06bcb7r27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpf2fb06bcb7r28:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def lpf2fb06bcb7r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.mul (6) (.v 1))
private noncomputable def lpf2fb06bcb7r30:FQ.R:=.le (.sub (.sub (.v 3) (.v 0)) (.v 5)) (.mul (2) (.neg (.k 349)))
private noncomputable def lpf2fb06bcb7r31:FQ.R:=.le (.mul (2) (.add (.k 2263) (.k 1))) (.sub (.add (.v 2) (.v 4)) (.v 5))
private noncomputable def lpf2fb06bcb7r32:FQ.R:=.le (.v 1) (.mul (16) (.k 130))
private noncomputable def lpf2fb06bcb7r33:FQ.R:=.le (.k 2048) (.v 1)
private noncomputable def lpf2fb06bcb7r34:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r35:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lpf2fb06bcb7r36:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 3)) (.mul (2) (.k 451))
private noncomputable def lpf2fb06bcb7r37:FQ.R:=.le (.mul (2) (.add (.neg (.k 192)) (.k 1))) (.sub (.sub (.v 5) (.v 2)) (.v 3))
private noncomputable def lpf2fb06bcb7r38:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def lpf2fb06bcb7r39:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpf2fb06bcb7r40:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 0)
private noncomputable def lpf2fb06bcb7r41:FQ.R:=.le (.mul (2) (.add (.neg (.k 470)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 5)))
private noncomputable def lpf2fb06bcb7r42:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 4)) (.v 3)) (.mul (2) (.v 5))) (.mul (4) (.k 190))
private noncomputable def lpf2fb06bcb7r43:FQ.R:=.le (.sub (.sub (.v 3) (.v 0)) (.v 5)) (.mul (2) (.neg (.k 190)))
private noncomputable def lpf2fb06bcb7r44:FQ.R:=.le (.mul (2) (.add (.k 2412) (.k 1))) (.sub (.add (.v 2) (.v 4)) (.v 5))
private noncomputable def lpf2fb06bcb7r45:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 0)
private noncomputable def lpf2fb06bcb7r46:FQ.R:=.le (.mul (2) (.add (.neg (.k 475)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 5)))
private noncomputable def lpf2fb06bcb7r47:FQ.R:=.le (.mul (2) (.add (.neg (.k 192)) (.k 1))) (.sub (.sub (.v 4) (.v 1)) (.v 5))
private noncomputable def lpf2fb06bcb7r48:FQ.R:=.le (.mul (2) (.add (.neg (.k 467)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 5)))
private noncomputable def lpf2fb06bcb7r49:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 4)) (.v 3)) (.mul (2) (.v 5))) (.mul (4) (.k 191))
private noncomputable def lpf2fb06bcb7r50:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 5)))
private noncomputable def lpf2fb06bcb7r51:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 0)
private noncomputable def lpf2fb06bcb7r52:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 4)) (.v 3)) (.mul (2) (.v 5))) (.mul (4) (.k 189))
private noncomputable def lpf2fb06bcb7r53:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lpf2fb06bcb7r54:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lpf2fb06bcb7r55:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpf2fb06bcb7r56:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r57:FQ.R:=.le (.add (.k 558) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r58:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpf2fb06bcb7r59:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpf2fb06bcb7r60:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpf2fb06bcb7r61:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpf2fb06bcb7r62:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpf2fb06bcb7r63:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpf2fb06bcb7r64:FQ.R:=.eq (.v 1) (.v 4)
private noncomputable def lpf2fb06bcb7r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (5) (.v 4))
private noncomputable def lpf2fb06bcb7r66:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 102)))
private noncomputable def lpf2fb06bcb7r67:FQ.R:=.le (.add (.k 2076) (.k 1)) (.v 1)
private noncomputable def lpf2fb06bcb7r68:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2024))
private noncomputable def lpf2fb06bcb7r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.v 0))
private noncomputable def lpf2fb06bcb7r70:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 102)))
private noncomputable def lpf2fb06bcb7r71:FQ.R:=.le (.mul (2) (.add (.k 2024) (.k 1))) (.sub (.add (.v 5) (.v 2)) (.v 6))
private noncomputable def lpf2fb06bcb7r72:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 726))
private noncomputable def lpf2fb06bcb7r73:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpf2fb06bcb7r74:FQ.R:=.le (.k 2048) (.v 2)
private noncomputable def lpf2fb06bcb7r75:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def lpf2fb06bcb7r76:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpf2fb06bcb7r77:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 6) (.v 1))) (.v 4))
private noncomputable def lpf2fb06bcb7r78:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def lpf2fb06bcb7r79:FQ.R:=.le (.v 5) (.k 1366)
private noncomputable def lpf2fb06bcb7r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (6) (.v 4))
private noncomputable def lpf2fb06bcb7r81:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r82:FQ.R:=.le (.mul (2) (.add (.k 2237) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpf2fb06bcb7r83:FQ.R:=.le (.v 4) (.mul (16) (.k 129))
private noncomputable def lpf2fb06bcb7r84:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def lpf2fb06bcb7r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (6) (.v 1))
private noncomputable def lpf2fb06bcb7r86:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 6) (.v 5)) (.v 3))
private noncomputable def lpf2fb06bcb7r87:FQ.R:=.le (.mul (4) (.add (.k 437) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r88:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 699))
private noncomputable def lpf2fb06bcb7r89:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r90:FQ.R:=.le (.mul (2) (.add (.k 2289) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpf2fb06bcb7r91:FQ.R:=.le (.v 4) (.mul (16) (.k 132))
private noncomputable def lpf2fb06bcb7r92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (6) (.v 0))
private noncomputable def lpf2fb06bcb7r93:FQ.R:=.le (.sub (.add (.v 5) (.v 2)) (.v 6)) (.mul (2) (.k 2373))
private noncomputable def lpf2fb06bcb7r94:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 5) (.v 4)) (.v 2))
private noncomputable def lpf2fb06bcb7r95:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 455)))
private noncomputable def lpf2fb06bcb7r96:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2373))
private noncomputable def lpf2fb06bcb7r97:FQ.R:=.le (.mul (4) (.add (.k 191) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r98:FQ.R:=.le (.mul (2) (.add (.k 450) (.k 1))) (.sub (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1))) (.v 6))
private noncomputable def lpf2fb06bcb7r99:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 578))
private noncomputable def lpf2fb06bcb7r100:FQ.R:=.le (.sub (.add (.v 6) (.v 3)) (.v 0)) (.mul (2) (.k 2373))
private noncomputable def lpf2fb06bcb7r101:FQ.R:=.le (.mul (4) (.add (.k 191) (.k 1))) (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r102:FQ.R:=.le (.mul (4) (.add (.k 578) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r103:FQ.R:=.le (.mul (2) (.add (.neg (.k 455)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 4)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r104:FQ.R:=.le (.mul (4) (.add (.k 579) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r105:FQ.R:=.le (.mul (4) (.add (.k 581) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r106:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 462))
private noncomputable def lpf2fb06bcb7r107:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 837))
private noncomputable def lpf2fb06bcb7r108:FQ.R:=.le (.mul (4) (.add (.k 583) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r109:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 466))
private noncomputable def lpf2fb06bcb7r110:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0))) (.mul (4) (.k 187))
private noncomputable def lpf2fb06bcb7r111:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 465)))
private noncomputable def lpf2fb06bcb7r112:FQ.R:=.le (.mul (4) (.add (.k 187) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r113:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2384))
private noncomputable def lpf2fb06bcb7r114:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpf2fb06bcb7r115:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lpf2fb06bcb7r116:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpf2fb06bcb7r117:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpf2fb06bcb7r118:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4))) (.v 0)) (.mul (2) (.k 466))
private noncomputable def lpf2fb06bcb7r119:FQ.R:=.le (.mul (2) (.add (.k 279) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpf2fb06bcb7r120:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 467)))
private noncomputable def lpf2fb06bcb7r121:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2389))
private noncomputable def lpf2fb06bcb7r122:FQ.R:=.eq (.v 2) (.v 5)
private noncomputable def lpf2fb06bcb7r123:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 1))) (.mul (6) (.v 5))
private noncomputable def lpf2fb06bcb7r124:FQ.R:=.le (.mul (4) (.add (.k 190) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r125:FQ.R:=.le (.mul (2) (.add (.k 468) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0))
private noncomputable def lpf2fb06bcb7r126:FQ.R:=.le (.sub (.add (.v 6) (.v 1)) (.v 0)) (.mul (2) (.k 2411))
private noncomputable def lpf2fb06bcb7r127:FQ.R:=.le (.mul (4) (.add (.k 190) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r128:FQ.R:=.le (.mul (2) (.add (.k 2411) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpf2fb06bcb7r129:FQ.R:=.le (.v 4) (.mul (16) (.k 130))
private noncomputable def lpf2fb06bcb7r130:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul (2) (.neg (.k 190)))
private noncomputable def lpf2fb06bcb7r131:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 471)))
private noncomputable def lpf2fb06bcb7r132:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2412))
private noncomputable def lpf2fb06bcb7r133:FQ.R:=.le (.mul (4) (.add (.k 595) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r134:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 474))
private noncomputable def lpf2fb06bcb7r135:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 857))
private noncomputable def lpf2fb06bcb7r136:FQ.R:=.le (.mul (2) (.add (.neg (.k 475)) (.k 1))) (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6)))
private noncomputable def lpf2fb06bcb7r137:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul (2) (.neg (.k 192)))
private noncomputable def lpf2fb06bcb7r138:FQ.R:=.le (.mul (2) (.add (.k 474) (.k 1))) (.sub (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1))) (.v 6))
private noncomputable def lpf2fb06bcb7r139:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 596))
private noncomputable def lpf2fb06bcb7r140:FQ.R:=.le (.mul (2) (.add (.k 285) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpf2fb06bcb7r141:FQ.R:=.le (.mul (2) (.add (.neg (.k 476)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 1)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r142:FQ.R:=.le (.mul (2) (.add (.k 282) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpf2fb06bcb7r143:FQ.R:=.le (.mul (2) (.add (.neg (.k 471)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 1)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r144:FQ.R:=.le (.mul (4) (.add (.k 585) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r145:FQ.R:=.le (.mul (2) (.add (.neg (.k 467)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 4)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r146:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0))) (.mul (4) (.k 188))
private noncomputable def lpf2fb06bcb7r147:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0))
private noncomputable def lpf2fb06bcb7r148:FQ.R:=.le (.mul (4) (.add (.k 188) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r149:FQ.R:=.le (.sub (.add (.v 6) (.v 1)) (.v 0)) (.mul (2) (.k 2393))
private noncomputable def lpf2fb06bcb7r150:FQ.R:=.le (.mul (2) (.add (.neg (.k 467)) (.k 1))) (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6)))
private noncomputable def lpf2fb06bcb7r151:FQ.R:=.le (.mul (2) (.add (.k 2393) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpf2fb06bcb7r152:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1))) (.v 6))
private noncomputable def lpf2fb06bcb7r153:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 4)
private noncomputable def lpf2fb06bcb7r154:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 589))
private noncomputable def lpf2fb06bcb7r155:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 590))
private noncomputable def lpf2fb06bcb7r156:FQ.R:=.le (.mul (4) (.add (.k 590) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r157:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0))) (.mul (4) (.k 192))
private noncomputable def lpf2fb06bcb7r158:FQ.R:=.le (.mul (4) (.add (.k 582) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r159:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 4)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r160:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 838))
private noncomputable def lpf2fb06bcb7r161:FQ.R:=.le (.mul (2) (.add (.k 838) (.k 1))) (.sub (.v 3) (.v 6))
private noncomputable def lpf2fb06bcb7r162:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2379))
private noncomputable def lpf2fb06bcb7r163:FQ.R:=.le (.mul (2) (.add (.k 2379) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpf2fb06bcb7r164:FQ.R:=.le (.v 4) (.mul (16) (.k 128))
private noncomputable def lpf2fb06bcb7r165:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 460)))
private noncomputable def lpf2fb06bcb7r166:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2391))
private noncomputable def lpf2fb06bcb7r167:FQ.R:=.le (.mul (2) (.add (.k 2391) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpf2fb06bcb7r168:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r169:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 463)))
private noncomputable def lpf2fb06bcb7r170:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2392))
private noncomputable def lpf2fb06bcb7r171:FQ.R:=.le (.mul (2) (.add (.k 2392) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpf2fb06bcb7r172:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpf2fb06bcb7r173:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf2fb06bcb7r174:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 6)
private noncomputable def lpf2fb06bcb7r175:FQ.R:=.le (.add (.sub (.sub (.v 5) (.mul (2) (.v 7))) (.v 1)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 101)))
private noncomputable def lpf2fb06bcb7r176:FQ.R:=.le (.mul (4) (.add (.k 309) (.k 1))) (.add (.sub (.sub (.v 5) (.v 7)) (.v 1)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r177:FQ.R:=.le (.add (.add (.v 4) (.v 1)) (.mul (2) (.v 6))) (.mul (4) (.k 335))
private noncomputable def lpf2fb06bcb7r178:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r179:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpf2fb06bcb7r180:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 6)) (.mul (2) (.k 454))
private noncomputable def lpf2fb06bcb7r181:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 6))) (.mul (4) (.k 190))
private noncomputable def lpf2fb06bcb7r182:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lpf2fb06bcb7r183:FQ.R:=.eq (.v 1) (.v 5)
private noncomputable def lpf2fb06bcb7r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 2)) (.v 0))) (.mul (6) (.v 5))
private noncomputable def lpf2fb06bcb7r185:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lpf2fb06bcb7r186:FQ.R:=.le (.v 6) (.k 1768)
private noncomputable def lpf2fb06bcb7r187:FQ.R:=.le (.sub (.sub (.v 2) (.v 1)) (.v 3)) (.mul (2) (.neg (.k 192)))
private noncomputable def lpf2fb06bcb7r188:FQ.R:=.le (.mul (2) (.add (.k 832) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lpf2fb06bcb7r189:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lpf2fb06bcb7r190:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpf2fb06bcb7r191:FQ.R:=.eq (.v 4) (.v 6)
private noncomputable def lpf2fb06bcb7r192:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 3))) (.mul (6) (.v 6))
private noncomputable def lpf2fb06bcb7r193:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r194:FQ.R:=.le (.v 7) (.k 1768)
private noncomputable def lpf2fb06bcb7r195:FQ.R:=.le (.mul (2) (.add (.k 451) (.k 1))) (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4))) (.v 2))
private noncomputable def lpf2fb06bcb7r196:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 6)
private noncomputable def lpf2fb06bcb7r197:FQ.R:=.eq (.v 1) (.v 2)
private noncomputable def lpf2fb06bcb7r198:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (6) (.v 2))
private noncomputable def lpf2fb06bcb7r199:FQ.R:=.le (.mul (2) (.add (.k 2373) (.k 1))) (.sub (.add (.v 3) (.v 5)) (.v 6))
private noncomputable def lpf2fb06bcb7r200:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 1))) (.v 6)) (.mul (2) (.k 459))
private noncomputable def lpf2fb06bcb7r201:FQ.R:=.le (.v 2) (.mul (16) (.k 128))
private noncomputable def lpf2fb06bcb7r202:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 1)
private noncomputable def lpf2fb06bcb7r203:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 6)) (.mul (2) (.k 464))
private noncomputable def lpf2fb06bcb7r204:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 6))) (.mul (4) (.k 192))
private noncomputable def lpf2fb06bcb7r205:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpf2fb06bcb7r206:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpf2fb06bcb7r207:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf2fb06bcb7r208:FQ.R:=.le (.k 2048) (.v 6)
private noncomputable def lpf2fb06bcb7r209:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 7)
private noncomputable def lpf2fb06bcb7r210:FQ.R:=.le (.v 5) (.add (.v 8) (.v 2))
private noncomputable def lpf2fb06bcb7r211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.v 6)
private noncomputable def lpf2fb06bcb7r212:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 7)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpf2fb06bcb7r213:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf2fb06bcb7r214:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lpf2fb06bcb7r215:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lpf2fb06bcb7r216:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lpf2fb06bcb7r217:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lpf2fb06bcb7r218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lpf2fb06bcb7r219:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpf2fb06bcb7r220:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 4))
private noncomputable def lpf2fb06bcb7r221:FQ.R:=.eq (.v 5) (.v 7)
private noncomputable def lpf2fb06bcb7r222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 6))) (.mul (6) (.v 7))
private noncomputable def lpf2fb06bcb7r223:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r224:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2224))
private noncomputable def lpf2fb06bcb7r225:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpf2fb06bcb7r226:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 3))
private noncomputable def lpf2fb06bcb7r227:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 4))
private noncomputable def lpf2fb06bcb7r228:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lpf2fb06bcb7r229:FQ.R:=.le (.mul (2) (.add (.k 2224) (.k 1))) (.sub (.add (.v 8) (.v 6)) (.v 3))
private noncomputable def lpf2fb06bcb7r230:FQ.R:=.le (.add (.add (.v 8) (.v 1)) (.mul (2) (.v 3))) (.mul (4) (.k 428))
private noncomputable def lpf2fb06bcb7r231:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lpf2fb06bcb7r232:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 3))
private noncomputable def lpf2fb06bcb7r233:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 2)) (.v 4))
private noncomputable def lpf2fb06bcb7r234:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lpf2fb06bcb7r235:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 429))
private noncomputable def lpf2fb06bcb7r236:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r237:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2237))
private noncomputable def lpf2fb06bcb7r238:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lpf2fb06bcb7r239:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 0))
private noncomputable def lpf2fb06bcb7r240:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 7)
private noncomputable def lpf2fb06bcb7r241:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 433))
private noncomputable def lpf2fb06bcb7r242:FQ.R:=.le (.mul (4) (.add (.k 347) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lpf2fb06bcb7r243:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 434))
private noncomputable def lpf2fb06bcb7r244:FQ.R:=.eq (.v 5) (.v 6)
private noncomputable def lpf2fb06bcb7r245:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8))) (.mul (6) (.v 6))
private noncomputable def lpf2fb06bcb7r246:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 349)))
private noncomputable def lpf2fb06bcb7r247:FQ.R:=.le (.sub (.add (.v 7) (.v 8)) (.v 0)) (.mul (2) (.k 2263))
private noncomputable def lpf2fb06bcb7r248:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 8) (.v 4)) (.v 6))
private noncomputable def lpf2fb06bcb7r249:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 437))
private noncomputable def lpf2fb06bcb7r250:FQ.R:=.le (.mul (4) (.add (.k 351) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lpf2fb06bcb7r251:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 439))
private noncomputable def lpf2fb06bcb7r252:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r253:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2289))
private noncomputable def lpf2fb06bcb7r254:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpf2fb06bcb7r255:FQ.R:=.le (.k 2048) (.v 3)
private noncomputable def lpf2fb06bcb7r256:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 5)) (.v 6))) (.mul (6) (.v 3))
private noncomputable def lpf2fb06bcb7r257:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 8)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r258:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lpf2fb06bcb7r259:FQ.R:=.le (.v 4) (.k 1768)
private noncomputable def lpf2fb06bcb7r260:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 274))
private noncomputable def lpf2fb06bcb7r261:FQ.R:=.le (.add (.sub (.sub (.v 6) (.v 5)) (.v 1)) (.mul (2) (.v 7))) (.mul (4) (.k 189))
private noncomputable def lpf2fb06bcb7r262:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lpf2fb06bcb7r263:FQ.R:=.eq (.v 1) (.v 6)
private noncomputable def lpf2fb06bcb7r264:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (6) (.v 6))
private noncomputable def lpf2fb06bcb7r265:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 5)))
private noncomputable def lpf2fb06bcb7r266:FQ.R:=.le (.mul (4) (.add (.k 190) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 4)))
private noncomputable def lpf2fb06bcb7r267:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 4))) (.mul (2) (.neg (.k 452)))
private noncomputable def lpf2fb06bcb7r268:FQ.R:=.le (.k 2048) (.v 0)
private noncomputable def lpf2fb06bcb7r269:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpf2fb06bcb7r270:FQ.R:=.eq (.v 2) (.v 0)
private noncomputable def lpf2fb06bcb7r271:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (6) (.v 0))
private noncomputable def lpf2fb06bcb7r272:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r273:FQ.R:=.le (.v 7) (.k 1766)
private noncomputable def lpf2fb06bcb7r274:FQ.R:=.le (.mul (4) (.add (.k 575) (.k 1))) (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 5)))
private noncomputable def lpf2fb06bcb7r275:FQ.R:=.le (.mul (4) (.add (.k 580) (.k 1))) (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 5)))
private noncomputable def lpf2fb06bcb7r276:FQ.R:=.le (.v 3) (.v 4)
private noncomputable def lpf2fb06bcb7r277:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 6))
private noncomputable def lpf2fb06bcb7r278:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (2) (.v 0))) (.mul (5) (.v 7))) (.k 2))
private noncomputable def lpf2fb06bcb7r279:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 6)) (.v 5))) (.mul (6) (.v 3))
private noncomputable def lpf2fb06bcb7r280:FQ.R:=.le (.sub (.add (.v 8) (.v 5)) (.v 0)) (.mul (2) (.k 2373))
private noncomputable def lpf2fb06bcb7r281:FQ.R:=.le (.mul (2) (.add (.k 271) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpf2fb06bcb7r282:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 3)
private noncomputable def lpf2fb06bcb7r283:FQ.R:=.le (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 7))) (.mul (4) (.k 582))
private noncomputable def lpf2fb06bcb7r284:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul (2) (.neg (.k 188)))
private noncomputable def lpf2fb06bcb7r285:FQ.R:=.le (.mul (2) (.add (.k 462) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 7))
private noncomputable def lpf2fb06bcb7r286:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 7))
private noncomputable def lpf2fb06bcb7r287:FQ.R:=.le (.mul (4) (.add (.k 187) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpf2fb06bcb7r288:FQ.R:=.le (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 7))) (.mul (4) (.k 585))
private noncomputable def lpf2fb06bcb7r289:FQ.R:=.le (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 7))) (.mul (2) (.neg (.k 467)))
private noncomputable def lpf2fb06bcb7r290:FQ.R:=.le (.mul (2) (.add (.k 2389) (.k 1))) (.sub (.add (.v 6) (.v 1)) (.v 7))
private noncomputable def lpf2fb06bcb7r291:FQ.R:=.le (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 7))) (.mul (4) (.k 586))
private noncomputable def lpf2fb06bcb7r292:FQ.R:=.eq (.v 4) (.v 7)
private noncomputable def lpf2fb06bcb7r293:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 3))) (.mul (6) (.v 7))
private noncomputable def lpf2fb06bcb7r294:FQ.R:=.le (.sub (.sub (.v 5) (.v 4)) (.v 0)) (.mul (2) (.neg (.k 190)))
private noncomputable def lpf2fb06bcb7r295:FQ.R:=.le (.sub (.add (.v 8) (.v 3)) (.v 0)) (.mul (2) (.k 2410))
private noncomputable def lpf2fb06bcb7r296:FQ.R:=.le (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 7))) (.mul (2) (.neg (.k 471)))
private noncomputable def lpf2fb06bcb7r297:FQ.R:=.le (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 7))) (.mul (4) (.k 595))
private noncomputable def lpf2fb06bcb7r298:FQ.R:=.le (.mul (4) (.add (.k 192) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpf2fb06bcb7r299:FQ.R:=.eq (.v 2) (.v 6)
private noncomputable def lpf2fb06bcb7r300:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (6) (.v 6))
private noncomputable def lpf2fb06bcb7r301:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 5))))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r302:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r303:FQ.R:=.le (.v 9) (.k 2848)
private noncomputable def lpf2fb06bcb7r304:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2370))
private noncomputable def lpf2fb06bcb7r305:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 0))) (.v 2)) (.v 4))) (.mul (15) (.v 4))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 5))))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r306:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 4)))
private noncomputable def lpf2fb06bcb7r307:FQ.R:=.le (.mul (2) (.add (.k 2370) (.k 1))) (.sub (.add (.v 7) (.v 0)) (.v 4))
private noncomputable def lpf2fb06bcb7r308:FQ.R:=.le (.v 9) (.k 2874)
private noncomputable def lpf2fb06bcb7r309:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2369))
private noncomputable def lpf2fb06bcb7r310:FQ.R:=.le (.mul (2) (.add (.k 2369) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lpf2fb06bcb7r311:FQ.R:=.le (.mul (2) (.add (.neg (.k 452)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r312:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 192)))
private noncomputable def lpf2fb06bcb7r313:FQ.R:=.le (.v 9) (.k 2900)
private noncomputable def lpf2fb06bcb7r314:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2368))
private noncomputable def lpf2fb06bcb7r315:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul (2) (.neg (.k 192)))
private noncomputable def lpf2fb06bcb7r316:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 4))) (.mul (2) (.neg (.k 449)))
private noncomputable def lpf2fb06bcb7r317:FQ.R:=.le (.mul (2) (.add (.k 2368) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lpf2fb06bcb7r318:FQ.R:=.le (.mul (2) (.add (.neg (.k 449)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r319:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lpf2fb06bcb7r320:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.v 5))
private noncomputable def lpf2fb06bcb7r321:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 6))) (.mul (5) (.v 7))) (.k 2))
private noncomputable def lpf2fb06bcb7r322:FQ.R:=.eq (.v 4) (.v 2)
private noncomputable def lpf2fb06bcb7r323:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 3))) (.mul (6) (.v 2))
private noncomputable def lpf2fb06bcb7r324:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 9)) (.mul (2) (.v 7)))
private noncomputable def lpf2fb06bcb7r325:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lpf2fb06bcb7r326:FQ.R:=.le (.mul (2) (.add (.k 274) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpf2fb06bcb7r327:FQ.R:=.le (.v 8) (.k 1767)
private noncomputable def lpf2fb06bcb7r328:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 4)
private noncomputable def lpf2fb06bcb7r329:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 0)) (.v 7))
private noncomputable def lpf2fb06bcb7r330:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpf2fb06bcb7r331:FQ.R:=.eq (.v 6) (.v 8)
private noncomputable def lpf2fb06bcb7r332:FQ.R:=.eq (.mul (4) (.add (.sub (.v 9) (.v 7)) (.v 5))) (.mul (6) (.v 8))
private noncomputable def lpf2fb06bcb7r333:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpf2fb06bcb7r334:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpf2fb06bcb7r335:FQ.R:=.le (.v 9) (.k 1768)
private noncomputable def lpf2fb06bcb7r336:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 8)
private noncomputable def lpf2fb06bcb7r337:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 4))) (.mul (4) (.k 582))
private noncomputable def lpf2fb06bcb7r338:FQ.R:=.le (.v 9) (.k 2840)
private noncomputable def lpf2fb06bcb7r339:FQ.R:=.le (.v 9) (.k 2842)
private noncomputable def lpf2fb06bcb7r340:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2409))
private noncomputable def lpf2fb06bcb7r341:FQ.R:=.le (.mul (2) (.add (.k 2409) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lpf2fb06bcb7r342:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 468))
private noncomputable def lpf2fb06bcb7r343:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lpf2fb06bcb7r344:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpf2fb06bcb7r345:FQ.R:=.eq (.v 3) (.v 7)
private noncomputable def lpf2fb06bcb7r346:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 2))) (.mul (6) (.v 7))
private noncomputable def lpf2fb06bcb7r347:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 9)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r348:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 7)
private noncomputable def lpf2fb06bcb7r349:FQ.R:=.le (.mul (2) (.add (.k 283) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpf2fb06bcb7r350:FQ.R:=.le (.v 8) (.k 1809)
private noncomputable def lpf2fb06bcb7r351:FQ.R:=.le (.add (.v 3) (.v 4)) (.v 0)
private noncomputable def lpf2fb06bcb7r352:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def lpf2fb06bcb7r353:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lpf2fb06bcb7r354:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 3)))
private noncomputable def lpf2fb06bcb7r355:FQ.R:=.le (.add (.add (.v 9) (.v 1)) (.mul (2) (.v 0))) (.mul (4) (.k 595))
private noncomputable def lpf2fb06bcb7r356:FQ.R:=.le (.mul (2) (.add (.k 283) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpf2fb06bcb7r357:FQ.R:=.le (.mul (16) (.add (.k 131) (.k 1))) (.v 8)
private noncomputable def lpf2fb06bcb7r358:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 4))) (.mul (4) (.k 583))
private noncomputable def lpf2fb06bcb7r359:FQ.R:=.le (.v 9) (.k 2814)
private noncomputable def lpf2fb06bcb7r360:FQ.R:=.le (.mul (4) (.add (.k 187) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r361:FQ.R:=.le (.v 9) (.k 2788)
private noncomputable def lpf2fb06bcb7r362:FQ.R:=.le (.v 9) (.k 2858)
private noncomputable def lpf2fb06bcb7r363:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2389))
private noncomputable def lpf2fb06bcb7r364:FQ.R:=.le (.mul (2) (.add (.k 2389) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lpf2fb06bcb7r365:FQ.R:=.le (.mul (2) (.add (.neg (.k 460)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r366:FQ.R:=.le (.v 9) (.k 2832)
private noncomputable def lpf2fb06bcb7r367:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2390))
private noncomputable def lpf2fb06bcb7r368:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 6)
private noncomputable def lpf2fb06bcb7r369:FQ.R:=.le (.mul (2) (.add (.k 2390) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lpf2fb06bcb7r370:FQ.R:=.le (.mul (2) (.add (.neg (.k 463)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lpf2fb06bcb7r371:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 7)
private noncomputable def lpf2fb06bcb7r372:FQ.R:=.le (.mul (2) (.add (.k 277) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpf2fb06bcb7r373:FQ.R:=.le (.v 8) (.k 1781)
private noncomputable def lpf2fb06bcb7r374:FQ.R:=.le (.v 9) (.k 2868)
private noncomputable def lpf2fb06bcb7r375:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 3))) (.v 1)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 1))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 9)) (.mul (2) (.v 6))))) (.mul (2) (.v 10))
private noncomputable def lpf2fb06bcb7r376:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 282))
private noncomputable def lpf2fb06bcb7r377:FQ.R:=.le (.v 10) (.k 2842)
private noncomputable def lpf2fb06bcb7r378:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpf2fb06bcb7r379:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 2))) (.v 0)) (.v 5))) (.mul (15) (.v 5))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 0))) (.mul (20) (.sub (.add (.mul (3) (.v 5)) (.v 9)) (.mul (2) (.v 6))))) (.mul (2) (.v 10))
private noncomputable def lpf2fb06bcb7r380:FQ.R:=.le (.v 10) (.k 2858)
private noncomputable def lpf2fb06bcb7r381:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 0)) (.mul (3) (.v 5))) (.mul (2) (.neg (.k 460)))
private noncomputable def lpf2fb06bcb7r382:FQ.R:=.le (.mul (2) (.add (.k 2391) (.k 1))) (.sub (.add (.v 8) (.v 2)) (.v 5))
private noncomputable def lpf2fb06bcb7r383:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 276))
private noncomputable def lpf2fb06bcb7r384:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 277))
private noncomputable def lpf2fb06bcb7r385:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (88934313) (.v 3))) (.mul (40000000200) (.sub (.v 4) (.v 5)))) (.mul (-40000000000) (.v 6))) (.mul (-6507722432) (.sub (.v 7) (.v 5)))) (.mul (3026760675) (.v 8))) (.mul (2697374684) (.v 9))) (.mul (4038209600) (.v 10))) (.mul (10) (.v 11))) (.mul (1307830546) (.v 12))) (.mul (4346084727) (.v 13))) (.k 0)
private noncomputable def lpf2fb06bcb7r386:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpf2fb06bcb7r387:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpf2fb06bcb7r388:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpf2fb06bcb7r389:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf2fb06bcb7r390:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpf2fb06bcb7r391:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpf2fb06bcb7r392:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpf2fb06bcb7r393:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpf2fb06bcb7r394:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpf2fb06bcb7r395:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpf2fb06bcb7r396:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpf2fb06bcb7r397:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpf2fb06bcb7r398:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpf2fb06bcb7r399:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpf2fb06bcb7r400:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpf2fb06bcb7r401:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpf2fb06bcb7r402:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lpf2fb06bcb7r403:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpf2fb06bcb7r404:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpf2fb06bcb7r405:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r406:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpf2fb06bcb7r407:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpf2fb06bcb7r408:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpf2fb06bcb7r409:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r410:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpf2fb06bcb7r411:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r412:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r413:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lpf2fb06bcb7r414:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def lpf2fb06bcb7r415:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpf2fb06bcb7r416:FQ.R:=.le (.k 2048) (.v 14)
private noncomputable def lpf2fb06bcb7r417:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def lpf2fb06bcb7r418:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r419:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpf2fb06bcb7r420:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpf2fb06bcb7r421:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpf2fb06bcb7r422:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf2fb06bcb7r423:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpf2fb06bcb7r424:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpf2fb06bcb7r425:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpf2fb06bcb7r426:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpf2fb06bcb7r427:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpf2fb06bcb7r428:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpf2fb06bcb7r429:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def lpf2fb06bcb7r430:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpf2fb06bcb7r431:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpf2fb06bcb7r432:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpf2fb06bcb7r433:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpf2fb06bcb7r434:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpf2fb06bcb7r435:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpf2fb06bcb7r436:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpf2fb06bcb7r437:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpf2fb06bcb7r438:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r439:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpf2fb06bcb7r440:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpf2fb06bcb7r441:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 426))
private noncomputable def lpf2fb06bcb7r442:FQ.R:=.le (.mul (2) (.add (.k 426) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r443:FQ.R:=.le (.v 14) (.mul (16) (.k 128))
private noncomputable def lpf2fb06bcb7r444:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 14)
private noncomputable def lpf2fb06bcb7r445:FQ.R:=.le (.v 15) (.k 690)
private noncomputable def lpf2fb06bcb7r446:FQ.R:=.le (.add (.k 690) (.k 1)) (.v 15)
private noncomputable def lpf2fb06bcb7r447:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 430))
private noncomputable def lpf2fb06bcb7r448:FQ.R:=.le (.mul (2) (.add (.k 430) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r449:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 172))
private noncomputable def lpf2fb06bcb7r450:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf2fb06bcb7r451:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpf2fb06bcb7r452:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpf2fb06bcb7r453:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpf2fb06bcb7r454:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpf2fb06bcb7r455:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpf2fb06bcb7r456:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r457:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r458:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r459:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r460:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpf2fb06bcb7r461:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpf2fb06bcb7r462:FQ.R:=.le (.mul (3) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf2fb06bcb7r463:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r464:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpf2fb06bcb7r465:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpf2fb06bcb7r466:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpf2fb06bcb7r467:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpf2fb06bcb7r468:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (88934313) (.v 3))) (.mul (40000000200) (.sub (.v 4) (.v 5)))) (.mul (-40000000000) (.v 6))) (.mul (-6507722432) (.sub (.v 7) (.v 5)))) (.mul (3026760675) (.v 8))) (.mul (120) (.v 6))) (.mul (2697374684) (.v 9))) (.mul (4038209600) (.v 10))) (.mul (-18266398565) (.v 11))) (.mul (10) (.v 12))) (.mul (1307830546) (.v 13))) (.mul (4346084727) (.v 14))) (.k 0)
private noncomputable def lpf2fb06bcb7r469:FQ.R:=.le (.neg (.v 15)) (.v 13)
private noncomputable def lpf2fb06bcb7r470:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def lpf2fb06bcb7r471:FQ.R:=.le (.sub (.v 11) (.v 15)) (.v 8)
private noncomputable def lpf2fb06bcb7r472:FQ.R:=.le (.k 2048) (.v 15)
private noncomputable def lpf2fb06bcb7r473:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpf2fb06bcb7r474:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpf2fb06bcb7r475:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def lpf2fb06bcb7r476:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpf2fb06bcb7r477:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 15)
private noncomputable def lpf2fb06bcb7r478:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpf2fb06bcb7r479:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpf2fb06bcb7r480:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpf2fb06bcb7r481:FQ.R:=.eq (.v 11) (.v 15)
private noncomputable def lpf2fb06bcb7r482:FQ.R:=.le (.mul (4) (.v 15)) (.v 13)
private noncomputable def lpf2fb06bcb7r483:FQ.R:=.le (.mul (3) (.v 15)) (.v 14)
private noncomputable def lpf2fb06bcb7r484:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpf2fb06bcb7r485:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lpf2fb06bcb7r486:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def lpf2fb06bcb7r487:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpf2fb06bcb7r488:FQ.R:=.le (.mul (4) (.add (.k 1) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpf2fb06bcb7r489:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpf2fb06bcb7r490:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpf2fb06bcb7r491:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def lpf2fb06bcb7r492:FQ.R:=.le (.add (.k 2874) (.k 1)) (.v 9)
private noncomputable def lpf2fb06bcb7r493:FQ.R:=.le (.mul (2) (.add (.k 451) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lpf2fb06bcb7r494:FQ.R:=.le (.v 15) (.mul (16) (.k 128))
private noncomputable def lpf2fb06bcb7r495:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpf2fb06bcb7r496:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 344))
private noncomputable def lpf2fb06bcb7r497:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpf2fb06bcb7r498:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpf2fb06bcb7r499:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpf2fb06bcb7r500:FQ.R:=.le (.mul (5) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf2fb06bcb7r501:FQ.R:=.le (.mul (7) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf2fb06bcb7r502:FQ.R:=.le (.v 15) (.v 11)
private noncomputable def lpf2fb06bcb7r503:FQ.R:=.le (.neg (.v 15)) (.v 14)
private noncomputable def lpf2fb06bcb7r504:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def lpf2fb06bcb7r505:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpf2fb06bcb7r506:FQ.R:=.le (.sub (.v 16) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lpf2fb06bcb7r507:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def lpf2fb06bcb7r508:FQ.R:=.le (.mul (2) (.v 15)) (.v 13)
private noncomputable def lpf2fb06bcb7r509:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 13)
private noncomputable def lpf2fb06bcb7r510:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def lpf2fb06bcb7r511:FQ.R:=.le (.v 15) (.v 14)
private noncomputable def lpf2fb06bcb7r512:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpf2fb06bcb7r513:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpf2fb06bcb7r514:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 1))
private noncomputable def lpf2fb06bcb7r515:FQ.R:=.le (.mul (2) (.v 15)) (.v 11)
private noncomputable def lpf2fb06bcb7r516:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpf2fb06bcb7r517:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpf2fb06bcb7r518:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpf2fb06bcb7r519:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpf2fb06bcb7r520:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpf2fb06bcb7r521:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 15))
private noncomputable def lpf2fb06bcb7r522:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpf2fb06bcb7r523:FQ.R:=.le (.k 2048) (.v 16)
private noncomputable def lpf2fb06bcb7r524:FQ.R:=.le (.v 16) (.v 11)
private noncomputable def lpf2fb06bcb7r525:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpf2fb06bcb7r526:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpf2fb06bcb7r527:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 16))
private noncomputable def lpf2fb06bcb7r528:FQ.R:=.le (.neg (.v 16)) (.v 14)
private noncomputable def lpf2fb06bcb7r529:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 15))
private noncomputable def lpf2fb06bcb7r530:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpf2fb06bcb7r531:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 101)))
private noncomputable def lpf2fb06bcb7r532:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 334))
private noncomputable def lpf2fb06bcb7r533:FQ.R:=.le (.mul (4) (.add (.k 334) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r534:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 309))
private noncomputable def lpf2fb06bcb7r535:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 102)))
private noncomputable def lpf2fb06bcb7r536:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2023))
private noncomputable def lpf2fb06bcb7r537:FQ.R:=.le (.mul (4) (.add (.k 309) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r538:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpf2fb06bcb7r539:FQ.R:=.le (.mul (2) (.add (.k 2023) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r540:FQ.R:=.le (.v 11) (.k 2076)
private noncomputable def lpf2fb06bcb7r541:FQ.R:=.le (.mul (2) (.add (.k 726) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf2fb06bcb7r542:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 312))
private noncomputable def lpf2fb06bcb7r543:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 103)))
private noncomputable def lpf2fb06bcb7r544:FQ.R:=.le (.mul (4) (.add (.k 312) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r545:FQ.R:=.le (.mul (2) (.add (.neg (.k 103)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lpf2fb06bcb7r546:FQ.R:=.le (.mul (4) (.add (.k 335) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r547:FQ.R:=.le (.mul (2) (.add (.neg (.k 102)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lpf2fb06bcb7r548:FQ.R:=.le (.mul (2) (.add (.neg (.k 101)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lpf2fb06bcb7r549:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpf2fb06bcb7r550:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpf2fb06bcb7r551:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 686))
private noncomputable def lpf2fb06bcb7r552:FQ.R:=.le (.add (.k 1366) (.k 1)) (.v 4)
private noncomputable def lpf2fb06bcb7r553:FQ.R:=.le (.mul (4) (.add (.k 686) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpf2fb06bcb7r554:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 768))
private noncomputable def lpf2fb06bcb7r555:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 3) (.v 4)) (.v 7))
private noncomputable def lpf2fb06bcb7r556:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 342))
private noncomputable def lpf2fb06bcb7r557:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 428))
private noncomputable def lpf2fb06bcb7r558:FQ.R:=.le (.mul (4) (.add (.k 428) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r559:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 343))
private noncomputable def lpf2fb06bcb7r560:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r561:FQ.R:=.le (.mul (4) (.add (.k 429) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r562:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 344))
private noncomputable def lpf2fb06bcb7r563:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r564:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 15)
private noncomputable def lpf2fb06bcb7r565:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 347))
private noncomputable def lpf2fb06bcb7r566:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 15)
private noncomputable def lpf2fb06bcb7r567:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 702))
private noncomputable def lpf2fb06bcb7r568:FQ.R:=.le (.mul (4) (.add (.k 702) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpf2fb06bcb7r569:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 786))
private noncomputable def lpf2fb06bcb7r570:FQ.R:=.le (.mul (2) (.add (.k 699) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf2fb06bcb7r571:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2276))
private noncomputable def lpf2fb06bcb7r572:FQ.R:=.le (.mul (4) (.add (.k 438) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r573:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 351))
private noncomputable def lpf2fb06bcb7r574:FQ.R:=.le (.mul (4) (.add (.k 439) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r575:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 352))
private noncomputable def lpf2fb06bcb7r576:FQ.R:=.le (.mul (16) (.add (.k 132) (.k 1))) (.v 15)
private noncomputable def lpf2fb06bcb7r577:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 355))
private noncomputable def lpf2fb06bcb7r578:FQ.R:=.le (.mul (4) (.add (.k 355) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r579:FQ.R:=.le (.mul (4) (.add (.k 434) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r580:FQ.R:=.le (.mul (2) (.add (.neg (.k 349)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lpf2fb06bcb7r581:FQ.R:=.le (.mul (4) (.add (.k 347) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r582:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpf2fb06bcb7r583:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r584:FQ.R:=.le (.v 9) (.k 6773)
private noncomputable def lpf2fb06bcb7r585:FQ.R:=.le (.add (.k 6773) (.k 1)) (.v 9)
private noncomputable def lpf2fb06bcb7r586:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 15)
private noncomputable def lpf2fb06bcb7r587:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpf2fb06bcb7r588:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r589:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpf2fb06bcb7r590:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpf2fb06bcb7r591:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r592:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpf2fb06bcb7r593:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 582))
private noncomputable def lpf2fb06bcb7r594:FQ.R:=.le (.v 9) (.k 2770)
private noncomputable def lpf2fb06bcb7r595:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 575))
private noncomputable def lpf2fb06bcb7r596:FQ.R:=.le (.sub (.sub (.v 4) (.v 11)) (.v 6)) (.mul (2) (.neg (.k 192)))
private noncomputable def lpf2fb06bcb7r597:FQ.R:=.le (.add (.k 1766) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r598:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2368))
private noncomputable def lpf2fb06bcb7r599:FQ.R:=.le (.v 3) (.k 1768)
private noncomputable def lpf2fb06bcb7r600:FQ.R:=.le (.mul (2) (.add (.k 2368) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r601:FQ.R:=.le (.v 16) (.k 546)
private noncomputable def lpf2fb06bcb7r602:FQ.R:=.le (.mul (2) (.add (.k 454) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lpf2fb06bcb7r603:FQ.R:=.le (.add (.k 2848) (.k 1)) (.v 9)
private noncomputable def lpf2fb06bcb7r604:FQ.R:=.le (.add (.k 546) (.k 1)) (.v 16)
private noncomputable def lpf2fb06bcb7r605:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 580))
private noncomputable def lpf2fb06bcb7r606:FQ.R:=.le (.v 9) (.k 2822)
private noncomputable def lpf2fb06bcb7r607:FQ.R:=.le (.add (.k 1767) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r608:FQ.R:=.le (.add (.k 1768) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r609:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2373))
private noncomputable def lpf2fb06bcb7r610:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 579))
private noncomputable def lpf2fb06bcb7r611:FQ.R:=.le (.mul (2) (.add (.k 453) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lpf2fb06bcb7r612:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 581))
private noncomputable def lpf2fb06bcb7r613:FQ.R:=.le (.mul (2) (.add (.k 2373) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r614:FQ.R:=.le (.mul (2) (.add (.k 459) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lpf2fb06bcb7r615:FQ.R:=.le (.v 9) (.k 2910)
private noncomputable def lpf2fb06bcb7r616:FQ.R:=.le (.mul (4) (.add (.k 581) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r617:FQ.R:=.le (.add (.k 2910) (.k 1)) (.v 9)
private noncomputable def lpf2fb06bcb7r618:FQ.R:=.le (.v 15) (.mul (16) (.k 129))
private noncomputable def lpf2fb06bcb7r619:FQ.R:=.le (.mul (2) (.add (.neg (.k 188)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lpf2fb06bcb7r620:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 465)))
private noncomputable def lpf2fb06bcb7r621:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 583))
private noncomputable def lpf2fb06bcb7r622:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lpf2fb06bcb7r623:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 584))
private noncomputable def lpf2fb06bcb7r624:FQ.R:=.le (.mul (4) (.add (.k 584) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r625:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 187))
private noncomputable def lpf2fb06bcb7r626:FQ.R:=.le (.mul (4) (.add (.k 586) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r627:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 467)))
private noncomputable def lpf2fb06bcb7r628:FQ.R:=.le (.add (.k 2842) (.k 1)) (.v 9)
private noncomputable def lpf2fb06bcb7r629:FQ.R:=.le (.v 15) (.mul (16) (.k 130))
private noncomputable def lpf2fb06bcb7r630:FQ.R:=.le (.mul (2) (.add (.neg (.k 470)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lpf2fb06bcb7r631:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 595))
private noncomputable def lpf2fb06bcb7r632:FQ.R:=.le (.v 9) (.k 2852)
private noncomputable def lpf2fb06bcb7r633:FQ.R:=.le (.add (.k 1809) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r634:FQ.R:=.le (.v 15) (.mul (16) (.k 131))
private noncomputable def lpf2fb06bcb7r635:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6)) (.mul (2) (.k 474))
private noncomputable def lpf2fb06bcb7r636:FQ.R:=.le (.mul (2) (.add (.k 857) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf2fb06bcb7r637:FQ.R:=.le (.mul (2) (.add (.neg (.k 475)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lpf2fb06bcb7r638:FQ.R:=.le (.mul (4) (.add (.k 596) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r639:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 476)))
private noncomputable def lpf2fb06bcb7r640:FQ.R:=.le (.mul (16) (.add (.k 131) (.k 1))) (.v 15)
private noncomputable def lpf2fb06bcb7r641:FQ.R:=.le (.mul (2) (.add (.neg (.k 190)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lpf2fb06bcb7r642:FQ.R:=.le (.mul (4) (.add (.k 192) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r643:FQ.R:=.le (.v 9) (.k 2884)
private noncomputable def lpf2fb06bcb7r644:FQ.R:=.le (.mul (4) (.add (.k 582) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r645:FQ.R:=.le (.add (.k 2884) (.k 1)) (.v 9)
private noncomputable def lpf2fb06bcb7r646:FQ.R:=.le (.mul (4) (.add (.k 583) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r647:FQ.R:=.le (.add (.k 2858) (.k 1)) (.v 9)
private noncomputable def lpf2fb06bcb7r648:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpf2fb06bcb7r649:FQ.R:=.le (.add (.k 1781) (.k 1)) (.v 3)
private noncomputable def lpf2fb06bcb7r650:FQ.R:=.le (.v 16) (.k 558)
private noncomputable def lpf2fb06bcb7r651:FQ.R:=.le (.mul (2) (.add (.k 464) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lpf2fb06bcb7r652:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpf2fb06bcb7r653:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpf2fb06bcb7r654:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpf2fb06bcb7r655:FQ.R:=.le (.mul (8) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf2fb06bcb7r656:FQ.R:=.eq (.v 11) (.mul (2) (.v 15))
private noncomputable def lpf2fb06bcb7r657:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpf2fb06bcb7r658:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.v 15))
private noncomputable def lpf2fb06bcb7r659:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.v 15))
private noncomputable def lpf2fb06bcb7r660:FQ.R:=.le (.mul (11) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf2fb06bcb7r661:FQ.R:=.eq (.v 11) (.mul (3) (.v 15))
private noncomputable def lpf2fb06bcb7r662:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.v 15))
private noncomputable def lpf2fb06bcb7r663:FQ.R:=.le (.sub (.v 11) (.v 16)) (.v 8)
private noncomputable def lpf2fb06bcb7r664:FQ.R:=.eq (.v 11) (.mul (3) (.v 16))
private noncomputable def lpf2fb06bcb7r665:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.v 16))
private noncomputable def lpf2fb06bcb7r666:FQ.R:=.le (.mul (17) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf2fb06bcb7r667:FQ.R:=.le (.mul (4) (.v 15)) (.v 8)
private noncomputable def lpf2fb06bcb7r668:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 13)
private noncomputable def lpf2fb06bcb7r669:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def lpf2fb06bcb7r670:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpf2fb06bcb7r671:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lpf2fb06bcb7r672:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def lpf2fb06bcb7r673:FQ.R:=.le (.mul (2) (.v 16)) (.v 13)
private noncomputable def lpf2fb06bcb7r674:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def lpf2fb06bcb7r675:FQ.R:=.le (.mul (2) (.v 16)) (.v 11)
private noncomputable def lpf2fb06bcb7r676:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def lpf2fb06bcb7r677:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def lpf2fb06bcb7r678:FQ.R:=.le (.mul (2) (.add (.k 2276) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r679:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 438))
private noncomputable def lpf2fb06bcb7r680:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lpf2fb06bcb7r681:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6)) (.mul (2) (.k 453))
private noncomputable def lpf2fb06bcb7r682:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 271))
private noncomputable def lpf2fb06bcb7r683:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 191))
private noncomputable def lpf2fb06bcb7r684:FQ.R:=.le (.mul (2) (.add (.k 2384) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpf2fb06bcb7r685:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 279))
private noncomputable def lpf2fb06bcb7r686:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 282))
private noncomputable def lpf2fb06bcb7r687:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 470)))
private noncomputable def lpf2fb06bcb7r688:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 280))
private noncomputable def lpf2fb06bcb7r689:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 285))
private noncomputable def lpf2fb06bcb7r690:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 475)))
private noncomputable def lpf2fb06bcb7r691:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 283))
private noncomputable def lpf2fb06bcb7r692:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 192))
private noncomputable def lpf2fb06bcb7r693:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 277))
private noncomputable def lpf2fb06bcb7r694:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 190))
private noncomputable def lpf2fb06bcb7r695:FQ.R:=.le (.mul (2) (.add (.k 277) (.k 1))) (.sub (.v 16) (.v 17))
@[reducible] private noncomputable def lpf2fb06bcb7c0:List FQ.C:=[⟨[lpf2fb06bcb7r0,lpf2fb06bcb7r1],[1,1]⟩,⟨[lpf2fb06bcb7r1,lpf2fb06bcb7r0],[1,1]⟩]
private theorem lpf2fb06bcb7k0:FQ.allOk 1 lpf2fb06bcb7c0=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c1:List FQ.C:=[⟨[lpf2fb06bcb7r2,lpf2fb06bcb7r3],[1,1]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r5,lpf2fb06bcb7r6,lpf2fb06bcb7r7],[3,1,1,2]⟩]
private theorem lpf2fb06bcb7k1:FQ.allOk 3 lpf2fb06bcb7c1=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c2:List FQ.C:=[⟨[lpf2fb06bcb7r8,lpf2fb06bcb7r9,lpf2fb06bcb7r10],[1,1,1]⟩,⟨[lpf2fb06bcb7r11,lpf2fb06bcb7r12,lpf2fb06bcb7r13],[1,4,6]⟩,⟨[lpf2fb06bcb7r14,lpf2fb06bcb7r15,lpf2fb06bcb7r16,lpf2fb06bcb7r17],[1,1,1,1]⟩,⟨[lpf2fb06bcb7r18,lpf2fb06bcb7r19,lpf2fb06bcb7r20],[1,1,1]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r22,lpf2fb06bcb7r23,lpf2fb06bcb7r24],[3,2,1,1,2]⟩]
private theorem lpf2fb06bcb7k2:FQ.allOk 4 lpf2fb06bcb7c2=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c3:List FQ.C:=[⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r26,lpf2fb06bcb7r27,lpf2fb06bcb7r28],[1,1,1,1]⟩]
private theorem lpf2fb06bcb7k3:FQ.allOk 5 lpf2fb06bcb7c3=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c4:List FQ.C:=[⟨[lpf2fb06bcb7r14,lpf2fb06bcb7r29,lpf2fb06bcb7r30,lpf2fb06bcb7r31,lpf2fb06bcb7r32],[4,1,4,4,10]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r33,lpf2fb06bcb7r21,lpf2fb06bcb7r34,lpf2fb06bcb7r35,lpf2fb06bcb7r36,lpf2fb06bcb7r37],[4,3,3,2,2,3,9]⟩,⟨[lpf2fb06bcb7r38,lpf2fb06bcb7r39,lpf2fb06bcb7r40,lpf2fb06bcb7r41,lpf2fb06bcb7r42],[2,-1,2,2,3]⟩,⟨[lpf2fb06bcb7r14,lpf2fb06bcb7r29,lpf2fb06bcb7r43,lpf2fb06bcb7r44,lpf2fb06bcb7r32],[4,1,4,4,10]⟩,⟨[lpf2fb06bcb7r38,lpf2fb06bcb7r39,lpf2fb06bcb7r45,lpf2fb06bcb7r46,lpf2fb06bcb7r47],[1,1,1,1,3]⟩,⟨[lpf2fb06bcb7r38,lpf2fb06bcb7r39,lpf2fb06bcb7r48,lpf2fb06bcb7r40,lpf2fb06bcb7r49],[2,-1,2,2,3]⟩,⟨[lpf2fb06bcb7r38,lpf2fb06bcb7r39,lpf2fb06bcb7r50,lpf2fb06bcb7r51,lpf2fb06bcb7r52],[2,-1,2,2,3]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r55,lpf2fb06bcb7r56,lpf2fb06bcb7r57],[7,-2,1,5,3,5]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r58,lpf2fb06bcb7r59,lpf2fb06bcb7r60,lpf2fb06bcb7r61,lpf2fb06bcb7r62],[2,1,1,1,-3,1]⟩]
private theorem lpf2fb06bcb7k4:FQ.allOk 6 lpf2fb06bcb7c4=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c5:List FQ.C:=[⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r65,lpf2fb06bcb7r66,lpf2fb06bcb7r67,lpf2fb06bcb7r68],[-4,15,-3,4,23,12]⟩,⟨[lpf2fb06bcb7r38,lpf2fb06bcb7r39,lpf2fb06bcb7r69,lpf2fb06bcb7r70,lpf2fb06bcb7r71,lpf2fb06bcb7r72],[10,-5,2,5,8,23]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r73,lpf2fb06bcb7r74,lpf2fb06bcb7r75,lpf2fb06bcb7r76,lpf2fb06bcb7r77,lpf2fb06bcb7r78,lpf2fb06bcb7r79],[3,2,4,4,1,1,3,6]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r81,lpf2fb06bcb7r82,lpf2fb06bcb7r83],[2,4,1,2,4,10]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r86,lpf2fb06bcb7r87,lpf2fb06bcb7r88],[12,6,-3,1,1,3,6]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r89,lpf2fb06bcb7r90,lpf2fb06bcb7r91],[2,4,1,2,4,10]⟩,⟨[lpf2fb06bcb7r38,lpf2fb06bcb7r39,lpf2fb06bcb7r92,lpf2fb06bcb7r93,lpf2fb06bcb7r94,lpf2fb06bcb7r95],[6,-3,1,9,13,3]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r96,lpf2fb06bcb7r97,lpf2fb06bcb7r98,lpf2fb06bcb7r99],[29,18,-3,2,19,20,10]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r100,lpf2fb06bcb7r101,lpf2fb06bcb7r102],[40,6,-3,1,6,7,10]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r100,lpf2fb06bcb7r103,lpf2fb06bcb7r104],[52,12,-6,2,5,7,13]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r105,lpf2fb06bcb7r106,lpf2fb06bcb7r107],[14,6,-4,1,4,1,5]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r108,lpf2fb06bcb7r109,lpf2fb06bcb7r110],[4,6,-9,1,4,6,5]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r111,lpf2fb06bcb7r112,lpf2fb06bcb7r113],[3,6,-1,10,13,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r114,lpf2fb06bcb7r115,lpf2fb06bcb7r116,lpf2fb06bcb7r117,lpf2fb06bcb7r118,lpf2fb06bcb7r119],[1,5,-5,1,5,3,5]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r112,lpf2fb06bcb7r120,lpf2fb06bcb7r121],[3,6,-1,13,10,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r122,lpf2fb06bcb7r123,lpf2fb06bcb7r124,lpf2fb06bcb7r125,lpf2fb06bcb7r126],[20,13,6,-1,13,10,4]⟩]
private theorem lpf2fb06bcb7k5:FQ.allOk 7 lpf2fb06bcb7c5=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c6:List FQ.C:=[⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r127,lpf2fb06bcb7r128,lpf2fb06bcb7r129],[2,4,1,2,4,10]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r130,lpf2fb06bcb7r131,lpf2fb06bcb7r132],[-10,6,-1,26,10,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r133,lpf2fb06bcb7r134,lpf2fb06bcb7r135],[14,6,-4,1,4,1,5]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r136,lpf2fb06bcb7r137,lpf2fb06bcb7r138,lpf2fb06bcb7r139],[6,6,-1,2,10,8,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r114,lpf2fb06bcb7r115,lpf2fb06bcb7r116,lpf2fb06bcb7r117,lpf2fb06bcb7r140,lpf2fb06bcb7r141],[7,5,-2,1,5,5,3]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r114,lpf2fb06bcb7r115,lpf2fb06bcb7r116,lpf2fb06bcb7r117,lpf2fb06bcb7r142,lpf2fb06bcb7r143],[7,5,-2,1,5,5,3]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r144,lpf2fb06bcb7r145,lpf2fb06bcb7r146],[16,6,-3,1,4,6,5]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r122,lpf2fb06bcb7r123,lpf2fb06bcb7r147,lpf2fb06bcb7r148,lpf2fb06bcb7r149],[20,13,6,-1,10,13,4]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r150,lpf2fb06bcb7r151,lpf2fb06bcb7r83],[4,8,3,4,12,26]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r152,lpf2fb06bcb7r150,lpf2fb06bcb7r153,lpf2fb06bcb7r154],[28,8,-3,24,16,10,12]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r152,lpf2fb06bcb7r150,lpf2fb06bcb7r97,lpf2fb06bcb7r155],[11,6,-1,8,2,5,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r145,lpf2fb06bcb7r156,lpf2fb06bcb7r157],[16,6,-3,1,6,4,5]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r85,lpf2fb06bcb7r158,lpf2fb06bcb7r159,lpf2fb06bcb7r160],[16,6,-3,1,4,1,5]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r161,lpf2fb06bcb7r112,lpf2fb06bcb7r162],[3,6,-1,10,3,4]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r112,lpf2fb06bcb7r163,lpf2fb06bcb7r164],[2,4,1,2,4,10]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r127,lpf2fb06bcb7r165,lpf2fb06bcb7r166],[3,6,-1,13,10,4]⟩]
private theorem lpf2fb06bcb7k6:FQ.allOk 7 lpf2fb06bcb7c6=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c7:List FQ.C:=[⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r127,lpf2fb06bcb7r167,lpf2fb06bcb7r83],[2,4,1,2,4,10]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r168,lpf2fb06bcb7r169,lpf2fb06bcb7r170],[3,6,-1,13,10,4]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r64,lpf2fb06bcb7r80,lpf2fb06bcb7r168,lpf2fb06bcb7r171,lpf2fb06bcb7r83],[2,4,1,2,4,10]⟩]
private theorem lpf2fb06bcb7k7:FQ.allOk 7 lpf2fb06bcb7c7=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c8:List FQ.C:=[⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r58,lpf2fb06bcb7r172,lpf2fb06bcb7r173,lpf2fb06bcb7r174,lpf2fb06bcb7r175,lpf2fb06bcb7r176,lpf2fb06bcb7r177],[7,3,1,1,3,1,2,2]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r33,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r178,lpf2fb06bcb7r179,lpf2fb06bcb7r180,lpf2fb06bcb7r181],[8,6,6,-9,4,4,6,9]⟩,⟨[lpf2fb06bcb7r182,lpf2fb06bcb7r183,lpf2fb06bcb7r184,lpf2fb06bcb7r185,lpf2fb06bcb7r179,lpf2fb06bcb7r35,lpf2fb06bcb7r186,lpf2fb06bcb7r187,lpf2fb06bcb7r188],[4,30,-5,4,4,12,20,14,18]⟩,⟨[lpf2fb06bcb7r189,lpf2fb06bcb7r190,lpf2fb06bcb7r191,lpf2fb06bcb7r192,lpf2fb06bcb7r193,lpf2fb06bcb7r1,lpf2fb06bcb7r194,lpf2fb06bcb7r195,lpf2fb06bcb7r196],[7,12,40,-15,7,39,60,4,50]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r197,lpf2fb06bcb7r198,lpf2fb06bcb7r178,lpf2fb06bcb7r179,lpf2fb06bcb7r199,lpf2fb06bcb7r200,lpf2fb06bcb7r201],[16,24,9,8,8,36,12,78]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r21,lpf2fb06bcb7r84,lpf2fb06bcb7r178,lpf2fb06bcb7r179,lpf2fb06bcb7r202,lpf2fb06bcb7r203,lpf2fb06bcb7r204],[8,6,-9,4,4,6,6,9]⟩]
private theorem lpf2fb06bcb7k8:FQ.allOk 8 lpf2fb06bcb7c8=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c9:List FQ.C:=[⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r58,lpf2fb06bcb7r205,lpf2fb06bcb7r206,lpf2fb06bcb7r207,lpf2fb06bcb7r208,lpf2fb06bcb7r209,lpf2fb06bcb7r210,lpf2fb06bcb7r211,lpf2fb06bcb7r212],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r73,lpf2fb06bcb7r172,lpf2fb06bcb7r206,lpf2fb06bcb7r213,lpf2fb06bcb7r208,lpf2fb06bcb7r214,lpf2fb06bcb7r215,lpf2fb06bcb7r216,lpf2fb06bcb7r217],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r73,lpf2fb06bcb7r172,lpf2fb06bcb7r206,lpf2fb06bcb7r213,lpf2fb06bcb7r208,lpf2fb06bcb7r214,lpf2fb06bcb7r215,lpf2fb06bcb7r216,lpf2fb06bcb7r218],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r58,lpf2fb06bcb7r205,lpf2fb06bcb7r206,lpf2fb06bcb7r219,lpf2fb06bcb7r220,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r223,lpf2fb06bcb7r224],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r58,lpf2fb06bcb7r225,lpf2fb06bcb7r226,lpf2fb06bcb7r227,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r228,lpf2fb06bcb7r229,lpf2fb06bcb7r230],[15,15,15,5,16,12,-2,6,2,10]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r73,lpf2fb06bcb7r172,lpf2fb06bcb7r231,lpf2fb06bcb7r232,lpf2fb06bcb7r233,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r234,lpf2fb06bcb7r235],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r58,lpf2fb06bcb7r205,lpf2fb06bcb7r206,lpf2fb06bcb7r219,lpf2fb06bcb7r220,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r236,lpf2fb06bcb7r237],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r58,lpf2fb06bcb7r172,lpf2fb06bcb7r238,lpf2fb06bcb7r239,lpf2fb06bcb7r233,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r240,lpf2fb06bcb7r241],[16,12,12,12,4,12,8,-3,10,12]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r73,lpf2fb06bcb7r172,lpf2fb06bcb7r231,lpf2fb06bcb7r232,lpf2fb06bcb7r233,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r242,lpf2fb06bcb7r243],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r58,lpf2fb06bcb7r205,lpf2fb06bcb7r206,lpf2fb06bcb7r219,lpf2fb06bcb7r244,lpf2fb06bcb7r245,lpf2fb06bcb7r246,lpf2fb06bcb7r247],[25,15,15,15,5,6,-1,26,4]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r58,lpf2fb06bcb7r172,lpf2fb06bcb7r238,lpf2fb06bcb7r239,lpf2fb06bcb7r233,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r248,lpf2fb06bcb7r249],[12,9,9,9,3,9,6,-1,5,9]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r73,lpf2fb06bcb7r172,lpf2fb06bcb7r231,lpf2fb06bcb7r232,lpf2fb06bcb7r233,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r250,lpf2fb06bcb7r251],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r58,lpf2fb06bcb7r205,lpf2fb06bcb7r206,lpf2fb06bcb7r219,lpf2fb06bcb7r220,lpf2fb06bcb7r221,lpf2fb06bcb7r222,lpf2fb06bcb7r252,lpf2fb06bcb7r253],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r254,lpf2fb06bcb7r255,lpf2fb06bcb7r256,lpf2fb06bcb7r257,lpf2fb06bcb7r258,lpf2fb06bcb7r259,lpf2fb06bcb7r260,lpf2fb06bcb7r261],[16,12,18,-3,8,8,12,12,12]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r262,lpf2fb06bcb7r263,lpf2fb06bcb7r264,lpf2fb06bcb7r265,lpf2fb06bcb7r258,lpf2fb06bcb7r55,lpf2fb06bcb7r194,lpf2fb06bcb7r266,lpf2fb06bcb7r267],[7,4,30,-5,4,4,12,20,25,18]⟩,⟨[lpf2fb06bcb7r268,lpf2fb06bcb7r53,lpf2fb06bcb7r269,lpf2fb06bcb7r270,lpf2fb06bcb7r271,lpf2fb06bcb7r272,lpf2fb06bcb7r258,lpf2fb06bcb7r117,lpf2fb06bcb7r273,lpf2fb06bcb7r274],[90,-12,24,72,-27,8,8,104,120,12]⟩]
private theorem lpf2fb06bcb7k9:FQ.allOk 9 lpf2fb06bcb7c9=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c10:List FQ.C:=[⟨[lpf2fb06bcb7r268,lpf2fb06bcb7r53,lpf2fb06bcb7r269,lpf2fb06bcb7r270,lpf2fb06bcb7r271,lpf2fb06bcb7r272,lpf2fb06bcb7r258,lpf2fb06bcb7r117,lpf2fb06bcb7r194,lpf2fb06bcb7r275],[90,-12,24,72,-27,8,8,104,120,12]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r114,lpf2fb06bcb7r276,lpf2fb06bcb7r277,lpf2fb06bcb7r278,lpf2fb06bcb7r279,lpf2fb06bcb7r179,lpf2fb06bcb7r280,lpf2fb06bcb7r281,lpf2fb06bcb7r282],[28,20,24,-20,4,-9,20,36,20,78]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r53,lpf2fb06bcb7r122,lpf2fb06bcb7r123,lpf2fb06bcb7r257,lpf2fb06bcb7r258,lpf2fb06bcb7r283,lpf2fb06bcb7r284,lpf2fb06bcb7r285],[8,12,18,-3,4,4,12,30,18]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r53,lpf2fb06bcb7r122,lpf2fb06bcb7r123,lpf2fb06bcb7r257,lpf2fb06bcb7r258,lpf2fb06bcb7r286,lpf2fb06bcb7r287,lpf2fb06bcb7r288],[8,27,18,-3,4,4,18,15,12]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r53,lpf2fb06bcb7r122,lpf2fb06bcb7r123,lpf2fb06bcb7r257,lpf2fb06bcb7r258,lpf2fb06bcb7r289,lpf2fb06bcb7r290,lpf2fb06bcb7r291],[104,18,36,-6,52,52,21,15,39]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r114,lpf2fb06bcb7r115,lpf2fb06bcb7r116,lpf2fb06bcb7r292,lpf2fb06bcb7r293,lpf2fb06bcb7r117,lpf2fb06bcb7r294,lpf2fb06bcb7r142,lpf2fb06bcb7r295],[70,50,-50,10,18,-3,50,78,50,12]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r53,lpf2fb06bcb7r122,lpf2fb06bcb7r123,lpf2fb06bcb7r257,lpf2fb06bcb7r258,lpf2fb06bcb7r296,lpf2fb06bcb7r297,lpf2fb06bcb7r298],[32,9,18,-3,16,16,18,12,15]⟩]
private theorem lpf2fb06bcb7k10:FQ.allOk 9 lpf2fb06bcb7c10=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c11:List FQ.C:=[⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r302,lpf2fb06bcb7r303,lpf2fb06bcb7r304],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r262,lpf2fb06bcb7r263,lpf2fb06bcb7r264,lpf2fb06bcb7r258,lpf2fb06bcb7r305,lpf2fb06bcb7r55,lpf2fb06bcb7r194,lpf2fb06bcb7r306,lpf2fb06bcb7r303,lpf2fb06bcb7r307],[23,80,366,-61,60,3,406,190,53,6,66]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r124,lpf2fb06bcb7r308,lpf2fb06bcb7r309],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r308,lpf2fb06bcb7r310,lpf2fb06bcb7r311],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r312,lpf2fb06bcb7r313,lpf2fb06bcb7r314],[190,-50,70,306,-51,100,5,360,126,10,4]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r262,lpf2fb06bcb7r263,lpf2fb06bcb7r264,lpf2fb06bcb7r258,lpf2fb06bcb7r305,lpf2fb06bcb7r55,lpf2fb06bcb7r194,lpf2fb06bcb7r315,lpf2fb06bcb7r313,lpf2fb06bcb7r316],[-390,160,930,-155,120,6,812,380,1070,12,330]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r313,lpf2fb06bcb7r317,lpf2fb06bcb7r318],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lpf2fb06bcb7r319,lpf2fb06bcb7r74,lpf2fb06bcb7r320,lpf2fb06bcb7r321,lpf2fb06bcb7r322,lpf2fb06bcb7r323,lpf2fb06bcb7r324,lpf2fb06bcb7r325,lpf2fb06bcb7r179,lpf2fb06bcb7r326,lpf2fb06bcb7r327],[12,90,-12,24,72,-27,16,16,88,12,108]⟩,⟨[lpf2fb06bcb7r319,lpf2fb06bcb7r328,lpf2fb06bcb7r329,lpf2fb06bcb7r330,lpf2fb06bcb7r331,lpf2fb06bcb7r332,lpf2fb06bcb7r333,lpf2fb06bcb7r334,lpf2fb06bcb7r335,lpf2fb06bcb7r326,lpf2fb06bcb7r336],[4,4,-4,8,24,-9,4,28,36,4,30]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r262,lpf2fb06bcb7r263,lpf2fb06bcb7r264,lpf2fb06bcb7r265,lpf2fb06bcb7r258,lpf2fb06bcb7r305,lpf2fb06bcb7r55,lpf2fb06bcb7r337,lpf2fb06bcb7r338,lpf2fb06bcb7r196],[36,168,744,-159,56,296,12,752,156,24,210]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r124,lpf2fb06bcb7r339,lpf2fb06bcb7r340],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r339,lpf2fb06bcb7r341,lpf2fb06bcb7r342],[242,-130,182,720,-120,260,13,936,26,40,126]⟩,⟨[lpf2fb06bcb7r319,lpf2fb06bcb7r343,lpf2fb06bcb7r344,lpf2fb06bcb7r345,lpf2fb06bcb7r346,lpf2fb06bcb7r347,lpf2fb06bcb7r325,lpf2fb06bcb7r117,lpf2fb06bcb7r348,lpf2fb06bcb7r349,lpf2fb06bcb7r350],[12,-12,24,72,-27,16,16,88,90,12,108]⟩,⟨[lpf2fb06bcb7r25,lpf2fb06bcb7r114,lpf2fb06bcb7r351,lpf2fb06bcb7r352,lpf2fb06bcb7r353,lpf2fb06bcb7r331,lpf2fb06bcb7r332,lpf2fb06bcb7r354,lpf2fb06bcb7r355,lpf2fb06bcb7r356,lpf2fb06bcb7r357],[104,120,40,-12,24,72,-27,40,108,120,90]⟩,⟨[lpf2fb06bcb7r63,lpf2fb06bcb7r262,lpf2fb06bcb7r263,lpf2fb06bcb7r264,lpf2fb06bcb7r265,lpf2fb06bcb7r258,lpf2fb06bcb7r305,lpf2fb06bcb7r55,lpf2fb06bcb7r358,lpf2fb06bcb7r359,lpf2fb06bcb7r196],[36,168,744,-159,56,296,12,752,156,24,210]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r56,lpf2fb06bcb7r360,lpf2fb06bcb7r361],[38,2,14,60,-10,20,1,72,2,10,2]⟩]
private theorem lpf2fb06bcb7k11:FQ.allOk 10 lpf2fb06bcb7c11=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c12:List FQ.C:=[⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r124,lpf2fb06bcb7r362,lpf2fb06bcb7r363],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r362,lpf2fb06bcb7r364,lpf2fb06bcb7r365],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r302,lpf2fb06bcb7r366,lpf2fb06bcb7r367],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r56,lpf2fb06bcb7r366,lpf2fb06bcb7r368],[114,-4,42,160,-30,60,3,216,26,6,20]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r366,lpf2fb06bcb7r369,lpf2fb06bcb7r370],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lpf2fb06bcb7r319,lpf2fb06bcb7r343,lpf2fb06bcb7r344,lpf2fb06bcb7r345,lpf2fb06bcb7r346,lpf2fb06bcb7r347,lpf2fb06bcb7r325,lpf2fb06bcb7r117,lpf2fb06bcb7r371,lpf2fb06bcb7r372,lpf2fb06bcb7r373],[12,-12,24,72,-27,16,16,88,90,12,108]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r53,lpf2fb06bcb7r54,lpf2fb06bcb7r299,lpf2fb06bcb7r300,lpf2fb06bcb7r258,lpf2fb06bcb7r301,lpf2fb06bcb7r55,lpf2fb06bcb7r56,lpf2fb06bcb7r368,lpf2fb06bcb7r374],[114,-4,42,160,-30,60,3,216,26,20,6]⟩]
private theorem lpf2fb06bcb7k12:FQ.allOk 10 lpf2fb06bcb7c12=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c13:List FQ.C:=[⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r254,lpf2fb06bcb7r115,lpf2fb06bcb7r116,lpf2fb06bcb7r292,lpf2fb06bcb7r293,lpf2fb06bcb7r325,lpf2fb06bcb7r375,lpf2fb06bcb7r117,lpf2fb06bcb7r376,lpf2fb06bcb7r377,lpf2fb06bcb7r348],[160,130,40,100,480,-90,180,9,518,130,18,60]⟩,⟨[lpf2fb06bcb7r378,lpf2fb06bcb7r343,lpf2fb06bcb7r344,lpf2fb06bcb7r345,lpf2fb06bcb7r346,lpf2fb06bcb7r347,lpf2fb06bcb7r325,lpf2fb06bcb7r379,lpf2fb06bcb7r380,lpf2fb06bcb7r381,lpf2fb06bcb7r382,lpf2fb06bcb7r383],[18980,7476,1482,20880,-3480,4082,11622,377,754,7734,1160,18980]⟩,⟨[lpf2fb06bcb7r4,lpf2fb06bcb7r254,lpf2fb06bcb7r115,lpf2fb06bcb7r116,lpf2fb06bcb7r292,lpf2fb06bcb7r293,lpf2fb06bcb7r325,lpf2fb06bcb7r375,lpf2fb06bcb7r117,lpf2fb06bcb7r384,lpf2fb06bcb7r380,lpf2fb06bcb7r240],[160,130,40,100,480,-90,180,9,518,130,18,60]⟩]
private theorem lpf2fb06bcb7k13:FQ.allOk 11 lpf2fb06bcb7c13=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c14:List FQ.C:=[⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r172,lpf2fb06bcb7r387,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r392,lpf2fb06bcb7r393,lpf2fb06bcb7r394,lpf2fb06bcb7r395,lpf2fb06bcb7r396,lpf2fb06bcb7r397,lpf2fb06bcb7r398],[3,9080282025,133193331490,266794539,113403343255,6596656745,30,8092124052,113136557716,13193304490,106806695510,12926510551,3923491638,13038254181,12114628800]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r387,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r395,lpf2fb06bcb7r396,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r402],[1,3026760675,39999997000,200000000000,73492277768,40000000000,10,2697374684,16746138884,79999997000,-33492277568,1307830546,4346084727,12707929284,113403343255]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r387,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r392,lpf2fb06bcb7r394,lpf2fb06bcb7r404,lpf2fb06bcb7r395,lpf2fb06bcb7r396,lpf2fb06bcb7r397,lpf2fb06bcb7r405,lpf2fb06bcb7r117],[1,3026760675,13492282268,40000000000,10,2697374684,4038209600,6507713232,19999995500,3000,6507719432,1307830546,4346084727,6596653745,20000001500]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r406,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r395,lpf2fb06bcb7r396,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r407],[1,3026760675,20210029765,40000000000,10,2697374684,33492277768,16746138884,26806683510,6596656745,-88934313,1307830546,4346084727,12707929284,26895618023]⟩]
private theorem lpf2fb06bcb7k14:FQ.allOk 14 lpf2fb06bcb7c14=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c15:List FQ.C:=[⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r395,lpf2fb06bcb7r396,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r409,lpf2fb06bcb7r410],[1,3026760675,6596659745,20210029765,40000000000,10,2697374684,16746138884,26806683510,6596656745,66895621223,1307830546,4346084727,12707929284,66984555536,33492277768]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r395,lpf2fb06bcb7r396,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r409,lpf2fb06bcb7r410,lpf2fb06bcb7r411],[29,87776059575,325336580155,1160000000000,290,60352739496,485638027636,745307875145,370014309005,1939973015467,37927085834,126036457083,368529949236,2299974637344,792564791872,8935563170]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r395,lpf2fb06bcb7r396,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r409,lpf2fb06bcb7r410,lpf2fb06bcb7r412],[201,608378895675,5506138953510,6529957042985,1510042957015,2010,328558920464,3365973915684,7505966522450,18418124738783,262873939746,873563030127,2554293786084,19688182442066,6105856878183,106806695510]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r418,lpf2fb06bcb7r402],[1,3026760675,1307830546,4346084727,33492277768,200000000000,79999997000,40000000000,10,2697374684,16746138884,50,10000000050,12707929284,73492277768,113403343255]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r419,lpf2fb06bcb7r334,lpf2fb06bcb7r405,lpf2fb06bcb7r117],[1,3026760675,1307830546,4346084727,3000,40000000000,10,2697374684,16746138884,50,10000000050,12707929284,33492277768,39999997000,40088934513,40000000000]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r418,lpf2fb06bcb7r334,lpf2fb06bcb7r407,lpf2fb06bcb7r179],[1,3026760675,1307830546,4346084727,3000,40000000000,10,2697374684,16746138884,50,10000000050,12707929284,40088934513,39999997000,88934513,6596656745]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r407,lpf2fb06bcb7r420],[2,6053521350,2615661092,8692169454,160533607078,39911065487,40088934513,20,5394749368,33492277768,100,80177863026,20000000100,25415858568,177863026,107073490049]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r416,lpf2fb06bcb7r417,lpf2fb06bcb7r419,lpf2fb06bcb7r421,lpf2fb06bcb7r422,lpf2fb06bcb7r55,lpf2fb06bcb7r423],[2,6053521350,2615661092,8692169454,6000,80000000000,20,5394749368,8076419200,100,20000000100,107073490049,79999994000,40088934513,66984555536,80000000000]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r418,lpf2fb06bcb7r424,lpf2fb06bcb7r334],[1,3026760675,1307830546,4346084727,88934513,3000,40000000000,10,2697374684,16746138884,50,10000000050,12707929284,40088934513,6596656745,39999997000]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r416,lpf2fb06bcb7r417,lpf2fb06bcb7r424,lpf2fb06bcb7r425,lpf2fb06bcb7r421,lpf2fb06bcb7r55,lpf2fb06bcb7r423],[1,3026760675,1307830546,4346084727,3000,40000000000,10,2697374684,4038209600,50,10000000050,6596656745,40088934513,-88937513,33492277768,40000000000]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r417,lpf2fb06bcb7r398,lpf2fb06bcb7r55,lpf2fb06bcb7r418,lpf2fb06bcb7r334],[3,9080282025,3923491638,13038254181,266794539,113403343255,6596656745,30,8092124052,150,12926509951,30000000150,12114628800,100476833304,107073490049,80420059530]⟩]
private theorem lpf2fb06bcb7k15:FQ.allOk 15 lpf2fb06bcb7c15=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c16:List FQ.C:=[⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r426,lpf2fb06bcb7r392,lpf2fb06bcb7r427,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r394,lpf2fb06bcb7r428,lpf2fb06bcb7r429,lpf2fb06bcb7r430],[4,12107042700,5231322184,17384338908,284492437220,258292662692,160000000000,40,6751289136,39639521392,26942337136,13973608585,106857900336,26199762528,349694672612,-53973608585,4038209600]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r431,lpf2fb06bcb7r416,lpf2fb06bcb7r394,lpf2fb06bcb7r404,lpf2fb06bcb7r432,lpf2fb06bcb7r428,lpf2fb06bcb7r429,lpf2fb06bcb7r433,lpf2fb06bcb7r434],[108,326890152900,141245698968,469377150516,18975058736092,15787641682332,4320000000000,1080,1966870742496,54984496691,704001340224,3049707024656,1456582329360,1545066866524,-1134984496691,89029069424,24229257600]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r406,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r429,lpf2fb06bcb7r433,lpf2fb06bcb7r401,lpf2fb06bcb7r436],[6,18160564050,7846983276,26076508362,544055353254,610140267662,240000000000,60,282343662030,39111185568,100476833304,84897120787,173915067592,-144897120787,5394749368,76247575704,363264902550]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r403,lpf2fb06bcb7r406,lpf2fb06bcb7r392,lpf2fb06bcb7r416,lpf2fb06bcb7r394,lpf2fb06bcb7r429,lpf2fb06bcb7r437,lpf2fb06bcb7r438,lpf2fb06bcb7r439],[4,12107042700,5231322184,17384338908,418155254142,10789486736,160000000000,40,16152838400,422628762990,123136377552,14036427993,128552744312,-54036427993,175035794530,5394749368,404019082740]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r440,lpf2fb06bcb7r441],[4,12107042700,5231322184,17384338908,792796763288,847056772236,160000000000,40,53947493680,66984555536,34491643905,414808569476,350071589060,-74491643905,50831717136,5394749368,81820863648]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r426,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r428,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r440,lpf2fb06bcb7r442,lpf2fb06bcb7r443],[12,36321128100,15693966552,52153016724,872320731788,1328175522684,480000000000,120,26973746840,200953666608,78092666784,564687324060,-21171830415,152495151408,2697374684,240064852176,98828169585]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r428,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r440,lpf2fb06bcb7r444,lpf2fb06bcb7r445],[4,12107042700,5231322184,17384338908,483635606052,106003162292,160000000000,40,13037061856,66984555536,373898137652,350071589060,-54036427993,50831717136,5394749368,14036427993,40910431824]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r440,lpf2fb06bcb7r444,lpf2fb06bcb7r446,lpf2fb06bcb7r447],[4,12107042700,5231322184,17384338908,1639853535524,160000000000,40,846744256968,66984555536,1207605332764,350071589060,-470890025549,50831717136,5394749368,430890025549,792796763288,1667414390224]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r440,lpf2fb06bcb7r446,lpf2fb06bcb7r448,lpf2fb06bcb7r449],[1,3026760675,1307830546,4346084727,409963383881,40000000000,10,211686064242,16746138884,301901333191,87517897265,-10000000000,12707929284,1348687342,198199190822,14036427993,430890025549]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r426,lpf2fb06bcb7r400,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r440,lpf2fb06bcb7r450],[8,24214085400,10462644368,34768677816,1417156390660,1506961171232,320000000000,80,51749275388,9357618662,133969111072,885762850924,531706042204,-80000000000,101663434272,6110689405,4795408620]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r387,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r451,lpf2fb06bcb7r452],[8,24214085400,10462644368,34768677816,3684962080,375335548612,695335524612,186429861764,320000000000,80,242176601700,133969111072,28072855986,-108072855986,101663434272,6714080717,4075418019]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r404,lpf2fb06bcb7r432,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r437,lpf2fb06bcb7r453],[4,12107042700,5231322184,17384338908,188272342804,521572563900,524502803092,160000000000,40,66984555536,14036427993,78534874404,109694233616,-54036427993,50831717136,26074123712,5394749368]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r387,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r404,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r454],[12,36321128100,15693966552,52153016724,462319779820,1570115430468,1244425708428,78222371136,480000000000,120,107894987360,200953666608,42109283979,402844843020,-162109283979,152495151408,2697374684]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r387,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r428,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r455],[12,36321128100,15693966552,52153016724,59474936800,764425744428,1244425708428,78222371136,480000000000,120,53947493680,200953666608,42109283979,510739830380,-162109283979,152495151408,1348687342]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r406,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r429,lpf2fb06bcb7r433,lpf2fb06bcb7r401,lpf2fb06bcb7r456],[12,36321128100,15693966552,52153016724,603757503108,998285317099,480000000000,120,322510722360,320398972836,200953666608,28524557249,85472150009,-148524557249,2716945346,152495151408,12108830085]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r432,lpf2fb06bcb7r428,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r437,lpf2fb06bcb7r457],[4,12107042700,5231322184,17384338908,364502815092,391476549932,160000000000,40,66984555536,14036427993,133026253160,109694233616,78534874404,-54036427993,50831717136,26074123712,5394749368]⟩]
private theorem lpf2fb06bcb7k16:FQ.allOk 16 lpf2fb06bcb7c16=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c17:List FQ.C:=[⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r394,lpf2fb06bcb7r429,lpf2fb06bcb7r433,lpf2fb06bcb7r401,lpf2fb06bcb7r458],[12,36321128100,15693966552,52153016724,1026596507250,1014430423879,480000000000,120,492034343550,122731295472,12379450469,335721305099,78222371136,-132379450469,5945966702,74272780272,7265298051]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r406,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r429,lpf2fb06bcb7r433,lpf2fb06bcb7r401,lpf2fb06bcb7r459],[48,145284512400,62775866208,208612066896,3625913020932,4215136486621,1920000000000,480,2258749296240,312889484544,803814666432,73735462046,1330776390311,-553735462046,18940334774,609980605632,36326490255]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r426,lpf2fb06bcb7r392,lpf2fb06bcb7r427,lpf2fb06bcb7r460,lpf2fb06bcb7r416,lpf2fb06bcb7r394,lpf2fb06bcb7r404,lpf2fb06bcb7r428,lpf2fb06bcb7r461],[12,36321128100,15693966552,52153016724,2098337048876,1644648194684,480000000000,120,26311181808,3829590576,26311181808,2019104800,26160429110,175516317984,278172500208,237867850428,-73080214555]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r426,lpf2fb06bcb7r392,lpf2fb06bcb7r460,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r394,lpf2fb06bcb7r432,lpf2fb06bcb7r428,lpf2fb06bcb7r462],[12,36321128100,15693966552,52153016724,1620925593884,1419098058092,480000000000,120,26311181808,30140772384,2019104800,99240643665,225550136592,228138681600,26311181808,463417987020,73080214555]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r426,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r463,lpf2fb06bcb7r437],[4,12107042700,5231322184,17384338908,464616686968,281978022936,111642962308,48357037692,40,10789498736,66984555536,40186788023,149210501264,80186788023,50831717136,310704803848,160747151292]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r463,lpf2fb06bcb7r437,lpf2fb06bcb7r456],[4,12107042700,5231322184,17384338908,227247714776,147109288736,133221959780,26778040220,40,66984555536,40186788023,133026253160,80186788023,50831717136,483336783624,160747151292,5394749368]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r463,lpf2fb06bcb7r437,lpf2fb06bcb7r458],[12,36321128100,15693966552,52153016724,1005428106408,549222853568,345718385660,134281614340,120,200953666608,214968478009,399078759480,334968478009,152495151408,1719747819272,212503985476,16184248104]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r390,lpf2fb06bcb7r400,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r463,lpf2fb06bcb7r437,lpf2fb06bcb7r459],[12,36321128100,15693966552,52153016724,1329113068488,657117840928,291770891980,188229108020,120,200953666608,228455351429,399078759480,348455351429,152495151408,1665800325592,266451479156,16184248104]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r464,lpf2fb06bcb7r465,lpf2fb06bcb7r416,lpf2fb06bcb7r393,lpf2fb06bcb7r417,lpf2fb06bcb7r430,lpf2fb06bcb7r466,lpf2fb06bcb7r467,lpf2fb06bcb7r418],[1,3026760675,1307830546,4346084727,2939725687,40000000000,10,1687822284,18348988768,67169800745,50,21651008232,10000000050,1009552400,62122035745,5047762000,13301229768]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r400,lpf2fb06bcb7r464,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r474,lpf2fb06bcb7r475,lpf2fb06bcb7r476],[12,15693966552,52153016724,287354911004,453613373020,26386626980,120,32368496208,8344967652,40113547548,321680238120,36321128100,89097177416,52773217960,182875654680,245418305516,12926510551]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r400,lpf2fb06bcb7r464,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r474,lpf2fb06bcb7r475,lpf2fb06bcb7r477],[12,15693966552,52153016724,287354911004,453613373020,26386626980,120,32368496208,8344967652,40113547548,321680238120,36321128100,76170666865,52773217960,182875654680,245418305516,12926510551]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r392,lpf2fb06bcb7r464,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r478,lpf2fb06bcb7r474,lpf2fb06bcb7r475,lpf2fb06bcb7r479],[2,2615661092,8692169454,43583648317,79911065687,20,5394749368,8076419200,12392904273,79377459809,6053521350,10540692719,266796939,88934313,30479275780,36594214069,12837576238]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r387,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r465,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r480,lpf2fb06bcb7r481,lpf2fb06bcb7r482,lpf2fb06bcb7r483,lpf2fb06bcb7r334,lpf2fb06bcb7r401,lpf2fb06bcb7r117],[6,18160564050,213969111472,240000000000,60,16184248104,100210030365,533605878,19066800,39579922470,13015444864,109598391390,7846983276,26076508362,148358280074,75980772765,279579921750]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r406,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r484,lpf2fb06bcb7r481,lpf2fb06bcb7r482,lpf2fb06bcb7r483,lpf2fb06bcb7r334,lpf2fb06bcb7r401,lpf2fb06bcb7r485,lpf2fb06bcb7r407],[1,3026760675,39999998500,1500,10,2697374684,40088931513,16746138884,3177800,-88931313,18266398565,1307830546,4346084727,39999991000,12707929284,6596652245,88931633]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r484,lpf2fb06bcb7r481,lpf2fb06bcb7r482,lpf2fb06bcb7r483,lpf2fb06bcb7r401,lpf2fb06bcb7r486],[2,6053521350,79999999760,160533607078,80177863026,39911065487,40088934513,20,5394749368,33492277768,6355600,80000000400,36532797130,2615661092,8692169454,25415858568,107073490049]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r406,lpf2fb06bcb7r472,lpf2fb06bcb7r484,lpf2fb06bcb7r481,lpf2fb06bcb7r482,lpf2fb06bcb7r483,lpf2fb06bcb7r334,lpf2fb06bcb7r398,lpf2fb06bcb7r55],[3,9080282025,12926509591,13193304490,113403343255,6596656745,30,8092124052,107073490049,9533400,12926510551,54799195695,3923491638,13038254181,80420059530,12114628800,100476833304]⟩]
private theorem lpf2fb06bcb7k17:FQ.allOk 16 lpf2fb06bcb7c17=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c18:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r465,lpf2fb06bcb7r487,lpf2fb06bcb7r472,lpf2fb06bcb7r484,lpf2fb06bcb7r481,lpf2fb06bcb7r482,lpf2fb06bcb7r483,lpf2fb06bcb7r466,lpf2fb06bcb7r488],[1,3026760675,6507722112,88934513,40088931513,40000000000,10,2697374684,6596656745,33492277768,3177800,6507722432,18266398565,1307830546,4346084727,14673075945,4038209600]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r472,lpf2fb06bcb7r484,lpf2fb06bcb7r480,lpf2fb06bcb7r481,lpf2fb06bcb7r482,lpf2fb06bcb7r483,lpf2fb06bcb7r421,lpf2fb06bcb7r55,lpf2fb06bcb7r489],[3,9080282025,119999999640,19789961235,120000000000,30,8092124052,12114628800,9533400,-266802939,6596656745,54799195695,3923491638,13038254181,73823402785,100476833304,107073490049]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r492,lpf2fb06bcb7r493,lpf2fb06bcb7r494],[12,36321128100,52153016724,309089609716,400840155060,120,200953666608,15831976188,4031814596,-266802939,15693966552,152495151408,479999964000,480000000000,32368496208,139246436468,106737030410]⟩]
private theorem lpf2fb06bcb7k18:FQ.allOk 16 lpf2fb06bcb7c18=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c19:List FQ.C:=[⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r399,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r435,lpf2fb06bcb7r400,lpf2fb06bcb7r495,lpf2fb06bcb7r393,lpf2fb06bcb7r404,lpf2fb06bcb7r429,lpf2fb06bcb7r401,lpf2fb06bcb7r440,lpf2fb06bcb7r444,lpf2fb06bcb7r496],[4,12107042700,5231322184,17384338908,833707195112,806146340412,160000000000,40,13037061856,66984555536,40910431824,373898137652,350071589060,-54036427993,50831717136,5394749368,14036427993,40910431824]⟩,⟨[lpf2fb06bcb7r385,lpf2fb06bcb7r386,lpf2fb06bcb7r413,lpf2fb06bcb7r414,lpf2fb06bcb7r25,lpf2fb06bcb7r388,lpf2fb06bcb7r390,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r495,lpf2fb06bcb7r416,lpf2fb06bcb7r417,lpf2fb06bcb7r401,lpf2fb06bcb7r418,lpf2fb06bcb7r334,lpf2fb06bcb7r436,lpf2fb06bcb7r407,lpf2fb06bcb7r497],[1,3026760675,1307830546,4346084727,3000,40000000000,10,2697374684,16746138884,6596656745,50,10000000050,12707929284,46685591258,39999997000,6596656745,6685591258,6596656745]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r474,lpf2fb06bcb7r475,lpf2fb06bcb7r479,lpf2fb06bcb7r500],[4,5231322184,17384338908,453832385032,185263959552,160000000000,40,10789498736,69294938064,16152838400,10789498736,12107042700,86085180793,334474448816,60958551560,29852564568,155860611812,21667931785]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r474,lpf2fb06bcb7r475,lpf2fb06bcb7r479,lpf2fb06bcb7r501],[4,5231322184,17384338908,453832385032,185263959552,160000000000,40,10789498736,69294938064,16152838400,10789498736,12107042700,129421044363,334474448816,60958551560,29852564568,155860611812,21667931785]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r431,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r502,lpf2fb06bcb7r473,lpf2fb06bcb7r484,lpf2fb06bcb7r397,lpf2fb06bcb7r503,lpf2fb06bcb7r504,lpf2fb06bcb7r505],[6,18160564050,480533588358,53306861038,226806686510,13193313490,60,16184248104,152495151408,24229257600,185545570395,318695568806,240533589078,25853021102,7846983276,26076508362,107073490049,107073490049]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r431,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r502,lpf2fb06bcb7r484,lpf2fb06bcb7r506,lpf2fb06bcb7r507,lpf2fb06bcb7r508,lpf2fb06bcb7r505],[6,18160564050,239999999280,53306861038,240533589078,226806686510,13193313490,60,16184248104,152495151408,24229257600,120242555260,318695568806,25853021102,26076508362,80996981687,7846983276,107073490049]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r431,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r502,lpf2fb06bcb7r473,lpf2fb06bcb7r484,lpf2fb06bcb7r509,lpf2fb06bcb7r510,lpf2fb06bcb7r511,lpf2fb06bcb7r505],[6,18160564050,480533588358,53306861038,226806686510,13193313490,60,16184248104,152495151408,24229257600,39245573573,318695568806,240533589078,25853021102,7846983276,99226506773,26076508362,107073490049]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r465,lpf2fb06bcb7r472,lpf2fb06bcb7r484,lpf2fb06bcb7r481,lpf2fb06bcb7r482,lpf2fb06bcb7r483,lpf2fb06bcb7r334,lpf2fb06bcb7r512,lpf2fb06bcb7r466,lpf2fb06bcb7r513,lpf2fb06bcb7r514],[5,15133803375,158134652190,133460102029,200000000000,50,5113803978,535367450245,15889000,200000001000,91331992825,6539152730,21730423635,66539882971,8373069442,425034296289,41865347210,13301229768]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r406,lpf2fb06bcb7r400,lpf2fb06bcb7r465,lpf2fb06bcb7r487,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r484,lpf2fb06bcb7r509,lpf2fb06bcb7r506,lpf2fb06bcb7r515,lpf2fb06bcb7r505],[3,165255871759,118361844557,1638155443,30,8092124052,6819425311,12114628800,14875503906,61372071798,9080282025,5175857187,113447369228,17885011853,3923491638,13038254181,22128069606,16961745819]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r502,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r517,lpf2fb06bcb7r518,lpf2fb06bcb7r519,lpf2fb06bcb7r397],[4,12107042700,17384338908,253806499296,381500834976,9204341184,40,10789498736,16152838400,33887811424,26312707622,145505687404,169204329184,75397829408,118134243964,-109285640832,42212150983,5231322184]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r502,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r521],[60,181605640500,78469832760,260765083620,2960226907896,1631208125936,54809230132,1279545809808,600,161842481040,242292576000,669845555360,37441248717,1473779847276,1120454010192,560227095096,-1284881880588,278779532853]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r522,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r427,lpf2fb06bcb7r523,lpf2fb06bcb7r524,lpf2fb06bcb7r525,lpf2fb06bcb7r526,lpf2fb06bcb7r527,lpf2fb06bcb7r397,lpf2fb06bcb7r528],[60,181605640500,1839772897704,1631208125936,1120454010192,54809230132,1279545809808,600,161842481040,242292576000,669845555360,97896632244,1473779847276,560227095096,-1284881880588,278779532853,78469832760,260765083620]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r502,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r531,lpf2fb06bcb7r532],[14,42374649450,18309627644,301737534720,191488943226,210960492414,349039465586,140,37763245576,56534934400,118607339984,272146053054,105480267207,-263937816482,50767285082,60845186178,46496522995,6646313704]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r502,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r533,lpf2fb06bcb7r534],[5,15133803375,6539152730,192817112551,52546730240,170249557525,22796302765,50,13486873420,20191048000,42359764280,102402768635,3477069855,-96867380730,19172723181,21730423635,24588819049,26441727546]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r502,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r535,lpf2fb06bcb7r536,lpf2fb06bcb7r55,lpf2fb06bcb7r334],[46,139230991050,60160205116,299355217152,303446072270,1536553789730,460,124079235464,185757641600,404866470686,151723105135,-622560402338,68941253114,199919897442,470837297203,23590219416,1540644777328,929661369190]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r502,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r537,lpf2fb06bcb7r55,lpf2fb06bcb7r421,lpf2fb06bcb7r538],[12,36321128100,15693966552,480941565394,224467428772,367766267614,112233732386,120,32368496208,48458515200,294944282822,-257070532801,55850063254,52153016724,470783417,401907333216,-193402394316,-257541316218]⟩]
private theorem lpf2fb06bcb7k19:FQ.allOk 17 lpf2fb06bcb7c19=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c20:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r431,lpf2fb06bcb7r502,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r537,lpf2fb06bcb7r398,lpf2fb06bcb7r513],[12,36321128100,15693966552,480941565394,193402394316,224467428772,367766267614,112233732386,120,32368496208,401907333216,294944282822,-257070532801,55850063254,52153016724,470783417,48458515200,257541316218]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r502,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r539,lpf2fb06bcb7r540],[4,12107042700,5231322184,117606853276,136199646020,18237042212,40,10789498736,16152838400,33887811424,159394489049,42037384192,2781655884,-36669467308,30832633373,17384338908,81648874552,159121148693]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r502,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r541,lpf2fb06bcb7r542],[8,24214085400,10462644368,151138938168,84074768384,272399292040,36474084424,80,21578997472,32305676800,67775622848,114666791718,5563311768,-130398990119,20840829470,34768677816,49177638098,57060055503]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r502,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r543],[6,18160564050,7846983276,180587649168,158036351690,110350580718,3786102712,129649401282,60,16184248104,24229257600,66984555536,145118224326,55175299359,-127358307858,27454248210,26076508362,1412350251]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r520,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r502,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r544,lpf2fb06bcb7r545],[24,72642256200,31387933104,1759545806928,2187938222144,959999928000,533742015976,240,64736992416,96917030400,267938222144,1228719903714,480000000000,-833556734637,239466394122,104306033448,64824700641,383298802842]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r520,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r502,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r546,lpf2fb06bcb7r547],[21,63561974175,27464441466,1798901383626,1914445944376,839999937000,467024263979,210,56644868364,84802401600,234445944376,1156160791551,420000000000,-769877580708,225739270017,91267779267,64824700641,416417328288]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r520,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r502,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r529,lpf2fb06bcb7r530,lpf2fb06bcb7r548],[12,36321128100,15693966552,1359772867464,1093969111072,266871007988,120,32368496208,48458515200,133969111072,21608233547,635968185404,479999964000,240000000000,-427582484092,119733197061,52153016724,213257634968]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r551,lpf2fb06bcb7r55],[12,36321128100,52153016724,30161902168,138628838940,480000000000,120,109052944310,305739318396,593734933748,1943047282284,78222371136,1730351612356,-323951765019,15693966552,32368496208,81015469632,240253310400]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r551,lpf2fb06bcb7r552],[64,193712683200,278149422528,66442085617,1548744184873,2560000000000,640,28452348443,1338255685686,1077697708744,2888347195956,9414392092976,8444444910288,-1500123959224,83701154944,144179631333,318273110932,644804766936]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r553,lpf2fb06bcb7r554],[2,6053521350,8692169454,52214511434,282889579874,256716686658,80000000000,20,5394749368,16943905712,22390738958,55623060530,22307245376,58215962358,-12600050211,2615661092,8076419200,7064337274]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r555,lpf2fb06bcb7r556,lpf2fb06bcb7r55],[18,54481692150,78229525086,1276188028428,801937070514,720000000000,180,30380801112,1521937016514,484128503214,1393436043954,1179153249222,-222602049899,23540949828,18171943200,81116754934,180189982800,421141567824]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r553,lpf2fb06bcb7r555,lpf2fb06bcb7r513,lpf2fb06bcb7r557],[6,18160564050,26076508362,1258706141745,240000000000,60,16184248104,152495151408,1498706123745,332331483507,928886113425,638044684212,-115032950156,7846983276,24229257600,364970985793,779387780907,695095195707]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r556,lpf2fb06bcb7r558],[18,54481692150,78229525086,78718031650,801937070514,1521937016514,720000000000,180,30380801112,421141567824,484128503214,1393436043954,1179153249222,-222602049899,23540949828,18171943200,99073227866,81116754934]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r558,lpf2fb06bcb7r559,lpf2fb06bcb7r55],[18,54481692150,78229525086,78718031650,801937070514,1521937016514,720000000000,180,30380801112,484128503214,1393436043954,1179153249222,-222602049899,23540949828,18171943200,81116754934,99073227866,421141567824]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r560,lpf2fb06bcb7r513],[4,12107042700,17384338908,12986409537,218766615359,378766603359,160000000000,40,6751289136,93587015072,121103570981,350210831679,289072973694,-53973608585,5231322184,4038209600,516159067,40558377467]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r561,lpf2fb06bcb7r562,lpf2fb06bcb7r55],[18,54481692150,78229525086,78718031650,801937070514,1521937016514,720000000000,180,30380801112,484128503214,1393436043954,1179153249222,-222602049899,23540949828,18171943200,81116754934,99073227866,421141567824]⟩]
private theorem lpf2fb06bcb7k20:FQ.allOk 17 lpf2fb06bcb7c20=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c21:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r563,lpf2fb06bcb7r513],[4,12107042700,17384338908,12986409537,218766615359,378766603359,160000000000,40,6751289136,93587015072,121103570981,350210831679,289072973694,-53973608585,5231322184,4038209600,516159067,40558377467]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r564,lpf2fb06bcb7r565,lpf2fb06bcb7r55],[12,36321128100,52153016724,534624713676,850792018952,480000000000,120,20253867408,163832658724,322752335476,928957362636,786102166148,-161920825755,15693966552,12114628800,81116754934,120126655200,280761045216]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r564,lpf2fb06bcb7r513],[12,36321128100,52153016724,36378433276,654751368876,1134751332876,480000000000,120,20253867408,280761045216,362794553876,1049084017836,866186602948,-161920825755,15693966552,12114628800,1032318134,120126655200]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r566,lpf2fb06bcb7r567],[20,60535213500,86921694540,720861110708,1204349746648,800000000000,200,20486625616,147131811744,169379492316,781588523980,2385424726132,2009823327644,-376026603437,26156610920,33460868064,72492903898,53079280256]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r568,lpf2fb06bcb7r569],[2,6053521350,8692169454,52214511434,282889579874,256716686658,80000000000,20,5394749368,16943905712,22390738958,55623060530,22307245376,58215962358,-12600050211,2615661092,8076419200,7064337274]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r570,lpf2fb06bcb7r571,lpf2fb06bcb7r55],[18,54481692150,78229525086,801937070514,1276188028428,720000000000,180,30380801112,245748988086,484128503214,1573626026754,1539533214822,-282665377499,23540949828,18171943200,519516521066,159136555466,421141567824]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r570,lpf2fb06bcb7r513],[8,24214085400,34768677816,23392023739,435984753517,755984729517,320000000000,80,13502578272,187174030144,241690982895,699389345224,578145947388,-107947217170,10462644368,8076419200,1032318134,79568277733]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r572,lpf2fb06bcb7r573],[54,163445076450,234688575258,5176313204780,3248094347190,2160000000000,540,91142403336,421141567824,4986952617366,1592766032250,4601449699686,3818220792882,-714599657233,70622849484,54515829600,56176234658,63252145918]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r574,lpf2fb06bcb7r575],[54,163445076450,234688575258,5176313204780,3248094347190,2160000000000,540,91142403336,421141567824,4986952617366,1592766032250,4601449699686,3818220792882,-714599657233,70622849484,54515829600,56176234658,63252145918]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r576,lpf2fb06bcb7r577],[36,108963384300,156459050172,3301072177432,2165396231460,1440000000000,360,60761602224,280761045216,3324635078244,1061844021500,3067633133124,2545480528588,-485762477265,47081899656,36343886400,56176234658,79618920384]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r578],[12,36321128100,52153016724,1175259038688,946503682452,480000000000,120,20253867408,93587015072,1108211692748,335222595614,994456260379,56176234658,867218921082,-161920825755,15693966552,12114628800,1548477201]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r579,lpf2fb06bcb7r580,lpf2fb06bcb7r55],[18,54481692150,78229525086,1600655048164,801937070514,720000000000,180,30380801112,1521937016514,484128503214,1492509271820,1179153249222,-222602049899,23540949828,18171943200,81116754934,198146455732,421141567824]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r431,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r512,lpf2fb06bcb7r581,lpf2fb06bcb7r513],[4,12107042700,17384338908,12986409537,218766615359,378766603359,160000000000,40,6751289136,93587015072,121103570981,350210831679,289072973694,-53973608585,5231322184,4038209600,516159067,40558377467]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r582,lpf2fb06bcb7r583,lpf2fb06bcb7r584],[20,60535213500,86921694540,12201030639244,6980821769204,800000000000,200,334922777680,803187779730,3746805874160,3745027181500,7855382334300,-1472068917185,26156610920,254158585680,2273402935880,147162424562,240377355444]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r582,lpf2fb06bcb7r585,lpf2fb06bcb7r494],[12,36321128100,52153016724,587582446652,159386976036,480000000000,120,79233720045,81146631042,319693452018,53791242046,4031814596,-266802939,15693966552,30775204845,79159880940,32368496208,106737030410]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r473,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r582,lpf2fb06bcb7r583,lpf2fb06bcb7r586],[4,12107042700,17384338908,469111813208,386579460976,80125785148,160000000000,40,66984555536,108354893648,107999155116,289063904492,-54036427993,5231322184,50831717136,134177446584,5394749368,385985650]⟩]
private theorem lpf2fb06bcb7k21:FQ.allOk 17 lpf2fb06bcb7c21=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c22:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r588,lpf2fb06bcb7r334,lpf2fb06bcb7r589],[4,12107042700,17384338908,815600963746,160000000000,40,66984555536,385985650,121036216972,350071589060,289063904492,-54036427993,5231322184,50831717136,186949068826,5394749368,454844044186,40910431824]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r590,lpf2fb06bcb7r582,lpf2fb06bcb7r591],[4,12107042700,17384338908,634046638288,160000000000,40,66984555536,385985650,107999155116,289063904492,-54036427993,5231322184,50831717136,247467177312,273289718728,80125785148,134177446584,5394749368]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r593,lpf2fb06bcb7r594],[28,84749298900,121690372356,280,468891888752,1870864609810,-54324849844,2057783774144,8633944556708,-1791364985205,36619255288,355822019952,4006917767960,144345892598,1120000000000,9457610571916,1389134076136,213165294044]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r595],[8,24214085400,34768677816,426330588088,80,133969111072,1619510550,-106877940260,161607633096,578805840384,-108327117761,10462644368,101663434272,535789950720,10789498736,320000000000,509617138952,1017047100]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r502,lpf2fb06bcb7r518,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r596,lpf2fb06bcb7r597,lpf2fb06bcb7r598,lpf2fb06bcb7r554],[1,3026760675,4346084727,114402709472,37302628316,10,16746138884,8692169454,-13486873420,1307830546,12707929284,66973743840,1348687342,40000000000,15178821,101004770685,20440037091,26528305601]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r598,lpf2fb06bcb7r555],[2,6053521350,8692169454,107599694122,20,33492277768,-26973746840,40401908274,144192936546,-26929545909,2615661092,25415858568,133947487680,2697374684,80000000000,127404284738,508523550,863195900]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r599,lpf2fb06bcb7r600,lpf2fb06bcb7r555],[18,54481692150,78229525086,180,301430499912,-242763721560,686416256832,2588932758378,-457565301425,23540949828,228742727112,1205527389120,24276372156,720000000000,2760633974472,1613995411830,318222370416,438167539588]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r601,lpf2fb06bcb7r602],[4,12107042700,17384338908,133717540296,149210513264,40,66984555536,385985650,350071589060,289063904492,-54036427993,5231322184,50831717136,267894975360,5394749368,160000000000,404019082740,242072433944]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r599,lpf2fb06bcb7r603,lpf2fb06bcb7r604],[6,18160564050,26076508362,149289336160,13223360200,60,100476833304,-123154499084,45355331560,44710719462,-16143956031,7846983276,76247575704,239999982000,240000000000,64042218246,16184248104,123154499084]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r605,lpf2fb06bcb7r606],[28,84749298900,121690372356,280,468891888752,1870864609810,-54324849844,2057783774144,8633944556708,-1791364985205,36619255288,355822019952,4006917767960,144345892598,1120000000000,9457610571916,1389134076136,213165294044]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r605,lpf2fb06bcb7r607,lpf2fb06bcb7r494],[1,3026760675,4346084727,73492277648,37302628316,10,16746138884,-3259265464,11747867637,9185183684,1307830546,12707929284,66973743840,1348687342,40000000000,10227607956,101004770685,75551139195]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r502,lpf2fb06bcb7r518,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r608,lpf2fb06bcb7r609,lpf2fb06bcb7r554],[1,3026760675,4346084727,114402709472,37302628316,10,16746138884,15178821,8707348275,-13486873420,1307830546,12707929284,66973743840,1348687342,40000000000,101004770685,20455215912,26513126780]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r609,lpf2fb06bcb7r586],[1,3026760675,4346084727,53799847061,10,16746138884,-13486873420,20200954137,72096468273,-13572672442,1307830546,12707929284,66973743840,1348687342,40000000000,63702142369,254261775,647396925]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r555,lpf2fb06bcb7r610,lpf2fb06bcb7r611],[24,72642256200,104306033448,240,401907333216,158988090819,484822899288,2056165462218,-377462921519,31387933104,304990302816,1607369852160,32368496208,960000000000,1528851416856,269695638655,482673052899,319747941066]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r612,lpf2fb06bcb7r586],[8,24214085400,34768677816,426330588088,80,133969111072,-106877940260,161607633096,578805840384,-108327117761,10462644368,101663434272,535789950720,10789498736,320000000000,509617138952,1017047100,1619510550]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r613,lpf2fb06bcb7r612,lpf2fb06bcb7r614],[38,115016905650,165151219626,380,636353277592,184307234133,767636257206,3390443134506,-620124262293,49697560748,482901312792,2545002265920,51250118996,1520000000000,2420681410022,269695638655,696808424093,371419754027]⟩]
private theorem lpf2fb06bcb7k22:FQ.allOk 17 lpf2fb06bcb7c22=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c23:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r593,lpf2fb06bcb7r586,lpf2fb06bcb7r615],[28,84749298900,121690372356,280,468891888752,-54324849844,2057783774144,8633944556708,-1791364985205,36619255288,355822019952,4006917767960,144345892598,1120000000000,9457610571916,1389134076136,1870864609810,213165294044]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r616,lpf2fb06bcb7r617,lpf2fb06bcb7r618],[8,24214085400,34768677816,577383570392,267226770040,80,133969111072,-139246436468,10554650792,-90143081248,34633740491,10462644368,101663434272,319999976000,320000000000,139246436468,21578997472,187196717330]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r593,lpf2fb06bcb7r564],[8,24214085400,34768677816,426330588088,80,133969111072,-106877940260,161607633096,578805840384,-108327117761,10462644368,101663434272,535789950720,10789498736,320000000000,509617138952,1017047100,1619510550]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r593,lpf2fb06bcb7r613,lpf2fb06bcb7r619],[40,121070427000,173843389080,400,669845555360,-1476466190,808038165480,3217016164086,-594117157041,52313221840,508317171360,2678949753600,53947493680,1600000000000,2548085694760,537998470610,322986962166,742839508054]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r620,lpf2fb06bcb7r621],[18,54481692150,78229525086,180,28559489390,301430499912,-173390150544,226531625394,888141374658,-174100070805,23540949828,228742727112,919932495220,9996627461,720000000000,1317995498982,168441817350,66458452026]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r622,lpf2fb06bcb7r623],[6,18160564050,26076508362,60,14578142630,100476833304,40840383402,51230640198,223207420086,-45893406135,7846983276,76247575704,256061036740,803052737,240000000000,469681709994,86497149450,34292768142]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r624,lpf2fb06bcb7r625],[10,30267606750,43460847270,47389411122,100,26973746840,167461388840,-149781673429,72535556538,173242864944,-43360759914,13078305460,127079292840,399999970000,400000000000,798863904730,43236278194,133519142075]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r626,lpf2fb06bcb7r618],[40,121070427000,173843389080,2325863917688,400,107894987360,669845555360,-599126693716,290142226152,692971459776,-39923897581,52313221840,508317171360,1599999880000,1600000000000,3195455618920,707021681076,801114852450]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r627,lpf2fb06bcb7r628,lpf2fb06bcb7r629],[12,36321128100,52153016724,30596736780,400840155060,120,200953666608,-139246436468,15831976188,4031814596,-266802939,15693966552,152495151408,479999964000,480000000000,139246436468,32368496208,106737030410]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r630,lpf2fb06bcb7r566],[4,12107042700,17384338908,215199388244,40,66984555536,-53608477980,80803816548,289063904492,-54036427993,5231322184,50831717136,267894975360,5394749368,160000000000,254808569476,339015700,385985650]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r566,lpf2fb06bcb7r631,lpf2fb06bcb7r632],[28,84749298900,121690372356,280,468891888752,-54324849844,2057783774144,8633944556708,-1791364985205,36619255288,355822019952,4006917767960,144345892598,1120000000000,9457610571916,1870864609810,1389134076136,213165294044]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r631,lpf2fb06bcb7r633,lpf2fb06bcb7r634],[1,3026760675,4346084727,73492277648,37302628316,10,16746138884,-3259265464,11747867637,9185183684,1307830546,12707929284,66973743840,1348687342,40000000000,10227607956,101004770685,75551139195]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r635,lpf2fb06bcb7r636],[4,12107042700,17384338908,214135371194,40,66984555536,-53947493680,80803816548,289449890142,-54036427993,5231322184,50831717136,267894975360,5394749368,160000000000,254808569476,532008525,578978475]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r637,lpf2fb06bcb7r638],[2,6053521350,8692169454,108526059682,20,33492277768,-26881436120,40401908274,144377557986,-26960316149,2615661092,25415858568,133947487680,2697374684,80000000000,127404284738,323902110,231591390]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r634,lpf2fb06bcb7r639],[492,1489166252100,2138273685684,4920,1075996941220,8239100330928,-4872247685588,4774084117548,18338909192996,-3418489819479,643452628632,6252301207728,22191112557080,125555701654,19680000000000,37797435692868,2104517647490,4692687610268]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r640],[44,133177469700,191227727988,2346343805134,440,847539250,736830110896,-588337194980,884773793628,3166142321412,-591858090173,57544544024,559148888496,2938369336460,58918473423,1760000000000,2807979499736,2550763650]⟩]
private theorem lpf2fb06bcb7k23:FQ.allOk 17 lpf2fb06bcb7c23=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c24:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r564,lpf2fb06bcb7r641],[60,181605640500,260765083620,600,161842481040,1004768333040,161842481040,435213339228,1039457189664,-325018976775,78469832760,762475757040,251111403308,2651111223308,2400000000000,4290960621764,389126503746,2121065043228]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r622,lpf2fb06bcb7r642],[4,12107042700,17384338908,215293328144,40,66984555536,-53368515205,80803816548,289449890142,-54036427993,5231322184,50831717136,267894975360,5394749368,160000000000,254808569476,46969950,578978475]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r621,lpf2fb06bcb7r586,lpf2fb06bcb7r643],[28,84749298900,121690372356,280,468891888752,-54324849844,2057783774144,8633944556708,-1791364985205,36619255288,355822019952,4006917767960,144345892598,1120000000000,9457610571916,1389134076136,1870864609810,213165294044]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r644,lpf2fb06bcb7r645,lpf2fb06bcb7r618],[8,24214085400,34768677816,577383570392,267226770040,80,133969111072,-139246436468,10554650792,-90143081248,34633740491,10462644368,101663434272,319999976000,320000000000,139246436468,21578997472,187196717330]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r621,lpf2fb06bcb7r564],[8,24214085400,34768677816,426330588088,80,133969111072,-106877940260,161607633096,578805840384,-108327117761,10462644368,101663434272,535789950720,10789498736,320000000000,509617138952,1017047100,1619510550]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r6,lpf2fb06bcb7r646,lpf2fb06bcb7r647,lpf2fb06bcb7r618],[8,24214085400,34768677816,577383570392,267226770040,80,133969111072,-139246436468,10554650792,-90143081248,34633740491,10462644368,101663434272,319999976000,320000000000,139246436468,21578997472,187196717330]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r648,lpf2fb06bcb7r649,lpf2fb06bcb7r618],[1,3026760675,4346084727,114402709472,37302628316,10,16746138884,-3259265464,11747867637,11742085673,1307830546,12707929284,66973743840,1348687342,40000000000,10227607956,101004770685,90892551129]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r564,lpf2fb06bcb7r650,lpf2fb06bcb7r651],[4,12107042700,17384338908,133717540296,149210513264,40,66984555536,350071589060,289063904492,-54036427993,5231322184,50831717136,267894975360,5394749368,160000000000,385985650,404019082740,242072433944]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r652,lpf2fb06bcb7r653],[12,36321128100,52153016724,1130690773240,2215610335020,480000000000,120,200953666608,109052944310,2695610299020,671957304884,2099492024556,1730351612356,-323951765019,15693966552,152495151408,78222371136,32368496208]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r481,lpf2fb06bcb7r501,lpf2fb06bcb7r654],[108,326890152900,141245698968,469377150516,16480374216968,13555760023596,4320000000000,1080,267087208272,1124957807648,194633908033,14387668327532,1839060601332,4780457492620,590783391104,4177443624932,778868218995,24229257600]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r501,lpf2fb06bcb7r401,lpf2fb06bcb7r582,lpf2fb06bcb7r583],[4,12107042700,5231322184,17384338908,469111813208,386579460976,80125785148,160000000000,40,66984555536,49191091459,108354893648,107999155116,289063904492,54036427993,50831717136,134177446584,5394749368]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r501,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r588],[132,399532409100,172633632072,573683183964,22372580077886,5280000000000,1320,2542617750,2210490332688,1610592929397,10444718172656,-1765011584940,2654321380884,9498426964236,1775574270519,1677446665488,1629610163276,176755420269]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r501,lpf2fb06bcb7r401,lpf2fb06bcb7r652,lpf2fb06bcb7r653],[12,36321128100,15693966552,52153016724,1130690773240,2215610335020,480000000000,120,200953666608,417310742777,2695610299020,671957304884,2099492024556,1730351612356,323951765019,152495151408,78222371136,32368496208]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r481,lpf2fb06bcb7r655],[4,12107042700,5231322184,17384338908,617862396184,565779159748,160000000000,40,10789498736,16152838400,33887811424,16911529564,513433373316,44781477916,111246121060,44614490752,116431924716,21667931785]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r656,lpf2fb06bcb7r657,lpf2fb06bcb7r658],[60,78469832760,260765083620,2960226907896,1631208125936,54809230132,1279545809808,600,161842481040,242292576000,669845555360,201755179875,1120454010192,560227095096,-1284881880588,-1655385487776,-181605640500,278779532853]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r656,lpf2fb06bcb7r657,lpf2fb06bcb7r659,lpf2fb06bcb7r397],[60,260765083620,2960226907896,1631208125936,54809230132,1279545809808,600,161842481040,242292576000,669845555360,1445479782,1120454010192,560227095096,-1284881880588,-1655385487776,-181605640500,278779532853,78469832760]⟩]
private theorem lpf2fb06bcb7k24:FQ.allOk 17 lpf2fb06bcb7c24=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c25:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r656,lpf2fb06bcb7r657,lpf2fb06bcb7r660,lpf2fb06bcb7r512],[12,15693966552,52153016724,1171129766152,934115864844,480000000000,120,20253867408,93587015072,1398133609,1108211692748,336254913748,996004737580,53079280256,829865474848,-36321128100,161920825755,12114628800]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r518,lpf2fb06bcb7r656,lpf2fb06bcb7r657,lpf2fb06bcb7r660,lpf2fb06bcb7r401,lpf2fb06bcb7r582,lpf2fb06bcb7r583],[4,5231322184,17384338908,469111813208,386579460976,80125785148,160000000000,40,66984555536,486984339,108354893648,107999155116,276956861792,-12107042700,54036427993,50831717136,134177446584,5394749368]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r656,lpf2fb06bcb7r657,lpf2fb06bcb7r660,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r588,lpf2fb06bcb7r334],[44,57544544024,191227727988,9198313054738,1760000000000,440,847539250,736830110896,4509288479,-588337194980,884773793628,3032964851712,-133177469700,591858090173,559148888496,2283989749868,58918473423,5222359086328]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r656,lpf2fb06bcb7r657,lpf2fb06bcb7r660,lpf2fb06bcb7r401,lpf2fb06bcb7r652,lpf2fb06bcb7r653],[12,15693966552,52153016724,1130690773240,2215610335020,480000000000,120,200953666608,55408446697,2695610299020,671957304884,2099492024556,1694030484256,-36321128100,323951765019,152495151408,78222371136,32368496208]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r520,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r499,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r661,lpf2fb06bcb7r662],[60,78469832760,260765083620,2960226907896,1631208125936,54809230132,1279545809808,600,161842481040,242292576000,669845555360,181605640500,2857830033,1120454010192,560227095096,-1284881880588,-1655385487776,278779532853]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r522,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r427,lpf2fb06bcb7r663,lpf2fb06bcb7r523,lpf2fb06bcb7r525,lpf2fb06bcb7r526,lpf2fb06bcb7r664,lpf2fb06bcb7r665,lpf2fb06bcb7r397,lpf2fb06bcb7r528],[60,1839772897704,1631208125936,1120454010192,54809230132,1279545809808,600,161842481040,242292576000,669845555360,181605640500,63313213560,560227095096,-1284881880588,-1655385487776,278779532853,78469832760,260765083620]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r549,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r661,lpf2fb06bcb7r666],[4,5231322184,17384338908,617862396184,565779159748,160000000000,40,10789498736,16152838400,33887811424,12107042700,3273151597,513433373316,44781477916,111246121060,44614490752,104324882016,21667931785]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r469,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r400,lpf2fb06bcb7r499,lpf2fb06bcb7r471,lpf2fb06bcb7r472,lpf2fb06bcb7r473,lpf2fb06bcb7r516,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r667],[12,15693966552,52153016724,666386590340,560227097496,478932788244,120,32368496208,9145377669,39313137531,107760352718,2608865588,12240184460,186920197658,533605878,-108293958596,185853021902,33712262512]⟩]
private theorem lpf2fb06bcb7k25:FQ.allOk 17 lpf2fb06bcb7c25=true:=by decide +kernel
@[reducible] private noncomputable def lpf2fb06bcb7c26:List FQ.C:=[⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r522,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r427,lpf2fb06bcb7r523,lpf2fb06bcb7r524,lpf2fb06bcb7r473,lpf2fb06bcb7r484,lpf2fb06bcb7r528,lpf2fb06bcb7r668,lpf2fb06bcb7r669,lpf2fb06bcb7r670],[60,181605640500,3520454002992,1631208125936,615036325228,1839772904904,560227095096,600,161842481040,242292576000,669845555360,891794293509,1473779847276,1120454010192,1115118131412,260765083620,78469832760,242750637387,321220470147]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r522,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r427,lpf2fb06bcb7r523,lpf2fb06bcb7r524,lpf2fb06bcb7r473,lpf2fb06bcb7r484,lpf2fb06bcb7r671,lpf2fb06bcb7r672,lpf2fb06bcb7r673,lpf2fb06bcb7r670],[60,181605640500,3520454002992,1631208125936,615036325228,1839772904904,560227095096,600,161842481040,242292576000,669845555360,988278572502,1473779847276,1120454010192,1115118131412,260765083620,60455386527,78469832760,321220470147]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r522,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r427,lpf2fb06bcb7r523,lpf2fb06bcb7r524,lpf2fb06bcb7r473,lpf2fb06bcb7r484,lpf2fb06bcb7r668,lpf2fb06bcb7r671,lpf2fb06bcb7r674,lpf2fb06bcb7r670],[60,181605640500,3520454002992,1631208125936,615036325228,1839772904904,560227095096,600,161842481040,242292576000,669845555360,927823185975,1473779847276,1120454010192,1115118131412,78469832760,242750637387,18014446233,321220470147]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r408,lpf2fb06bcb7r172,lpf2fb06bcb7r415,lpf2fb06bcb7r522,lpf2fb06bcb7r388,lpf2fb06bcb7r389,lpf2fb06bcb7r396,lpf2fb06bcb7r391,lpf2fb06bcb7r403,lpf2fb06bcb7r427,lpf2fb06bcb7r663,lpf2fb06bcb7r523,lpf2fb06bcb7r484,lpf2fb06bcb7r528,lpf2fb06bcb7r668,lpf2fb06bcb7r671,lpf2fb06bcb7r675,lpf2fb06bcb7r670],[60,2399999992800,1631208125936,1120454010192,615036325228,1839772904904,560227095096,600,161842481040,242292576000,669845555360,181605640500,2547179781285,1115118131412,18014446233,78469832760,242750637387,1655385487776,321220470147]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r172,lpf2fb06bcb7r388,lpf2fb06bcb7r396,lpf2fb06bcb7r498,lpf2fb06bcb7r499,lpf2fb06bcb7r676,lpf2fb06bcb7r677,lpf2fb06bcb7r473,lpf2fb06bcb7r518,lpf2fb06bcb7r550,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r568,lpf2fb06bcb7r678,lpf2fb06bcb7r679],[12,36321128100,52153016724,5446861557895,480000000000,120,32368496208,101663434272,427478174735,427478174735,1967778294683,528446292822,964354948235,1276089368424,-230065900312,15693966552,48458515200,364970985793,1025219405621]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r502,lpf2fb06bcb7r518,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r555,lpf2fb06bcb7r681,lpf2fb06bcb7r682,lpf2fb06bcb7r683],[6,18160564050,26076508362,737763394216,60,100476833304,606028624110,52153016724,-203515926603,7846983276,76247575704,256973812160,658816275200,8092124052,240000000000,324218567958,122640222546,606028624110,728623310193]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r620,lpf2fb06bcb7r684,lpf2fb06bcb7r685],[78,236087332650,338994608706,7465160267344,780,1306198832952,7878372113430,2107141481712,5639062051494,-1052841878151,102010782588,991218484152,2277777629348,7501729648868,105197612676,3120000000000,4719254504958,3473870850,7878372113430]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r564,lpf2fb06bcb7r686,lpf2fb06bcb7r687],[12,36321128100,52153016724,1148486194976,120,200953666608,1212057248220,323997465348,867191713476,-162109283979,15693966552,152495151408,350427327592,1154112253672,16184248104,480000000000,1157956950,1212057248220,726217301832]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r627,lpf2fb06bcb7r564,lpf2fb06bcb7r688],[12,36321128100,52153016724,1148486194976,120,200953666608,1212057248220,323997465348,867191713476,-162109283979,15693966552,152495151408,350427327592,1154112253672,16184248104,480000000000,726217301832,1157956950,1212057248220]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r566,lpf2fb06bcb7r689,lpf2fb06bcb7r690],[12,36321128100,52153016724,1148486194976,120,200953666608,1212057248220,323997465348,867191713476,-162109283979,15693966552,152495151408,350427327592,1154112253672,16184248104,480000000000,1157956950,1212057248220,726217301832]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r566,lpf2fb06bcb7r691,lpf2fb06bcb7r692],[12,36321128100,52153016724,1148486194976,120,200953666608,1212057248220,-39111185568,140974411644,-162109283979,15693966552,152495151408,350427327592,1154112253672,16184248104,480000000000,727375258782,1212057248220,1089325952748]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r25,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r518,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r587,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r586,lpf2fb06bcb7r693,lpf2fb06bcb7r694],[12,36321128100,52153016724,1148486194976,120,200953666608,1212057248220,-39111185568,140974411644,-162109283979,15693966552,152495151408,350427327592,1154112253672,16184248104,480000000000,727375258782,1212057248220,1089325952748]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r680,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r693,lpf2fb06bcb7r564],[12,36321128100,52153016724,643225054832,120,200953666608,1695078500,-160147402540,242072433944,867191713476,-162109283979,15693966552,152495151408,803684926080,16184248104,480000000000,762730629928,1695078500,1157956950]⟩,⟨[lpf2fb06bcb7r468,lpf2fb06bcb7r386,lpf2fb06bcb7r470,lpf2fb06bcb7r408,lpf2fb06bcb7r396,lpf2fb06bcb7r400,lpf2fb06bcb7r677,lpf2fb06bcb7r518,lpf2fb06bcb7r490,lpf2fb06bcb7r481,lpf2fb06bcb7r491,lpf2fb06bcb7r397,lpf2fb06bcb7r401,lpf2fb06bcb7r334,lpf2fb06bcb7r592,lpf2fb06bcb7r6,lpf2fb06bcb7r1,lpf2fb06bcb7r695,lpf2fb06bcb7r642],[4,12107042700,17384338908,215308984794,40,66984555536,78283250,-53446798455,80819473198,289449890142,-54036427993,5231322184,50831717136,267894975360,5394749368,160000000000,254886852726,78283250,578978475]⟩]
private theorem lpf2fb06bcb7k26:FQ.allOk 18 lpf2fb06bcb7c26=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x474taltr5 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf2fb06bcb7k14 0 ζ h.q.hc h.q.hv.1 h.q.hr h.bi h.so h.cz h.pay.pos un ez ezr z0x0 z0x1 z0x2 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf2fb06bcb7k14 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d0x0 d1x0
    ·rcases step53 e (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf2fb06bcb7k14 2 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf2fb06bcb7k14 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re ut ez erz z0x0 z0x1 z0x2 d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 1 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 d0x0 d0x1 d0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d0x0 d0x1 d0x2 d0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpf2fb06bcb7k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor un av hmin ez ezr hz.hw z0x0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz um hmin ezr erz az hz.hw z0x0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut hmin ez z0x0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpf2fb06bcb7k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpf2fb06bcb7k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 re un hmin ezr z0x0 d1x2 d1x3 d2x0
     ·rcases splitMultiple53 hwke (by decide) (426) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut hmin ez erz z0x0 d1x0 d2x0 d3x0
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut ez hz.hw z0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ay ez erz z0x0 d1x0 d2x0 d4x0 d5x0
        ·rcases step53 a (690) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez hz.hw z0x0 d1x0 d2x0 d4x0 d6x0
         ·rcases splitMultiple53 hwke (by decide) (430) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d4x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (172) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.floor ut ez erz z0x0 d1x0 d2x0 d8x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin z0x0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin erz az z0x0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin erz z0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin hz.hw z0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut hmin ez z0x0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k16 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ez az hz.hw z0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut hmin ez ezr z0x0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut hmin ez z0x0 d0x0 d1x0 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor un av rb hmin ezr erz hz.hw z0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor un rb hmin ez ezr az hz.hw z0x0
  ·rcases h.cash67 with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exact False.elim (FQ.f5 lpf2fb06bcb7k3 0 h.q.hv.1 ez kwz d1x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lpf2fb06bcb7k0 1 d0x0 d4x0)
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ut hmin z0x0 d0x0 d1x0 d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut hmin z0x0 d0x0 d2x0 d3x0 d5x0 d6x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut ay hmin z0x0 d0x0 d1x0 d3x0 d4x1 d6x0 d7x0
          ·rcases step53 w (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut hmin z0x0 d0x0 d1x0 d3x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.cz h.pay.pos ut hmin ez z0x0 d0x0 d6x0 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.floor ut hmin ez z0x0 d0x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz ut hmin ez z0x0 d0x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.floor ut hmin ez z0x0 d0x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz ut hmin ez z0x0 d0x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz ut hmin ez z0x0 d0x0 d4x1 d4x2 d4x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 d2x0 d3x0 d3x3 d3x5 ve
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hmin z0x0 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 d2x0 d2x1 d3x0 d3x5 ve
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitMultiple53 hwke (by decide) (-1) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lpf2fb06bcb7k3 0 h.q.hv.1 ez kwz d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpf2fb06bcb7k15 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos hmin ez z0x0 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (FQ.f1 lpf2fb06bcb7k0 0 d0x0 d3x4)
    ·rcases splitMultiple53 hwke (by decide) (-1) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lpf2fb06bcb7k3 0 h.q.hv.1 ez kwz d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos uv uk hmin ez z0x0 d0x1 d1x0 d1x2 d2x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 9 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hmin ie gr her z0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 10 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hmin ie gr her z0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 11 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hmin ie ef gr her hw
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor um ut av cm hmin ie gr her hw z0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor um ut av cm hmin ie gr her hw z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie hk hX lmu wax0 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut hmin hg ie hk hL hX wax0 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie hk xmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hmin hg hk xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie hk lmu xmu wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut hmin hg ie hk lmu wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 12 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pos ut uk hmin ie hs g0x0 wax0 wax1 d0x0 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 13 ζ h.q.hc h.bi h.so h.cz h.pay.pos re ut hmin hk g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut hmin hk g0x0 wax0 wax1 d1x0 d2x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k17 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos re hmin hk g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·rcases splitGap53 h.modT (by decide) (1) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk hmin hk g0x0 wax0 wax1 d0x0 d1x1 d2x0 d2x2 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k18 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos uk ue hmin hk g0x0 wax0 wax1 d2x0 d3x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k18 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 hmin hk hs g0x0 wax0 wax1 d0x0 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hmin hk hX lmu xmu g0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 8 ζ h.q.he.2 h.bi h.so h.cz h.pay.pos re ut uk ue cm hmin ie hk lmu xmu g0x0 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pos ut av hmin hg ie la hw high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin hg ie la high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin hg la high.eq wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-101) with d0x0|d0x0
    ·rcases splitMultiple53 hkpe (by decide) (334) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
     ·rcases splitMultiple53 hgap (by decide) (309) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (335) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lpf2fb06bcb7k8 0 h.q.hv.1 h.q.ha h.b0 h.so ie d0x0 d2x0 d3x0)
       ·rcases splitMultiple53 hgre (by decide) (-102) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (2023) with d5x0|d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k19 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d2x0 d6x0 d7x0 d7x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d2x0 d6x1 d6x2
         ·rcases step53 G (2076) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 1 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pos ut av hg ie la high.eq wax0 wax1 d5x0 d6x0
          ·rcases splitMultiple53 hwke (by decide) (2024) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 0 high.eq g0x0 wax0 d4x0 d6x0 d7x0)
           ·rcases splitGap53 h.q.hp (by decide) (726) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 1 hg high.eq wax0 d4x0 d7x0 d8x0)
            ·rcases splitMultiple53 hgap (by decide) (312) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d8x0 d9x0
             ·rcases splitMultiple53 hgre (by decide) (-103) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d9x0 d10x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d3x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz h.pay.pos h.pay.pole.1 av hmin hg ie la high.eq wax0 wax1 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpf2fb06bcb7k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz hmin ie lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d2x0 d3x0
       ·rcases step53 r (1366) with d4x0|d4x0
        ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 2 h.q.hv.1 h.q.hv.2 hmin hg ie lm d3x2 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ie lm high.eq g0x0 wax0 wax1 d1x1 d2x0 d4x0
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 d2x0 d3x0
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d1x1 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 11 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie lm high.eq g0x0 wax0 wax1 d2x0 d3x0 d5x2 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d4x0 d6x0
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d4x0 d5x0)
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 4 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d4x0 d5x0 d6x0)
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d1x1 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d4x0 d8x2
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 5 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d7x0 d8x0)
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k20 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d1x1 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d7x0 d10x2
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d9x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 3 high.eq g0x0 wax0 d9x0 d10x0 d11x0)
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 7 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d11x0 d12x0)
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·rcases h.uCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4⟩
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d1x1 d11x0 d13x0 d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d11x0 d14x2
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 8 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d13x0 d14x0)
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 9 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 wax0 d15x0 d16x0)
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 0 g0x0 wax0 d15x0 d16x0 d17x0)
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 d1x1 d17x0 d18x0
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 d18x0 d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 10 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d19x0 d20x0)
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 4 h.q.he.2 hg high.eq wax0 d19x0 d20x0 d21x0)
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·rcases h.uCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4⟩
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d1x1 d21x0 d22x0 d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d21x0 d23x2
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 4 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor av yn ya ie high.eq high.w2 g0x0 wax0 wax1 d18x0 d22x0 d23x0
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 d1x1 d23x0 d24x0
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 11 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d24x0 d25x0)
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 d1x1 d25x0 d26x0
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 12 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d26x0 d27x0)
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 5 high.eq g0x0 wax0 d26x0 d27x0 d28x0)
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 d1x1 d28x0 d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d29x0
                   ·rcases h.uCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4⟩
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d1x1 d14x0 d15x0 d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d13x0 d16x2
    ·rcases step53 p (6773) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut av ie lm g0x0 wax0 wax1 d0x0 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k21 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d2x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lpf2fb06bcb7k0 1 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 0 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut hmin lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 1 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases splitMultiple53 hkpe (by decide) (582) with d5x0|d5x0
         ·rcases step53 p (2770) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 2 ζ h.q.hc h.q.hX h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d5x0 d6x0
          ·rcases step53 k (1768) with d7x0|d7x0
           ·rcases splitMultiple53 hkpe (by decide) (580) with d8x0|d8x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with d9x0|d9x0
             ·rcases splitMultiple53 hgap (by decide) (189) with d10x0|d10x0
              ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 13 h.q.hi ay hmin wax0 d0x1 d1x0 d7x0 d9x0 d10x0)
              ·rcases step53 p (2848) with d11x0|d11x0
               ·rcases splitMultiple53 hwke (by decide) (2370) with d12x0|d12x0
                ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 0 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d10x0 d11x0 d12x0)
                ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 1 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d7x0 d10x0 d11x0 d12x0)
               ·rcases step53 a (546) with d12x0|d12x0
                ·rcases splitMultiple53 htri (by decide) (454) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (190) with d14x0|d14x0
                  ·exact False.elim (FQ.f8 lpf2fb06bcb7k8 1 h.q.hi hmin hg high.eq d0x1 d1x0 d13x0 d14x0)
                  ·rcases step53 p (2874) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2369) with d16x0|d16x0
                    ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 2 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d14x0 d15x0 d16x0)
                    ·rcases splitMultiple53 hgre (by decide) (-452) with d17x0|d17x0
                     ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 14 high.eq high.w5 g0x0 wax0 d0x1 d1x0 d4x0 d7x0 d14x0 d17x0)
                     ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 3 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d15x0 d16x0 d17x0)
                   ·rcases splitMultiple53 htri (by decide) (451) with d16x0|d16x0
                    ·rcases splitMultiple53 hrp (by decide) (-192) with d17x0|d17x0
                     ·rcases step53 p (2900) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2368) with d19x0|d19x0
                       ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 4 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d17x0 d18x0 d19x0)
                       ·rcases splitMultiple53 hgre (by decide) (-449) with d20x0|d20x0
                        ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 5 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d7x0 d17x0 d18x0 d20x0)
                        ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 6 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d18x0 d19x0 d20x0)
                      ·rcases step53 k (1766) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (575) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 3 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d20x0
                        ·exact False.elim (FQ.f9 lpf2fb06bcb7k9 15 hmin high.eq high.w5 g0x0 wax0 d0x1 d1x0 d4x0 d19x0 d20x0)
                       ·rcases splitMultiple53 hwke (by decide) (2368) with d20x0|d20x0
                        ·rcases splitMultiple53 h4 (by decide) (768) with d21x0|d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut hg high.eq wax1 d0x0 d1x0 d2x3 d3x0 d17x0 d19x0 d20x0 d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 5 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d20x0 d21x0
                        ·rcases splitGap53 h.q.hp (by decide) (832) with d21x0|d21x0
                         ·rcases splitMultiple53 h4 (by decide) (768) with d22x0|d22x0
                          ·exact False.elim (FQ.f4 lpf2fb06bcb7k2 0 d20x0 d21x0 d22x0)
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 6 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d7x0 d20x0 d22x0
                         ·exact False.elim (FQ.f8 lpf2fb06bcb7k8 2 high.w5 g0x0 wax0 d0x1 d1x0 d4x0 d7x0 d17x0 d21x0)
                     ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 1 h.q.hi hmin hg d0x1 d1x0 d16x0 d17x0)
                    ·rcases splitMultiple53 h.hd (by decide) (128) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf2fb06bcb7k18 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d15x0 d16x0 d17x0
                     ·exact False.elim (FQ.f8 lpf2fb06bcb7k8 3 ie high.w5 g0x0 wax0 d0x1 d4x0 d7x0 d16x0 d17x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut hmin high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d12x0 d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d7x0 d11x0 d12x0
             ·rcases step53 p (2822) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 9 ζ h.q.hc h.q.hX h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d8x0 d10x0
              ·rcases step53 k (1767) with d11x0|d11x0
               ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 7 ya hmin high.eq high.w5 g0x0 wax0 d0x1 d1x0 d4x0 d9x0 d11x0)
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d8x0 d11x0 d12x0
                ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 8 ya ie high.eq high.w5 g0x0 wax0 d0x1 d4x0 d7x0 d9x0 d12x0)
            ·exact False.elim (FQ.f9 lpf2fb06bcb7k10 0 hmin high.eq high.w5 g0x0 wax0 d0x1 d1x0 d4x0 d7x0 d8x0)
           ·rcases splitMultiple53 hwke (by decide) (2373) with d8x0|d8x0
            ·rcases splitMultiple53 h4 (by decide) (768) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut hmin hg high.eq wax1 d0x0 d1x0 d2x3 d3x0 d7x0 d8x0 d9x0
             ·rcases splitMultiple53 hgre (by decide) (-455) with d10x0|d10x0
              ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 6 hg high.eq wax0 d8x0 d9x0 d10x0)
              ·rcases splitMultiple53 hkpe (by decide) (579) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (453) with d12x0|d12x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (191) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 5 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay hg high.eq wax1 d0x0 d0x1 d1x0 d2x3 d3x0 d9x0 d12x0 d13x0 d14x0
                  ·rcases splitMultiple53 htri (by decide) (450) with d15x0|d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (128) with d16x0|d16x0
                    ·exact False.elim (FQ.f4 lpf2fb06bcb7k2 1 wax0 d9x0 d16x0)
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 12 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d8x0 d16x0
                   ·rcases splitMultiple53 hkpe (by decide) (578) with d16x0|d16x0
                    ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 7 high.eq g0x0 wax0 d8x0 d14x0 d15x0 d16x0)
                    ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 8 h.q.he.2 hg high.eq wax0 d8x0 d14x0 d16x0)
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·exact False.elim (FQ.f4 lpf2fb06bcb7k2 1 wax0 d9x0 d14x0)
                  ·exact False.elim (FQ.f9 lpf2fb06bcb7k10 1 h.q.he.2 ya hg high.eq high.w5 wax0 d4x0 d8x0 d13x0 d14x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 13 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d9x0 d11x0 d12x0
               ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 9 h.q.he.2 hg high.eq wax0 d8x0 d10x0 d11x0)
            ·rcases splitMultiple53 hrp (by decide) (-188) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (581) with d10x0|d10x0
              ·rcases splitMultiple53 htri (by decide) (459) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpf2fb06bcb7k8 4 h.q.hi g0x0 wax0 d0x1 d1x0 d8x0 d11x0 d12x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 14 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d10x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k22 15 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d8x0 d10x0 d11x0
              ·rcases splitMultiple53 htri (by decide) (462) with d11x0|d11x0
               ·rcases splitGap53 h.q.hp (by decide) (837) with d12x0|d12x0
                ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 10 h.q.he.2 hg high.eq wax0 d10x0 d11x0 d12x0)
                ·rcases step53 p (2840) with d13x0|d13x0
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·exact False.elim (FQ.f4 lpf2fb06bcb7k2 2 g0x0 d9x0 d12x0 d14x0)
                  ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 9 high.eq high.w5 g0x0 wax0 d0x1 d1x0 d2x3 d4x0 d5x0 d13x0 d14x0)
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·exact False.elim (FQ.f4 lpf2fb06bcb7k2 2 g0x0 d9x0 d12x0 d14x0)
                  ·rcases step53 p (2910) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 0 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d5x0 d14x0 d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d10x0 d15x0 d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 2 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d5x0 d16x0
               ·exact False.elim (FQ.f9 lpf2fb06bcb7k10 2 h.q.hi high.eq g0x0 wax0 d0x1 d1x0 d5x0 d9x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 3 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d5x0 d8x0 d9x0
         ·rcases splitMultiple53 hgre (by decide) (-465) with d6x0|d6x0
          ·rcases splitMultiple53 hkpe (by decide) (583) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 4 ζ h.q.hc h.q.hX h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d6x0 d7x0
           ·rcases splitMultiple53 htri (by decide) (466) with d8x0|d8x0
            ·rcases splitMultiple53 hgap (by decide) (187) with d9x0|d9x0
             ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 11 h.q.he.2 hg high.eq wax0 d7x0 d8x0 d9x0)
             ·rcases splitMultiple53 hwke (by decide) (2384) with d10x0|d10x0
              ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 12 high.eq g0x0 wax0 d6x0 d9x0 d10x0)
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 6 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d3x0 d6x0 d10x0 d11x0
               ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 13 h.q.he.2 ya high.eq high.w5 d4x0 d8x0 d11x0)
            ·rcases splitMultiple53 hkpe (by decide) (584) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 5 ζ h.q.hc h.q.hX h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d8x0 d9x0
             ·rcases splitMultiple53 hgap (by decide) (187) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 6 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d4x0 d9x0 d10x0
              ·rcases splitMultiple53 hkpe (by decide) (585) with d11x0|d11x0
               ·exact False.elim (FQ.f9 lpf2fb06bcb7k10 3 h.q.hi high.eq g0x0 wax0 d0x1 d1x0 d8x0 d10x0 d11x0)
               ·rcases splitMultiple53 hgre (by decide) (-467) with d12x0|d12x0
                ·rcases splitMultiple53 hwke (by decide) (2389) with d13x0|d13x0
                 ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 14 high.eq g0x0 wax0 d10x0 d12x0 d13x0)
                 ·rcases splitMultiple53 hkpe (by decide) (586) with d14x0|d14x0
                  ·exact False.elim (FQ.f9 lpf2fb06bcb7k10 4 h.q.hi high.eq g0x0 wax0 d0x1 d1x0 d12x0 d13x0 d14x0)
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 7 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d4x0 d14x0 d15x0
                   ·rcases splitMultiple53 hrp (by decide) (-190) with d16x0|d16x0
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with d17x0|d17x0
                     ·rcases splitMultiple53 hgre (by decide) (-470) with d18x0|d18x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 7 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d3x0 d15x0 d17x0 d18x0
                      ·rcases splitMultiple53 hgap (by decide) (190) with d19x0|d19x0
                       ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 2 hg high.eq d15x0 d18x0 d19x0)
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 8 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d3x0 d12x0 d15x0 d20x0
                        ·rcases step53 p (2842) with d21x0|d21x0
                         ·rcases splitMultiple53 hwke (by decide) (2409) with d22x0|d22x0
                          ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 10 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d19x0 d21x0 d22x0)
                          ·rcases splitMultiple53 htri (by decide) (468) with d23x0|d23x0
                           ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 11 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d21x0 d22x0 d23x0)
                           ·rcases splitMultiple53 hwke (by decide) (2411) with d24x0|d24x0
                            ·exact False.elim (FQ.f7 lpf2fb06bcb7k5 15 h.q.he.2 high.eq g0x0 wax0 d19x0 d23x0 d24x0)
                            ·rcases splitMultiple53 h.hd (by decide) (130) with d25x0|d25x0
                             ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 0 high.eq g0x0 wax0 d19x0 d24x0 d25x0)
                             ·exact False.elim (FQ.f11 lpf2fb06bcb7k13 0 h.q.he.2 ay high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d17x0 d21x0 d25x0)
                         ·rcases splitMultiple53 h.hd (by decide) (130) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d12x0 d21x0 d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 9 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d18x0 d22x0
                     ·rcases splitMultiple53 hwke (by decide) (2410) with d18x0|d18x0
                      ·exact False.elim (FQ.f9 lpf2fb06bcb7k10 5 h.q.he.2 ya high.eq high.w5 g0x0 wax0 d4x0 d16x0 d17x0 d18x0)
                      ·rcases splitMultiple53 hgre (by decide) (-471) with d19x0|d19x0
                       ·rcases splitMultiple53 hwke (by decide) (2412) with d20x0|d20x0
                        ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 1 high.eq g0x0 wax0 d16x0 d19x0 d20x0)
                        ·rcases splitMultiple53 h.hd (by decide) (130) with d21x0|d21x0
                         ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 3 g0x0 wax0 d16x0 d20x0 d21x0)
                         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (285) with d22x0|d22x0
                          ·rcases splitMultiple53 hgre (by decide) (-475) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 9 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d3x0 d21x0 d22x0 d23x0
                           ·rcases splitMultiple53 hkpe (by decide) (595) with d24x0|d24x0
                            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (283) with d25x0|d25x0
                             ·rcases splitMultiple53 hgap (by decide) (192) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 10 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d3x0 d21x0 d25x0 d26x0
                              ·exact False.elim (FQ.f9 lpf2fb06bcb7k10 6 h.q.hi high.eq g0x0 wax0 d0x1 d1x0 d19x0 d24x0 d26x0)
                             ·rcases step53 p (2852) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 10 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d21x0 d24x0 d26x0
                              ·rcases step53 k (1809) with d27x0|d27x0
                               ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 12 ya high.eq high.w5 g0x0 wax0 d0x1 d1x0 d4x0 d21x0 d25x0 d27x0)
                               ·rcases splitMultiple53 h.hd (by decide) (131) with d28x0|d28x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d24x0 d27x0 d28x0
                                ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 13 h.q.he.1 ya ie high.eq high.w5 g0x0 wax0 d0x1 d24x0 d25x0 d28x0)
                            ·rcases splitMultiple53 hrp (by decide) (-192) with d25x0|d25x0
                             ·rcases splitMultiple53 htri (by decide) (474) with d26x0|d26x0
                              ·rcases splitGap53 h.q.hp (by decide) (857) with d27x0|d27x0
                               ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 2 h.q.he.2 hg high.eq wax0 d24x0 d26x0 d27x0)
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 12 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d26x0 d27x0
                              ·rcases splitMultiple53 hkpe (by decide) (596) with d27x0|d27x0
                               ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 3 high.eq g0x0 wax0 d23x0 d25x0 d26x0 d27x0)
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 13 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d23x0 d27x0
                             ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 4 hg high.eq d21x0 d23x0 d25x0)
                          ·rcases splitMultiple53 h.hd (by decide) (131) with d23x0|d23x0
                           ·rcases splitMultiple53 hgre (by decide) (-476) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 14 ζ h.q.hc h.q.hX h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d23x0 d24x0
                            ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 4 h.q.he.2 ya high.eq high.w5 d4x0 d22x0 d24x0)
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k23 15 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d23x0
                       ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 5 h.q.he.2 ya high.eq high.w5 d4x0 d17x0 d19x0)
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 0 ζ h.q.hc h.q.hX h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x1 d1x0 d3x0 d4x0 d15x0 d16x0
                ·rcases splitMultiple53 hgap (by decide) (188) with d13x0|d13x0
                 ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 6 h.q.he.2 hg high.eq wax0 d11x0 d12x0 d13x0)
                 ·rcases splitMultiple53 hwke (by decide) (2393) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 7 h.q.he.2 high.eq g0x0 wax0 d8x0 d13x0 d14x0)
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 8 high.eq g0x0 wax0 d12x0 d14x0 d15x0)
                   ·rcases splitMultiple53 hkpe (by decide) (589) with d16x0|d16x0
                    ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 9 high.eq g0x0 wax0 d8x0 d12x0 d15x0 d16x0)
                    ·rcases splitMultiple53 hgap (by decide) (191) with d17x0|d17x0
                     ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 5 hg high.eq d12x0 d15x0 d17x0)
                     ·rcases splitMultiple53 hkpe (by decide) (590) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 10 high.eq g0x0 wax0 d8x0 d12x0 d17x0 d18x0)
                      ·rcases splitMultiple53 hgap (by decide) (192) with d19x0|d19x0
                       ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 11 h.q.he.2 hg high.eq wax0 d12x0 d18x0 d19x0)
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 1 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d8x0 d19x0
          ·rcases splitGap53 h.q.hp (by decide) (838) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 12 h.q.he.2 hg high.eq wax0 d5x0 d6x0 d7x0)
           ·rcases splitMultiple53 hgap (by decide) (187) with d8x0|d8x0
            ·exact False.elim (FQ.f4 lpf2fb06bcb7k2 3 d6x0 d7x0 d8x0)
            ·rcases splitMultiple53 hwke (by decide) (2379) with d9x0|d9x0
             ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 13 high.eq g0x0 wax0 d7x0 d8x0 d9x0)
             ·rcases splitMultiple53 hkpe (by decide) (583) with d10x0|d10x0
              ·rcases step53 p (2814) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 14 high.eq g0x0 wax0 d8x0 d9x0 d12x0)
                ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 14 high.eq high.w5 g0x0 wax0 d0x1 d1x0 d2x3 d4x0 d10x0 d11x0 d12x0)
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 14 high.eq g0x0 wax0 d8x0 d9x0 d12x0)
                ·rcases step53 p (2884) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 2 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d10x0 d12x0 d13x0
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d5x0 d13x0 d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 4 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d10x0 d14x0
              ·rcases step53 p (2788) with d11x0|d11x0
               ·exact False.elim (FQ.f10 lpf2fb06bcb7k11 15 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d6x0 d8x0 d11x0)
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 14 high.eq g0x0 wax0 d8x0 d9x0 d12x0)
                ·rcases splitMultiple53 hgap (by decide) (189) with d13x0|d13x0
                 ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 6 hg high.eq d6x0 d12x0 d13x0)
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with d14x0|d14x0
                  ·rcases splitMultiple53 hgap (by decide) (190) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 11 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d3x0 d12x0 d14x0 d15x0
                   ·rcases step53 p (2858) with d16x0|d16x0
                    ·rcases splitMultiple53 hwke (by decide) (2389) with d17x0|d17x0
                     ·exact False.elim (FQ.f10 lpf2fb06bcb7k12 0 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d15x0 d16x0 d17x0)
                     ·rcases splitMultiple53 hgre (by decide) (-460) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2391) with d19x0|d19x0
                       ·exact False.elim (FQ.f7 lpf2fb06bcb7k6 15 high.eq g0x0 wax0 d15x0 d18x0 d19x0)
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with d20x0|d20x0
                        ·exact False.elim (FQ.f11 lpf2fb06bcb7k13 1 ay high.eq high.w5 g0x0 wax0 d0x1 d1x0 d2x3 d16x0 d18x0 d19x0 d20x0)
                        ·rcases splitMultiple53 h.hd (by decide) (129) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lpf2fb06bcb7k7 0 high.eq g0x0 wax0 d15x0 d19x0 d21x0)
                         ·exact False.elim (FQ.f11 lpf2fb06bcb7k13 2 h.q.he.2 ay high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d14x0 d16x0 d21x0)
                      ·exact False.elim (FQ.f10 lpf2fb06bcb7k12 1 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d16x0 d17x0 d18x0)
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d10x0 d16x0 d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 12 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut ay high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d14x0 d17x0
                  ·rcases step53 p (2832) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2390) with d16x0|d16x0
                    ·exact False.elim (FQ.f10 lpf2fb06bcb7k12 2 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d13x0 d15x0 d16x0)
                    ·rcases splitMultiple53 hgre (by decide) (-463) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2392) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lpf2fb06bcb7k7 1 high.eq g0x0 wax0 d13x0 d17x0 d18x0)
                      ·rcases splitMultiple53 h.hd (by decide) (129) with d19x0|d19x0
                       ·exact False.elim (FQ.f7 lpf2fb06bcb7k7 2 high.eq g0x0 wax0 d13x0 d18x0 d19x0)
                       ·exact False.elim (FQ.f10 lpf2fb06bcb7k12 3 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d6x0 d15x0 d19x0)
                     ·exact False.elim (FQ.f10 lpf2fb06bcb7k12 4 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d15x0 d16x0 d17x0)
                   ·rcases step53 k (1781) with d16x0|d16x0
                    ·exact False.elim (FQ.f10 lpf2fb06bcb7k12 5 ya high.eq high.w5 g0x0 wax0 d0x1 d1x0 d4x0 d12x0 d14x0 d16x0)
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d13x0 d16x0 d17x0
                     ·rcases step53 p (2868) with d18x0|d18x0
                      ·exact False.elim (FQ.f10 lpf2fb06bcb7k12 6 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d4x0 d6x0 d17x0 d18x0)
                      ·rcases step53 a (558) with d19x0|d19x0
                       ·rcases splitMultiple53 htri (by decide) (464) with d20x0|d20x0
                        ·rcases splitMultiple53 hgap (by decide) (192) with d21x0|d21x0
                         ·exact False.elim (FQ.f8 lpf2fb06bcb7k8 5 h.q.hi hg high.eq d0x1 d1x0 d17x0 d20x0 d21x0)
                         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf2fb06bcb7k26 13 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut ya high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d14x0 d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d17x0 d19x0 d20x0
                       ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 7 h.q.he.2 high.eq high.w5 d4x0 d6x0 d19x0)
        ·exact False.elim (FQ.f3 lpf2fb06bcb7k1 1 h.q.he.2 d0x1 d1x0 d4x0)
       ·exact False.elim (FQ.f4 lpf2fb06bcb7k2 4 h.q.he.2 h.bi d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 8 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av hmin ie lm high.eq high.w2 g0x0 wax0 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut hmin ie high.eq g0x0 wax0 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor ut hmin ie high.eq high.w5 g0x0 wax0 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor ut av hmin ie lm high.eq high.w2 g0x0 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin ie la high.eq g0x0 g0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k24 15 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin ie la high.eq g0x0 g0x1 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf2fb06bcb7k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av hmin ie lm high.eq high.w2 g0x0 g0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 1 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut hmin ie high.eq g0x0 g0x1 d0x0 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 2 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor ut hmin high.eq high.w5 g0x0 g0x1 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lpf2fb06bcb7k4 8 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hmin ie la high.eq g0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 5 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hmin la high.eq g0x0 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor ut av cm hmin ie lm high.eq high.w2 g0x0 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpf2fb06bcb7k25 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 ut av cm hmin ie la high.eq high.w2 g0x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x474taltr5

section ProofsLocalPay72PriceProofG25663x398taltr7
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp605eefc965r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp605eefc965r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp605eefc965r2:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp605eefc965r3:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp605eefc965r4:FQ.R:=.le (.k 2048) (.v 0)
private noncomputable def lp605eefc965r5:FQ.R:=.le (.mul (2) (.add (.k 1382) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp605eefc965r6:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 2)) (.mul (2) (.k 4240))
private noncomputable def lp605eefc965r7:FQ.R:=.le (.mulr (.v 0) (12)) (.mul (4) (.add (.sub (.v 3) (.v 1)) (.v 4)))
private noncomputable def lp605eefc965r8:FQ.R:=.eq (.v 0) (.v 1)
private noncomputable def lp605eefc965r9:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.mul (6) (.v 1))
private noncomputable def lp605eefc965r10:FQ.R:=.le (.sub (.sub (.v 3) (.v 0)) (.v 5)) (.mul (2) (.neg (.k 349)))
private noncomputable def lp605eefc965r11:FQ.R:=.le (.mul (2) (.add (.k 2263) (.k 1))) (.sub (.add (.v 2) (.v 4)) (.v 5))
private noncomputable def lp605eefc965r12:FQ.R:=.le (.v 1) (.mul (16) (.k 130))
private noncomputable def lp605eefc965r13:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp605eefc965r14:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp605eefc965r15:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp605eefc965r16:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp605eefc965r17:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp605eefc965r18:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp605eefc965r19:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp605eefc965r20:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp605eefc965r21:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp605eefc965r22:FQ.R:=.le (.add (.k 4136) (.k 1)) (.v 5)
private noncomputable def lp605eefc965r23:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 1378))
private noncomputable def lp605eefc965r24:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp605eefc965r25:FQ.R:=.eq (.v 1) (.v 4)
private noncomputable def lp605eefc965r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (5) (.v 4))
private noncomputable def lp605eefc965r27:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 102)))
private noncomputable def lp605eefc965r28:FQ.R:=.le (.add (.k 2076) (.k 1)) (.v 1)
private noncomputable def lp605eefc965r29:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2024))
private noncomputable def lp605eefc965r30:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def lp605eefc965r31:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp605eefc965r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.v 0))
private noncomputable def lp605eefc965r33:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 102)))
private noncomputable def lp605eefc965r34:FQ.R:=.le (.mul (2) (.add (.k 2024) (.k 1))) (.sub (.add (.v 5) (.v 2)) (.v 6))
private noncomputable def lp605eefc965r35:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 726))
private noncomputable def lp605eefc965r36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (6) (.v 4))
private noncomputable def lp605eefc965r37:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r38:FQ.R:=.le (.mul (2) (.add (.k 2237) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp605eefc965r39:FQ.R:=.le (.v 4) (.mul (16) (.k 129))
private noncomputable def lp605eefc965r40:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp605eefc965r41:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def lp605eefc965r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (6) (.v 1))
private noncomputable def lp605eefc965r43:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 6) (.v 5)) (.v 3))
private noncomputable def lp605eefc965r44:FQ.R:=.le (.mul (4) (.add (.k 437) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r45:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 699))
private noncomputable def lp605eefc965r46:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r47:FQ.R:=.le (.mul (2) (.add (.k 2289) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp605eefc965r48:FQ.R:=.le (.v 4) (.mul (16) (.k 132))
private noncomputable def lp605eefc965r49:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 4))
private noncomputable def lp605eefc965r50:FQ.R:=.eq (.v 3) (.mul (2) (.v 5))
private noncomputable def lp605eefc965r51:FQ.R:=.le (.mul (11) (.v 5)) (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 2)))
private noncomputable def lp605eefc965r52:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def lp605eefc965r53:FQ.R:=.le (.mul (4) (.add (.k 684) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r54:FQ.R:=.le (.add (.add (.v 6) (.v 1)) (.mul (2) (.v 0))) (.mul (4) (.k 727))
private noncomputable def lp605eefc965r55:FQ.R:=.le (.mul (4) (.add (.k 685) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r56:FQ.R:=.le (.add (.add (.v 6) (.v 1)) (.mul (2) (.v 0))) (.mul (4) (.k 728))
private noncomputable def lp605eefc965r57:FQ.R:=.le (.mul (4) (.add (.k 686) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r58:FQ.R:=.le (.add (.add (.v 6) (.v 1)) (.mul (2) (.v 0))) (.mul (4) (.k 729))
private noncomputable def lp605eefc965r59:FQ.R:=.le (.mul (4) (.add (.k 687) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r60:FQ.R:=.le (.add (.add (.v 6) (.v 1)) (.mul (2) (.v 0))) (.mul (4) (.k 730))
private noncomputable def lp605eefc965r61:FQ.R:=.le (.mul (4) (.add (.k 689) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r62:FQ.R:=.le (.sub (.add (.v 6) (.v 2)) (.v 0)) (.mul (2) (.k 4221))
private noncomputable def lp605eefc965r63:FQ.R:=.le (.mul (4) (.add (.k 690) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r64:FQ.R:=.le (.sub (.add (.v 6) (.v 2)) (.v 0)) (.mul (2) (.k 4227))
private noncomputable def lp605eefc965r65:FQ.R:=.le (.mul (2) (.add (.k 4227) (.k 1))) (.sub (.add (.v 6) (.v 2)) (.v 0))
private noncomputable def lp605eefc965r66:FQ.R:=.le (.v 6) (.k 2933)
private noncomputable def lp605eefc965r67:FQ.R:=.le (.mul (4) (.add (.k 691) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r68:FQ.R:=.le (.v 6) (.k 2937)
private noncomputable def lp605eefc965r69:FQ.R:=.eq (.v 1) (.mul (2) (.v 4))
private noncomputable def lp605eefc965r70:FQ.R:=.le (.mul (2) (.add (.k 4234) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp605eefc965r71:FQ.R:=.le (.mul (4) (.add (.k 692) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r72:FQ.R:=.le (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mulr (.v 4) (11))
private noncomputable def lp605eefc965r73:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp605eefc965r74:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp605eefc965r75:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp605eefc965r76:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 6)
private noncomputable def lp605eefc965r77:FQ.R:=.le (.add (.sub (.sub (.v 5) (.mul (2) (.v 7))) (.v 1)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 101)))
private noncomputable def lp605eefc965r78:FQ.R:=.le (.mul (4) (.add (.k 309) (.k 1))) (.add (.sub (.sub (.v 5) (.v 7)) (.v 1)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r79:FQ.R:=.le (.add (.add (.v 4) (.v 1)) (.mul (2) (.v 6))) (.mul (4) (.k 335))
private noncomputable def lp605eefc965r80:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp605eefc965r81:FQ.R:=.le (.k 2048) (.v 6)
private noncomputable def lp605eefc965r82:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 7)
private noncomputable def lp605eefc965r83:FQ.R:=.le (.v 5) (.add (.v 8) (.v 2))
private noncomputable def lp605eefc965r84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.v 6)
private noncomputable def lp605eefc965r85:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 7)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp605eefc965r86:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (2) (.v 6))
private noncomputable def lp605eefc965r87:FQ.R:=.le (.mul (3) (.v 6)) (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5)))
private noncomputable def lp605eefc965r88:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp605eefc965r89:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp605eefc965r90:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lp605eefc965r91:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lp605eefc965r92:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lp605eefc965r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lp605eefc965r94:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lp605eefc965r95:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 4))
private noncomputable def lp605eefc965r96:FQ.R:=.eq (.v 5) (.v 7)
private noncomputable def lp605eefc965r97:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 6))) (.mul (6) (.v 7))
private noncomputable def lp605eefc965r98:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r99:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2224))
private noncomputable def lp605eefc965r100:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp605eefc965r101:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 3))
private noncomputable def lp605eefc965r102:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 4))
private noncomputable def lp605eefc965r103:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lp605eefc965r104:FQ.R:=.le (.mul (2) (.add (.k 2224) (.k 1))) (.sub (.add (.v 8) (.v 6)) (.v 3))
private noncomputable def lp605eefc965r105:FQ.R:=.le (.add (.add (.v 8) (.v 1)) (.mul (2) (.v 3))) (.mul (4) (.k 428))
private noncomputable def lp605eefc965r106:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp605eefc965r107:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 3))
private noncomputable def lp605eefc965r108:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 2)) (.v 4))
private noncomputable def lp605eefc965r109:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lp605eefc965r110:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 429))
private noncomputable def lp605eefc965r111:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r112:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2237))
private noncomputable def lp605eefc965r113:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lp605eefc965r114:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 0))
private noncomputable def lp605eefc965r115:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 7)
private noncomputable def lp605eefc965r116:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 433))
private noncomputable def lp605eefc965r117:FQ.R:=.le (.mul (4) (.add (.k 347) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lp605eefc965r118:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 434))
private noncomputable def lp605eefc965r119:FQ.R:=.eq (.v 5) (.v 6)
private noncomputable def lp605eefc965r120:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8))) (.mul (6) (.v 6))
private noncomputable def lp605eefc965r121:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 349)))
private noncomputable def lp605eefc965r122:FQ.R:=.le (.sub (.add (.v 7) (.v 8)) (.v 0)) (.mul (2) (.k 2263))
private noncomputable def lp605eefc965r123:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 8) (.v 4)) (.v 6))
private noncomputable def lp605eefc965r124:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 437))
private noncomputable def lp605eefc965r125:FQ.R:=.le (.mul (4) (.add (.k 351) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lp605eefc965r126:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 439))
private noncomputable def lp605eefc965r127:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r128:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2289))
private noncomputable def lp605eefc965r129:FQ.R:=.eq (.v 5) (.mul (2) (.v 6))
private noncomputable def lp605eefc965r130:FQ.R:=.le (.mul (11) (.v 6)) (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8)))
private noncomputable def lp605eefc965r131:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 8)) (.v 0)) (.v 3))
private noncomputable def lp605eefc965r132:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 684)))
private noncomputable def lp605eefc965r133:FQ.R:=.le (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 0))) (.mul (4) (.k 726))
private noncomputable def lp605eefc965r134:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 689)))
private noncomputable def lp605eefc965r135:FQ.R:=.le (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 0))) (.mul (4) (.k 731))
private noncomputable def lp605eefc965r136:FQ.R:=.le (.sub (.add (.v 7) (.v 8)) (.v 0)) (.mul (2) (.k 4222))
private noncomputable def lp605eefc965r137:FQ.R:=.le (.sub (.add (.v 7) (.v 8)) (.v 0)) (.mul (2) (.k 4240))
private noncomputable def lp605eefc965r138:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 6)
private noncomputable def lp605eefc965r139:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp605eefc965r140:FQ.R:=.eq (.v 4) (.mul (2) (.v 7))
private noncomputable def lp605eefc965r141:FQ.R:=.le (.mul (11) (.v 7)) (.mul (4) (.add (.sub (.v 8) (.v 6)) (.v 3)))
private noncomputable def lp605eefc965r142:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp605eefc965r143:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r144:FQ.R:=.le (.mul (4) (.add (.k 692) (.k 1))) (.add (.sub (.sub (.v 3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r145:FQ.R:=.le (.v 9) (.k 3408)
private noncomputable def lp605eefc965r146:FQ.R:=.le (.mul (4) (.add (.k 693) (.k 1))) (.add (.sub (.sub (.v 3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r147:FQ.R:=.le (.v 9) (.k 3413)
private noncomputable def lp605eefc965r148:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29479599510) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (-2725490300) (.v 3))) (.mul (40000000200) (.sub (.v 4) (.v 5)))) (.mul (-37274509500) (.v 6))) (.mul (-2725490500) (.sub (.v 7) (.v 5)))) (.mul (1767988613) (.v 8))) (.mul (2155979515) (.v 9))) (.mul (3040556861) (.v 10))) (.mul (10) (.v 11))) (.mul (1888317331) (.v 12))) (.mul (1201708367) (.v 13))) (.mul (1068955042) (.v 14))) (.k 0)
private noncomputable def lp605eefc965r149:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp605eefc965r150:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp605eefc965r151:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp605eefc965r152:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp605eefc965r153:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp605eefc965r154:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp605eefc965r155:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp605eefc965r156:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp605eefc965r157:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp605eefc965r158:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp605eefc965r159:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp605eefc965r160:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp605eefc965r161:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp605eefc965r162:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp605eefc965r163:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp605eefc965r164:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def lp605eefc965r165:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def lp605eefc965r166:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp605eefc965r167:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp605eefc965r168:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp605eefc965r169:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp605eefc965r170:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp605eefc965r171:FQ.R:=.le (.k 2048) (.v 15)
private noncomputable def lp605eefc965r172:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp605eefc965r173:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 15))
private noncomputable def lp605eefc965r174:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp605eefc965r175:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp605eefc965r176:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp605eefc965r177:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp605eefc965r178:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp605eefc965r179:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp605eefc965r180:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp605eefc965r181:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 15)
private noncomputable def lp605eefc965r182:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def lp605eefc965r183:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp605eefc965r184:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp605eefc965r185:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp605eefc965r186:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp605eefc965r187:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp605eefc965r188:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp605eefc965r189:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp605eefc965r190:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r191:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r192:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp605eefc965r193:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp605eefc965r194:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp605eefc965r195:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp605eefc965r196:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp605eefc965r197:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp605eefc965r198:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp605eefc965r199:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r200:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r201:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp605eefc965r202:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r203:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp605eefc965r204:FQ.R:=.le (.mul (-8) (.v 15)) (.v 14)
private noncomputable def lp605eefc965r205:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp605eefc965r206:FQ.R:=.le (.mul (3) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp605eefc965r207:FQ.R:=.le (.mul (-12) (.v 15)) (.v 14)
private noncomputable def lp605eefc965r208:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29479599510) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (-2725490300) (.v 3))) (.mul (40000000200) (.sub (.v 4) (.v 5)))) (.mul (-37274509500) (.v 6))) (.mul (-2725490500) (.sub (.v 7) (.v 5)))) (.mul (1767988613) (.v 8))) (.mul (120) (.v 6))) (.mul (2155979515) (.v 9))) (.mul (3040556861) (.v 10))) (.mul (-20775635626) (.v 11))) (.mul (10) (.v 12))) (.mul (1888317331) (.v 13))) (.mul (1201708367) (.v 14))) (.mul (1068955042) (.v 15))) (.k 0)
private noncomputable def lp605eefc965r209:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def lp605eefc965r210:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def lp605eefc965r211:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp605eefc965r212:FQ.R:=.le (.k 2048) (.v 16)
private noncomputable def lp605eefc965r213:FQ.R:=.le (.v 16) (.v 11)
private noncomputable def lp605eefc965r214:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 16)
private noncomputable def lp605eefc965r215:FQ.R:=.le (.mul (-12) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r216:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp605eefc965r217:FQ.R:=.le (.sub (.v 11) (.v 16)) (.v 8)
private noncomputable def lp605eefc965r218:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp605eefc965r219:FQ.R:=.le (.add (.v 16) (.v 6)) (.v 4)
private noncomputable def lp605eefc965r220:FQ.R:=.le (.mul (2) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp605eefc965r221:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.v 16))) (.v 15)
private noncomputable def lp605eefc965r222:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp605eefc965r223:FQ.R:=.eq (.v 11) (.v 16)
private noncomputable def lp605eefc965r224:FQ.R:=.le (.mul (4) (.v 16)) (.v 13)
private noncomputable def lp605eefc965r225:FQ.R:=.le (.mul (3) (.v 16)) (.v 14)
private noncomputable def lp605eefc965r226:FQ.R:=.le (.mul (9) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r227:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp605eefc965r228:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp605eefc965r229:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp605eefc965r230:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp605eefc965r231:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp605eefc965r232:FQ.R:=.le (.mul (4) (.add (.k 1) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp605eefc965r233:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp605eefc965r234:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp605eefc965r235:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp605eefc965r236:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp605eefc965r237:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp605eefc965r238:FQ.R:=.le (.add (.mul (-12) (.v 16)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp605eefc965r239:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp605eefc965r240:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp605eefc965r241:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp605eefc965r242:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp605eefc965r243:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp605eefc965r244:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp605eefc965r245:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp605eefc965r246:FQ.R:=.le (.mul (5) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp605eefc965r247:FQ.R:=.le (.mul (-4) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r248:FQ.R:=.le (.mul (7) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp605eefc965r249:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 13)
private noncomputable def lp605eefc965r250:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lp605eefc965r251:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def lp605eefc965r252:FQ.R:=.le (.mul (-5) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r253:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp605eefc965r254:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def lp605eefc965r255:FQ.R:=.le (.mul (2) (.v 16)) (.v 13)
private noncomputable def lp605eefc965r256:FQ.R:=.le (.mul (2) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r257:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def lp605eefc965r258:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp605eefc965r259:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def lp605eefc965r260:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 1))
private noncomputable def lp605eefc965r261:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def lp605eefc965r262:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def lp605eefc965r263:FQ.R:=.le (.mul (2) (.v 16)) (.v 11)
private noncomputable def lp605eefc965r264:FQ.R:=.le (.add (.mul (-3) (.v 16)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def lp605eefc965r265:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp605eefc965r266:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp605eefc965r267:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp605eefc965r268:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp605eefc965r269:FQ.R:=.le (.mul (-9) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r270:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 16))
private noncomputable def lp605eefc965r271:FQ.R:=.le (.mul (-6) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r272:FQ.R:=.le (.k 2048) (.v 17)
private noncomputable def lp605eefc965r273:FQ.R:=.le (.v 17) (.v 11)
private noncomputable def lp605eefc965r274:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp605eefc965r275:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp605eefc965r276:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 17))
private noncomputable def lp605eefc965r277:FQ.R:=.le (.neg (.v 17)) (.v 14)
private noncomputable def lp605eefc965r278:FQ.R:=.le (.mul (-3) (.v 17)) (.v 15)
private noncomputable def lp605eefc965r279:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 16))
private noncomputable def lp605eefc965r280:FQ.R:=.le (.mul (0) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r281:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 101)))
private noncomputable def lp605eefc965r282:FQ.R:=.le (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 334))
private noncomputable def lp605eefc965r283:FQ.R:=.le (.mul (4) (.add (.k 334) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r284:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 309))
private noncomputable def lp605eefc965r285:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 102)))
private noncomputable def lp605eefc965r286:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2023))
private noncomputable def lp605eefc965r287:FQ.R:=.le (.mul (4) (.add (.k 309) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r288:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp605eefc965r289:FQ.R:=.le (.mul (2) (.add (.k 2023) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp605eefc965r290:FQ.R:=.le (.v 11) (.k 2076)
private noncomputable def lp605eefc965r291:FQ.R:=.le (.mul (2) (.add (.k 726) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp605eefc965r292:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 312))
private noncomputable def lp605eefc965r293:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 103)))
private noncomputable def lp605eefc965r294:FQ.R:=.le (.mul (4) (.add (.k 312) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r295:FQ.R:=.le (.mul (2) (.add (.neg (.k 103)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6)))
private noncomputable def lp605eefc965r296:FQ.R:=.le (.mul (4) (.add (.k 335) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r297:FQ.R:=.le (.mul (2) (.add (.neg (.k 102)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6)))
private noncomputable def lp605eefc965r298:FQ.R:=.le (.mul (2) (.add (.neg (.k 101)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6)))
private noncomputable def lp605eefc965r299:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp605eefc965r300:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp605eefc965r301:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 16))
private noncomputable def lp605eefc965r302:FQ.R:=.le (.mul (4) (.add (.k 686) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp605eefc965r303:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 768))
private noncomputable def lp605eefc965r304:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 3) (.v 4)) (.v 7))
private noncomputable def lp605eefc965r305:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 342))
private noncomputable def lp605eefc965r306:FQ.R:=.le (.mul (4) (.add (.k 428) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r307:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 343))
private noncomputable def lp605eefc965r308:FQ.R:=.le (.mul (4) (.add (.k 429) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r309:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 344))
private noncomputable def lp605eefc965r310:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r311:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 16)
private noncomputable def lp605eefc965r312:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 347))
private noncomputable def lp605eefc965r313:FQ.R:=.le (.mul (4) (.add (.k 702) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp605eefc965r314:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 786))
private noncomputable def lp605eefc965r315:FQ.R:=.le (.mul (2) (.add (.k 699) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp605eefc965r316:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2276))
private noncomputable def lp605eefc965r317:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp605eefc965r318:FQ.R:=.le (.mul (2) (.add (.k 2276) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp605eefc965r319:FQ.R:=.le (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 438))
private noncomputable def lp605eefc965r320:FQ.R:=.le (.mul (4) (.add (.k 438) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r321:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 351))
private noncomputable def lp605eefc965r322:FQ.R:=.le (.mul (4) (.add (.k 439) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r323:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 352))
private noncomputable def lp605eefc965r324:FQ.R:=.le (.mul (16) (.add (.k 132) (.k 1))) (.v 16)
private noncomputable def lp605eefc965r325:FQ.R:=.le (.mul (4) (.add (.k 434) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r326:FQ.R:=.le (.mul (2) (.add (.neg (.k 349)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lp605eefc965r327:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp605eefc965r328:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp605eefc965r329:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r330:FQ.R:=.le (.v 9) (.k 6773)
private noncomputable def lp605eefc965r331:FQ.R:=.le (.add (.k 6773) (.k 1)) (.v 9)
private noncomputable def lp605eefc965r332:FQ.R:=.le (.v 16) (.mul (16) (.k 128))
private noncomputable def lp605eefc965r333:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 16)
private noncomputable def lp605eefc965r334:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp605eefc965r335:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp605eefc965r336:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp605eefc965r337:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp605eefc965r338:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp605eefc965r339:FQ.R:=.le (.mul (-8) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r340:FQ.R:=.le (.mul (8) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp605eefc965r341:FQ.R:=.eq (.v 11) (.mul (2) (.v 16))
private noncomputable def lp605eefc965r342:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp605eefc965r343:FQ.R:=.le (.mul (-3) (.v 16)) (.v 15)
private noncomputable def lp605eefc965r344:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.v 16))
private noncomputable def lp605eefc965r345:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.v 16))
private noncomputable def lp605eefc965r346:FQ.R:=.le (.mul (11) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp605eefc965r347:FQ.R:=.le (.mul (4) (.add (.k 726) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r348:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 684))
private noncomputable def lp605eefc965r349:FQ.R:=.le (.mul (4) (.add (.k 727) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r350:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 685))
private noncomputable def lp605eefc965r351:FQ.R:=.le (.mul (4) (.add (.k 728) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r352:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 686))
private noncomputable def lp605eefc965r353:FQ.R:=.le (.mul (4) (.add (.k 729) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r354:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 687))
private noncomputable def lp605eefc965r355:FQ.R:=.le (.sub (.sub (.v 4) (.v 11)) (.v 6)) (.mul (2) (.neg (.k 689)))
private noncomputable def lp605eefc965r356:FQ.R:=.le (.mul (4) (.add (.k 731) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r357:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1376))
private noncomputable def lp605eefc965r358:FQ.R:=.le (.mul (2) (.add (.k 1376) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp605eefc965r359:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 689))
private noncomputable def lp605eefc965r360:FQ.R:=.le (.mul (2) (.add (.k 1378) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp605eefc965r361:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 690))
private noncomputable def lp605eefc965r362:FQ.R:=.le (.add (.k 2933) (.k 1)) (.v 3)
private noncomputable def lp605eefc965r363:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1380))
private noncomputable def lp605eefc965r364:FQ.R:=.le (.mul (2) (.add (.k 1380) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp605eefc965r365:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 691))
private noncomputable def lp605eefc965r366:FQ.R:=.le (.mul (4) (.add (.k 691) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r367:FQ.R:=.le (.add (.k 2937) (.k 1)) (.v 3)
private noncomputable def lp605eefc965r368:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 4234))
private noncomputable def lp605eefc965r369:FQ.R:=.le (.mul (2) (.add (.k 4234) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp605eefc965r370:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1382))
private noncomputable def lp605eefc965r371:FQ.R:=.le (.mul (2) (.add (.k 1382) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp605eefc965r372:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 692))
private noncomputable def lp605eefc965r373:FQ.R:=.le (.mul (2) (.add (.k 4240) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp605eefc965r374:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1384))
private noncomputable def lp605eefc965r375:FQ.R:=.le (.add (.k 3408) (.k 1)) (.v 9)
private noncomputable def lp605eefc965r376:FQ.R:=.le (.mul (2) (.add (.k 1384) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp605eefc965r377:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 693))
private noncomputable def lp605eefc965r378:FQ.R:=.le (.mul (4) (.add (.k 693) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r379:FQ.R:=.le (.add (.k 3413) (.k 1)) (.v 9)
private noncomputable def lp605eefc965r380:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 4246))
private noncomputable def lp605eefc965r381:FQ.R:=.le (.mul (2) (.add (.k 4246) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp605eefc965r382:FQ.R:=.le (.v 16) (.mul (16) (.k 130))
private noncomputable def lp605eefc965r383:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 16)
private noncomputable def lp605eefc965r384:FQ.R:=.le (.mul (4) (.add (.k 730) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r385:FQ.R:=.le (.mul (2) (.add (.neg (.k 689)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lp605eefc965r386:FQ.R:=.le (.mul (2) (.add (.neg (.k 684)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lp605eefc965r387:FQ.R:=.eq (.v 11) (.mul (3) (.v 16))
private noncomputable def lp605eefc965r388:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.v 16))
private noncomputable def lp605eefc965r389:FQ.R:=.le (.sub (.v 11) (.v 17)) (.v 8)
private noncomputable def lp605eefc965r390:FQ.R:=.eq (.v 11) (.mul (3) (.v 17))
private noncomputable def lp605eefc965r391:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.v 17))
private noncomputable def lp605eefc965r392:FQ.R:=.le (.mul (17) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp605eefc965r393:FQ.R:=.le (.mul (4) (.v 16)) (.v 11)
private noncomputable def lp605eefc965r394:FQ.R:=.le (.mul (4) (.v 16)) (.v 8)
private noncomputable def lp605eefc965r395:FQ.R:=.le (.sub (.v 18) (.v 17)) (.v 13)
private noncomputable def lp605eefc965r396:FQ.R:=.le (.v 18) (.v 17)
private noncomputable def lp605eefc965r397:FQ.R:=.le (.mul (-5) (.v 17)) (.v 15)
private noncomputable def lp605eefc965r398:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp605eefc965r399:FQ.R:=.le (.sub (.v 18) (.mul (2) (.v 17))) (.v 14)
private noncomputable def lp605eefc965r400:FQ.R:=.le (.v 18) (.mul (2) (.v 17))
private noncomputable def lp605eefc965r401:FQ.R:=.le (.mul (2) (.v 17)) (.v 13)
private noncomputable def lp605eefc965r402:FQ.R:=.le (.mul (2) (.v 17)) (.v 15)
private noncomputable def lp605eefc965r403:FQ.R:=.le (.v 18) (.mul (3) (.v 17))
private noncomputable def lp605eefc965r404:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def lp605eefc965r405:FQ.R:=.le (.mul (9) (.v 17)) (.v 15)
private noncomputable def lp605eefc965r406:FQ.R:=.le (.mul (2) (.v 17)) (.v 11)
private noncomputable def lp605eefc965r407:FQ.R:=.le (.add (.mul (-3) (.v 17)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp605eefc965r408:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 18))
private noncomputable def lp605eefc965r409:FQ.R:=.le (.sub (.v 17) (.v 18)) (.v 17)
private noncomputable def lp605eefc965r410:FQ.R:=.le (.mul (4) (.add (.k 689) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp605eefc965r411:FQ.R:=.le (.mul (2) (.add (.k 4221) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp605eefc965r412:FQ.R:=.le (.v 11) (.k 4136)
@[reducible] private noncomputable def lp605eefc965c0:List FQ.C:=[⟨[lp605eefc965r0,lp605eefc965r1],[1,1]⟩,⟨[lp605eefc965r1,lp605eefc965r0],[1,1]⟩]
private theorem lp605eefc965k0:FQ.allOk 1 lp605eefc965c0=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c1:List FQ.C:=[⟨[lp605eefc965r2,lp605eefc965r3],[1,1]⟩]
private theorem lp605eefc965k1:FQ.allOk 3 lp605eefc965c1=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c2:List FQ.C:=[⟨[lp605eefc965r4,lp605eefc965r5,lp605eefc965r6,lp605eefc965r7],[12,4,4,1]⟩]
private theorem lp605eefc965k2:FQ.allOk 5 lp605eefc965c2=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c3:List FQ.C:=[⟨[lp605eefc965r8,lp605eefc965r9,lp605eefc965r10,lp605eefc965r11,lp605eefc965r12],[4,1,4,4,10]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r15,lp605eefc965r16,lp605eefc965r17,lp605eefc965r18],[2,1,1,1,-3,1]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r22,lp605eefc965r23],[5,3,3,3,1,4,6]⟩]
private theorem lp605eefc965k3:FQ.allOk 6 lp605eefc965c3=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c4:List FQ.C:=[⟨[lp605eefc965r24,lp605eefc965r25,lp605eefc965r26,lp605eefc965r27,lp605eefc965r28,lp605eefc965r29],[-4,15,-3,4,23,12]⟩,⟨[lp605eefc965r30,lp605eefc965r31,lp605eefc965r32,lp605eefc965r33,lp605eefc965r34,lp605eefc965r35],[10,-5,2,5,8,23]⟩,⟨[lp605eefc965r24,lp605eefc965r25,lp605eefc965r36,lp605eefc965r37,lp605eefc965r38,lp605eefc965r39],[2,4,1,2,4,10]⟩,⟨[lp605eefc965r13,lp605eefc965r40,lp605eefc965r41,lp605eefc965r42,lp605eefc965r43,lp605eefc965r44,lp605eefc965r45],[12,6,-3,1,1,3,6]⟩,⟨[lp605eefc965r24,lp605eefc965r25,lp605eefc965r36,lp605eefc965r46,lp605eefc965r47,lp605eefc965r48],[2,4,1,2,4,10]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r53,lp605eefc965r54],[24,44,11,22,4,22,17,16]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r55,lp605eefc965r56],[24,44,11,22,4,22,17,16]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r57,lp605eefc965r58],[24,44,11,22,4,22,17,16]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r59,lp605eefc965r60],[24,44,11,22,4,22,17,16]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r61,lp605eefc965r62],[152,76,11,22,4,38,49,16]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r63,lp605eefc965r64],[152,76,11,22,4,38,49,16]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r65,lp605eefc965r66],[10,5,22,44,8,27,17,49]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r49,lp605eefc965r50,lp605eefc965r51,lp605eefc965r52,lp605eefc965r67,lp605eefc965r68],[56,28,11,22,4,22,17,16]⟩,⟨[lp605eefc965r24,lp605eefc965r69,lp605eefc965r70,lp605eefc965r71,lp605eefc965r72,lp605eefc965r39],[2,4,4,2,1,19]⟩]
private theorem lp605eefc965k4:FQ.allOk 7 lp605eefc965c4=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c5:List FQ.C:=[⟨[lp605eefc965r73,lp605eefc965r14,lp605eefc965r74,lp605eefc965r75,lp605eefc965r76,lp605eefc965r77,lp605eefc965r78,lp605eefc965r79],[7,3,1,1,3,1,2,2]⟩]
private theorem lp605eefc965k5:FQ.allOk 8 lp605eefc965c5=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c6:List FQ.C:=[⟨[lp605eefc965r73,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r80,lp605eefc965r81,lp605eefc965r82,lp605eefc965r83,lp605eefc965r84,lp605eefc965r85],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[lp605eefc965r73,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r80,lp605eefc965r81,lp605eefc965r82,lp605eefc965r83,lp605eefc965r86,lp605eefc965r85],[1,51,43,2,2,2,1,4,-1,1]⟩,⟨[lp605eefc965r73,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r80,lp605eefc965r81,lp605eefc965r82,lp605eefc965r83,lp605eefc965r87,lp605eefc965r85],[1,51,43,2,2,3,1,4,1,1]⟩,⟨[lp605eefc965r73,lp605eefc965r88,lp605eefc965r74,lp605eefc965r20,lp605eefc965r89,lp605eefc965r81,lp605eefc965r90,lp605eefc965r91,lp605eefc965r92,lp605eefc965r93],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lp605eefc965r73,lp605eefc965r88,lp605eefc965r74,lp605eefc965r20,lp605eefc965r89,lp605eefc965r81,lp605eefc965r90,lp605eefc965r91,lp605eefc965r92,lp605eefc965r94],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r95,lp605eefc965r96,lp605eefc965r97,lp605eefc965r98,lp605eefc965r99],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lp605eefc965r73,lp605eefc965r14,lp605eefc965r100,lp605eefc965r101,lp605eefc965r102,lp605eefc965r96,lp605eefc965r97,lp605eefc965r103,lp605eefc965r104,lp605eefc965r105],[15,15,15,5,16,12,-2,6,2,10]⟩,⟨[lp605eefc965r73,lp605eefc965r88,lp605eefc965r74,lp605eefc965r106,lp605eefc965r107,lp605eefc965r108,lp605eefc965r96,lp605eefc965r97,lp605eefc965r109,lp605eefc965r110],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r95,lp605eefc965r96,lp605eefc965r97,lp605eefc965r111,lp605eefc965r112],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lp605eefc965r73,lp605eefc965r14,lp605eefc965r74,lp605eefc965r113,lp605eefc965r114,lp605eefc965r108,lp605eefc965r96,lp605eefc965r97,lp605eefc965r115,lp605eefc965r116],[16,12,12,12,4,12,8,-3,10,12]⟩,⟨[lp605eefc965r73,lp605eefc965r88,lp605eefc965r74,lp605eefc965r106,lp605eefc965r107,lp605eefc965r108,lp605eefc965r96,lp605eefc965r97,lp605eefc965r117,lp605eefc965r118],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r119,lp605eefc965r120,lp605eefc965r121,lp605eefc965r122],[25,15,15,15,5,6,-1,26,4]⟩,⟨[lp605eefc965r73,lp605eefc965r14,lp605eefc965r74,lp605eefc965r113,lp605eefc965r114,lp605eefc965r108,lp605eefc965r96,lp605eefc965r97,lp605eefc965r123,lp605eefc965r124],[12,9,9,9,3,9,6,-1,5,9]⟩,⟨[lp605eefc965r73,lp605eefc965r88,lp605eefc965r74,lp605eefc965r106,lp605eefc965r107,lp605eefc965r108,lp605eefc965r96,lp605eefc965r97,lp605eefc965r125,lp605eefc965r126],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r95,lp605eefc965r96,lp605eefc965r97,lp605eefc965r127,lp605eefc965r128],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r129,lp605eefc965r130,lp605eefc965r131,lp605eefc965r132,lp605eefc965r133],[15,9,9,41,3,22,4,16,34,16]⟩]
private theorem lp605eefc965k6:FQ.allOk 9 lp605eefc965c6=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c7:List FQ.C:=[⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r129,lp605eefc965r130,lp605eefc965r131,lp605eefc965r134,lp605eefc965r135],[15,9,9,41,3,22,4,16,34,16]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r129,lp605eefc965r130,lp605eefc965r22,lp605eefc965r136],[20,12,12,12,4,33,6,49,24]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r20,lp605eefc965r21,lp605eefc965r129,lp605eefc965r130,lp605eefc965r137,lp605eefc965r138],[10,6,6,6,2,-8,3,12,49]⟩]
private theorem lp605eefc965k7:FQ.allOk 9 lp605eefc965c7=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c8:List FQ.C:=[⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r139,lp605eefc965r140,lp605eefc965r141,lp605eefc965r142,lp605eefc965r143,lp605eefc965r144,lp605eefc965r145],[40,84,84,55,110,20,30,2,5,4]⟩,⟨[lp605eefc965r13,lp605eefc965r14,lp605eefc965r19,lp605eefc965r139,lp605eefc965r140,lp605eefc965r141,lp605eefc965r142,lp605eefc965r143,lp605eefc965r146,lp605eefc965r147],[40,84,84,55,110,20,30,2,5,4]⟩]
private theorem lp605eefc965k8:FQ.allOk 10 lp605eefc965c8=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c9:List FQ.C:=[⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r150,lp605eefc965r151,lp605eefc965r152,lp605eefc965r153,lp605eefc965r154,lp605eefc965r155,lp605eefc965r156,lp605eefc965r157,lp605eefc965r158,lp605eefc965r159,lp605eefc965r160,lp605eefc965r161,lp605eefc965r162,lp605eefc965r163],[3,5303965839,100,88438789530,30,6467938545,9121670583,51823525300,8176469600,7700,59999995500,700,8176472000,5664951993,3605125101,3206865126]⟩]
private theorem lp605eefc965k9:FQ.allOk 15 lp605eefc965c9=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c10:List FQ.C:=[⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r166,lp605eefc965r151,lp605eefc965r152,lp605eefc965r153,lp605eefc965r167,lp605eefc965r168,lp605eefc965r169,lp605eefc965r170,lp605eefc965r171,lp605eefc965r172,lp605eefc965r159,lp605eefc965r173,lp605eefc965r174],[1,1767988613,1888317331,1201708367,2600,29479596510,10,2155979515,28467905678,3040556861,2725490100,200,2501400859,37274506900,37274509700,6793134924,1068955042]⟩]
private theorem lp605eefc965k10:FQ.allOk 16 lp605eefc965c10=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c11:List FQ.C:=[⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r178,lp605eefc965r151,lp605eefc965r152,lp605eefc965r179,lp605eefc965r171,lp605eefc965r158,lp605eefc965r180,lp605eefc965r181,lp605eefc965r182,lp605eefc965r183],[4,7071954452,7553269324,4806833468,180468089447,734131178575,276571202689,6607221689,20786145504,117918386040,40,5583361199,4576583776,59346235095,249433746848,-38846800708,4275820168,3040556861]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r184,lp605eefc965r171,lp605eefc965r158,lp605eefc965r180,lp605eefc965r185,lp605eefc965r181,lp605eefc965r182,lp605eefc965r186,lp605eefc965r183],[12,21215863356,22659807972,14420500404,438391987030,2129111935713,963714276843,353755158120,120,21075738630,36063196124,146425097340,665735844780,108283032270,-138873846920,12827460504,5583361199,9121670583]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r154,lp605eefc965r168,lp605eefc965r171,lp605eefc965r172,lp605eefc965r158,lp605eefc965r181,lp605eefc965r182,lp605eefc965r186,lp605eefc965r188],[3,5303965839,5664951993,3605125101,271813460970,243625677395,88438789530,30,97019078775,354049683,8767620900,26152707601,53899487275,47144143650,-51855370300,3206865126,2155979515,129358771500]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r168,lp605eefc965r171,lp605eefc965r172,lp605eefc965r180,lp605eefc965r181,lp605eefc965r182,lp605eefc965r186,lp605eefc965r189,lp605eefc965r190],[2,3535977226,3776634662,2403416734,219845989255,290828477780,58959193020,20,9869633950,37274509700,1113581334,166920680680,117668610100,-18248689800,2137910084,389672040,31193395978,1571471455]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r191,lp605eefc965r192],[8,14143908904,15106538648,9613666936,128443740720,491563306620,53899489375,235836772080,80,215597951900,158057408425,149098038800,12247766136,-80788200000,8551640336,124773583912,6467938565,2155979495]⟩,⟨[lp605eefc965r148,lp605eefc965r153,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r154,lp605eefc965r171,lp605eefc965r158,lp605eefc965r181,lp605eefc965r182,lp605eefc965r191,lp605eefc965r193],[7,182052785,12375920291,13218221317,8411958569,443125487020,462203898120,55911765550,206357175570,70,149098038900,21283898027,9806531444,130460783950,-69779411075,7482685294,3727450990,3727450920]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r194,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r191,lp605eefc965r195],[4,7071954452,7553269324,4806833468,107341460660,267341448660,75459283825,117918386040,40,30519164675,74549019400,6123883068,86239181400,-40394100000,4275820168,62386791956,2155979515,2155979515]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r194,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r196],[12,21215863356,22659807972,14420500404,451383152880,931383116880,172478363600,353755158120,120,86239180600,16098211000,223647058200,18371649204,258717544200,-121182300000,12827460504,187160375868,2155979515]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r194,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r197],[24,42431726712,45319615944,28841000808,902766305760,1862766233760,344956727200,707510316240,240,86239180600,32196422000,447294116400,36743298408,689913449600,-242364600000,25654921008,374320751736,2155979515]⟩,⟨[lp605eefc965r148,lp605eefc965r153,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r168,lp605eefc965r171,lp605eefc965r180,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r198,lp605eefc965r199],[1,26007555,1767988613,1888317331,1201708367,100578149960,76678987760,400,29479596510,10,18637254850,1400932992,31949579600,-9968487225,1068955042,15596697989,15974789700,1064985980]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r168,lp605eefc965r171,lp605eefc965r194,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r200,lp605eefc965r192],[2,3535977226,3776634662,2403416734,6947094050,37956015780,149385438880,58959193020,20,62475359350,37274509700,3061941534,59217804100,-20197050000,2137910084,31193395978,584508060,1571471455]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r201,lp605eefc965r193],[4,7071954452,7553269324,4806833468,107341460260,267341448260,86239181800,117918386040,40,86239181000,19739267100,74549019400,6123883068,-40394100000,4275820168,62386791956,2155979535,2155979495]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r168,lp605eefc965r171,lp605eefc965r194,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r200,lp605eefc965r195],[22,38895749486,41542981282,26437584074,74692289725,762856394830,1642856328830,345723720100,648551123220,220,410019606700,33681356874,646793858900,-222167550000,23517010924,343127355758,6467938545,17247836120]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r168,lp605eefc965r171,lp605eefc965r194,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r202,lp605eefc965r192],[2,3535977226,3776634662,2403416734,6947094050,43801096380,155230519480,58959193020,20,56630278750,37274509700,3061941534,70907965300,-20197050000,2137910084,31193395978,584508060,1571471455]⟩,⟨[lp605eefc965r148,lp605eefc965r153,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r168,lp605eefc965r171,lp605eefc965r194,lp605eefc965r181,lp605eefc965r182,lp605eefc965r189,lp605eefc965r202,lp605eefc965r195],[73,8288466595,129063168749,137847165163,87724710791,2447529382600,5367529163600,1230058828100,2152010545230,730,1360519604050,70318533016,2236470584600,-695749992025,78033718066,1138558953197,22364705700,52184313300]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r178,lp605eefc965r151,lp605eefc965r152,lp605eefc965r179,lp605eefc965r171,lp605eefc965r158,lp605eefc965r180,lp605eefc965r203,lp605eefc965r204,lp605eefc965r183],[4,7071954452,7553269324,4806833468,180468089447,734131178575,276571202689,6607221689,20786145504,117918386040,40,5583361199,26320103812,59346235095,249433746848,-38846800708,4275820168,3040556861]⟩]
private theorem lp605eefc965k11:FQ.allOk 17 lp605eefc965c11=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c12:List FQ.C:=[⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r167,lp605eefc965r171,lp605eefc965r158,lp605eefc965r180,lp605eefc965r185,lp605eefc965r203,lp605eefc965r204,lp605eefc965r186,lp605eefc965r205],[54,95471385102,101969135874,64892251818,589310569880,8615043346197,6019662468357,1591898211540,540,224417646570,130644444086,848594585700,1529095772220,582114469050,-412093330870,57723572268,35767074409,9121670583]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r154,lp605eefc965r168,lp605eefc965r171,lp605eefc965r172,lp605eefc965r158,lp605eefc965r203,lp605eefc965r204,lp605eefc965r186,lp605eefc965r188],[3,5303965839,5664951993,3605125101,271813460970,243625677395,88438789530,30,97019078775,354049683,8767620900,65180617397,53899487275,47144143650,-51855370300,3206865126,2155979515,129358771500]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r168,lp605eefc965r171,lp605eefc965r172,lp605eefc965r180,lp605eefc965r203,lp605eefc965r204,lp605eefc965r186,lp605eefc965r189,lp605eefc965r190],[2,3535977226,3776634662,2403416734,219845989255,290828477780,58959193020,20,9869633950,37274509700,10810630798,166920680680,117668610100,-18248689800,2137910084,389672040,31193395978,1571471455]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r172,lp605eefc965r203,lp605eefc965r204,lp605eefc965r186,lp605eefc965r189,lp605eefc965r191],[9,15911897517,16994855979,10815375303,273857978010,612298158310,265316368590,90,161698464825,270791202450,167735293650,44623285441,21559792700,-80106827525,9620595378,2155979495,140370281901,6467938575]⟩,⟨[lp605eefc965r148,lp605eefc965r153,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r151,lp605eefc965r152,lp605eefc965r168,lp605eefc965r171,lp605eefc965r180,lp605eefc965r203,lp605eefc965r204,lp605eefc965r189,lp605eefc965r198,lp605eefc965r199],[1,26007555,1767988613,1888317331,1201708367,100578149960,76678987760,400,29479596510,10,18637254850,7093600049,31949579600,-9968487225,1068955042,15596697989,15974789700,1064985980]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r172,lp605eefc965r203,lp605eefc965r204,lp605eefc965r186,lp605eefc965r189,lp605eefc965r200],[3,5303965839,5664951993,3605125101,138717542220,206974025470,88438789530,30,84083201625,47144143650,55911764550,9125149747,51743507750,-23827636475,3206865126,1293587705,46790093967,1293587715]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r187,lp605eefc965r155,lp605eefc965r168,lp605eefc965r171,lp605eefc965r172,lp605eefc965r203,lp605eefc965r204,lp605eefc965r186,lp605eefc965r189,lp605eefc965r202],[4,7071954452,7553269324,4806833468,193580641060,285307945235,117918386040,40,129358771700,62858858200,74549019400,15041505696,68272683825,-33207501650,4275820168,1437319670,62386791956,2155979525]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r177,lp605eefc965r178,lp605eefc965r151,lp605eefc965r152,lp605eefc965r179,lp605eefc965r171,lp605eefc965r158,lp605eefc965r180,lp605eefc965r206,lp605eefc965r207,lp605eefc965r183],[4,7071954452,7553269324,4806833468,180468089447,734131178575,276571202689,6607221689,20786145504,117918386040,40,5583361199,48063623848,59346235095,249433746848,38846800708,4275820168,3040556861]⟩,⟨[lp605eefc965r148,lp605eefc965r149,lp605eefc965r164,lp605eefc965r165,lp605eefc965r175,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r152,lp605eefc965r168,lp605eefc965r184,lp605eefc965r171,lp605eefc965r158,lp605eefc965r180,lp605eefc965r185,lp605eefc965r206,lp605eefc965r207,lp605eefc965r186],[3,5303965839,5664951993,3605125101,10779898775,434220025161,329864857395,88438789530,30,9121670583,708099366,7189448568,45727944918,66095584782,31631593359,19515677425,3206865126,2155979515]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r167,lp605eefc965r168,lp605eefc965r169,lp605eefc965r212,lp605eefc965r213,lp605eefc965r214,lp605eefc965r215,lp605eefc965r216],[3,5303965839,5664951993,3605125101,111823528140,111823520700,88438789330,200,30,6467938545,85403718434,9121670583,8176469500,107918450190,161320151722,2044117825,3206865126,111823529300]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r73,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r168,lp605eefc965r169,lp605eefc965r217,lp605eefc965r212,lp605eefc965r218,lp605eefc965r219,lp605eefc965r220,lp605eefc965r221],[3,5664951993,3605125101,57022939879,26419810866,26419802266,88438789330,200,30,6467938545,9121670583,93580187934,5303965839,3671398443,57022941039,54800588261,7576477553,3206865126]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r177,lp605eefc965r150,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r155,lp605eefc965r168,lp605eefc965r157,lp605eefc965r212,lp605eefc965r222,lp605eefc965r223,lp605eefc965r224,lp605eefc965r225,lp605eefc965r226,lp605eefc965r227,lp605eefc965r189],[3,5303965839,1060,100,88438789530,30,6467938545,111823519740,55911760350,8400,10062531,8176471300,62326906878,5664951993,3605125101,3206865126,119999991000,46790089767]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r177,lp605eefc965r150,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r155,lp605eefc965r157,lp605eefc965r212,lp605eefc965r222,lp605eefc965r223,lp605eefc965r224,lp605eefc965r225,lp605eefc965r226,lp605eefc965r227,lp605eefc965r228,lp605eefc965r229],[3,5303965839,1060,100,88438789530,30,6467938545,111823519740,8400,10062531,8176471300,62326906878,5664951993,3605125101,3206865126,119999991000,9121670583,111823520700]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r170,lp605eefc965r230,lp605eefc965r157,lp605eefc965r212,lp605eefc965r222,lp605eefc965r223,lp605eefc965r224,lp605eefc965r225,lp605eefc965r226,lp605eefc965r227,lp605eefc965r231,lp605eefc965r232],[1,1767988613,37274506900,29479596510,10,2155979515,200,320,37274509380,3354177,2725490500,20775635626,1888317331,1201708367,1068955042,2725490100,6081114242,3040556861]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r73,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r212,lp605eefc965r222,lp605eefc965r233,lp605eefc965r223,lp605eefc965r224,lp605eefc965r225,lp605eefc965r226,lp605eefc965r234,lp605eefc965r229,lp605eefc965r235],[3,5303965839,111823528140,8400,88438789530,30,6467938545,9121670583,10062531,8176470900,200,62326906878,5664951993,3605125101,3206865126,119999990200,111823529100,111823529300]⟩]
private theorem lp605eefc965k12:FQ.allOk 17 lp605eefc965c12=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c13:List FQ.C:=[⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r176,lp605eefc965r236,lp605eefc965r237,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r168,lp605eefc965r170,lp605eefc965r212,lp605eefc965r213,lp605eefc965r238,lp605eefc965r216,lp605eefc965r239],[18,31823795034,33989711958,21630750606,617024456195,584674383968,53916712645,5591941270,496801346672,33831390508,180,28024288741,11596653382,539914442546,296104485546,604249987788,19241190756,489105714528,10783342529]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r168,lp605eefc965r241,lp605eefc965r170,lp605eefc965r212,lp605eefc965r213,lp605eefc965r242,lp605eefc965r238,lp605eefc965r216,lp605eefc965r189],[1,1767988613,1888317331,1201708367,35672799344,89980167755,128378454719,29479596510,10,1601710036,2190273648,1601710036,30305910212,1669729757,18788924326,184756493,1068955042,19782279976,3583872619]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r212,lp605eefc965r213,lp605eefc965r243,lp605eefc965r238,lp605eefc965r244],[3,5303965839,5664951993,3605125101,111823528140,51462746060,44729403120,29819607880,66074083470,22364706060,30,6467938545,9121670583,37274509700,20503744575,71861328282,3605875377,3206865126,67094117580]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r212,lp605eefc965r213,lp605eefc965r214,lp605eefc965r215,lp605eefc965r244],[3,5303965839,5664951993,3605125101,111823528140,51462746060,44729403120,29819607880,66074083470,22364706060,30,6467938545,9121670583,37274509700,7277273820,71861328282,13226470755,3206865126,67094117580]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r167,lp605eefc965r168,lp605eefc965r241,lp605eefc965r217,lp605eefc965r212,lp605eefc965r218,lp605eefc965r219,lp605eefc965r245,lp605eefc965r246,lp605eefc965r247],[1,1888317331,1201708367,25475585238,28991344480,66835361965,29479596510,10,2155979515,24725457433,3040556861,2155979515,1767988613,17460334056,19007647013,9642944627,25871754380,3630586455,1068955042]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r167,lp605eefc965r168,lp605eefc965r241,lp605eefc965r217,lp605eefc965r212,lp605eefc965r218,lp605eefc965r219,lp605eefc965r245,lp605eefc965r248,lp605eefc965r215],[1,1888317331,1201708367,25475585238,28991344480,66835361965,29479596510,10,2155979515,24725457433,3040556861,2155979515,1767988613,16169866630,19007647013,9642944627,25871754380,3630586455,1068955042]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r167,lp605eefc965r168,lp605eefc965r169,lp605eefc965r212,lp605eefc965r213,lp605eefc965r222,lp605eefc965r249,lp605eefc965r250,lp605eefc965r251,lp605eefc965r252,lp605eefc965r253],[3,5303965839,111823528140,111823520700,88438789330,200,30,6467938545,85403718434,9121670583,8176469500,85768936341,161320151722,8176471300,5664951993,3605125101,46641687556,3206865126,55911764650]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r167,lp605eefc965r168,lp605eefc965r169,lp605eefc965r212,lp605eefc965r213,lp605eefc965r222,lp605eefc965r250,lp605eefc965r254,lp605eefc965r255,lp605eefc965r256,lp605eefc965r253],[3,5303965839,111823528140,111823520700,88438789330,200,30,6467938545,85403718434,9121670583,8176469500,67240256660,161320151722,8176471300,3605125101,52306639549,5664951993,3206865126,55911764650]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r167,lp605eefc965r168,lp605eefc965r169,lp605eefc965r212,lp605eefc965r213,lp605eefc965r222,lp605eefc965r249,lp605eefc965r250,lp605eefc965r257,lp605eefc965r226,lp605eefc965r253],[3,5303965839,111823528140,111823520700,88438789330,200,30,6467938545,85403718434,9121670583,8176469500,37381672993,161320151722,8176471300,5664951993,3605125101,46641687556,3206865126,55911764650]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r167,lp605eefc965r212,lp605eefc965r222,lp605eefc965r223,lp605eefc965r224,lp605eefc965r225,lp605eefc965r226,lp605eefc965r227,lp605eefc965r239,lp605eefc965r258,lp605eefc965r259,lp605eefc965r260,lp605eefc965r261],[1,1767988613,26494611805,25871751380,29479596510,10,26881436948,3354177,45845080800,20775635626,1888317331,1201708367,1068955042,14128245620,2155979515,10779897575,129358771100,5583361199,5845080600]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r170,lp605eefc965r212,lp605eefc965r222,lp605eefc965r223,lp605eefc965r224,lp605eefc965r225,lp605eefc965r226,lp605eefc965r227,lp605eefc965r239,lp605eefc965r231,lp605eefc965r258,lp605eefc965r262],[4,7071954452,133895253215,36486671132,117918386040,40,5583361199,182433412460,13416708,71713099220,83102542504,7553269324,4806833468,4275820168,123513316868,3040556861,63740942270,15202784305,88286901580]⟩,⟨[lp605eefc965r208,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r168,lp605eefc965r169,lp605eefc965r170,lp605eefc965r230,lp605eefc965r157,lp605eefc965r217,lp605eefc965r212,lp605eefc965r222,lp605eefc965r249,lp605eefc965r250,lp605eefc965r263,lp605eefc965r264,lp605eefc965r253],[1,16380958954,37274506900,29479596510,10,2155979515,3040556861,2725490100,200,3787177626,20893550426,1767988613,3093244762,2725490500,1888317331,1201708367,6179916283,1068955042,6296890824]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r168,lp605eefc965r241,lp605eefc965r212,lp605eefc965r213,lp605eefc965r265,lp605eefc965r266,lp605eefc965r267,lp605eefc965r268,lp605eefc965r162,lp605eefc965r269],[4,7071954452,4806833468,90138844500,238824581010,117918374040,40,8623918060,5217342379,6944885065,45069422890,12448467248,124954689316,58959193020,72848962350,-104028615910,32205086810,7553269324,4275820168]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r212,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r270,lp605eefc965r271],[3,5303965839,5664951993,3605125101,89458822080,51462746060,44729403120,7454901820,43709377410,30,6467938545,9121670583,37274509700,65523066,71861328282,22364706060,-67094117580,13226470755,3206865126]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r178,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r184,lp605eefc965r272,lp605eefc965r273,lp605eefc965r274,lp605eefc965r275,lp605eefc965r276,lp605eefc965r162,lp605eefc965r277,lp605eefc965r278],[3,5303965839,89458822080,51462746060,44729403120,7454901820,43709377410,30,6467938545,9121670583,37274509700,5729724783,71861328282,22364706060,-67094117580,13226470755,5664951993,3605125101,3206865126]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r168,lp605eefc965r241,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r281,lp605eefc965r282],[21,37127760873,39654663951,385636555476,33415099984,218353713046,400717750664,210,45275569815,63851694081,218353771846,368181322666,109176888023,-402234835406,65705331743,25235875707,22448055882,87471920911,12767745374]⟩]
private theorem lp605eefc965k13:FQ.allOk 18 lp605eefc965c13=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c14:List FQ.C:=[⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r168,lp605eefc965r241,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r283,lp605eefc965r284],[90,159118975170,169948559790,2919173210216,888065770220,1812833502800,47735857120,900,194038156350,273650117490,935801879340,1928931686770,396297162990,-1899369446555,351796625396,108153753030,96205953780,273826334364,293444069861]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r285,lp605eefc965r286,lp605eefc965r229,lp605eefc965r227],[23,40663738099,43431298613,121440,64400,678030650730,230,49587528845,69932807803,103472092258,34500,-290655855828,12008158729,27639292441,24585965966,290655756928,14653710984,857313723100,919999793000]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r213,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r287,lp605eefc965r229,lp605eefc965r234,lp605eefc965r288],[3,5303965839,5664951993,112036936520,44814766472,66031401794,22407387736,30,6467938545,9121670583,71904009958,-67115458418,13247811593,3605125101,3206865126,106704190,111823529100,-14444326416,-67222162608]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r167,lp605eefc965r213,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r287,lp605eefc965r228,lp605eefc965r258],[3,5303965839,5664951993,112036936520,14444326416,44814766472,66031401794,22407387736,30,6467938545,111823529100,71904009958,-67115458418,13247811593,3605125101,3206865126,106704190,9121670583,67222162608]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r168,lp605eefc965r241,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r289,lp605eefc965r290],[36,63647590068,67979423916,729547149104,355226308088,725133401120,19094342848,360,77615262540,109460046996,374320751736,1201929911751,158518865196,-532839616932,226790097567,43261501212,38482381512,453816323380,884173560423]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r168,lp605eefc965r241,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r291,lp605eefc965r292],[36,63647590068,67979423916,729547149104,355226308088,725133401120,19094342848,360,77615262540,109460046996,374320751736,634659507526,158518865196,-691291195031,113336016722,43261501212,38482381512,136913167182,158451578099]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r293],[3,5303965839,5664951993,87922281744,49157935556,43961132952,6686631652,44477647578,30,6467938545,9121670583,37274509700,70836968058,21980570976,-66581937468,13034403213,3605125101,3206865126,640225140]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r294,lp605eefc965r295],[12,21215863356,22659807972,707510307600,730363513160,353755122120,204657116920,120,25871754180,36486682332,149098038800,505736110122,176877579060,-377521868817,96615260430,14420500404,12827460504,22238823789,130872042174]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r296,lp605eefc965r297],[3,5303965839,5664951993,202293375516,182590878290,88438780530,51164279230,30,6467938545,9121670583,37274509700,134376464598,44219394765,-98351685738,25742302521,3605125101,3206865126,6353949654,40660447611]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r212,lp605eefc965r213,lp605eefc965r265,lp605eefc965r267,lp605eefc965r279,lp605eefc965r163,lp605eefc965r280,lp605eefc965r298],[6,10607931678,11329903986,353755153800,365181756580,176877561060,102328558460,60,12935877090,18243341166,74549019400,7412941263,260280996324,88438789530,-192467405040,48307630215,7210250202,6413730252,72848962350]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r302,lp605eefc965r303],[9,15911897517,10815375303,250226908266,1080130954986,908540419404,265316368590,90,19403815635,93580187934,65839860519,123343209258,109502580162,170307697074,-38403471532,16994855979,9620595378,27365011749,22912773748]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r304,lp605eefc965r305],[12,21215863356,14420500404,31531614978,524740147935,886047641745,353755158120,120,16750083597,118692470190,268211758074,705705089046,587870773308,-111336936022,22659807972,12827460504,9121670583,20813864408,42596151498]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r306,lp605eefc965r307],[12,21215863356,14420500404,114787072610,524740147935,886047641745,353755158120,120,16750083597,118692470190,268211758074,705705089046,587870773308,-111336936022,22659807972,12827460504,9121670583,20813864408,21782287090]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r308,lp605eefc965r309,lp605eefc965r229],[36,63647590068,43261501212,383925374560,862065622665,2302065514665,1061265474360,360,50250250791,685942804032,1761037856568,1526227379544,-294446651336,67979423916,38482381512,27365011749,220698220144,263167644920,1068232231710]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r167,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r310,lp605eefc965r258],[4,7071954452,4806833468,36527868836,150959624221,310959612221,117918386040,40,5583361199,118692470190,94607385460,250845427988,206363856640,-38846800708,7553269324,4275820168,3040556861,1411681140,55174555036]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r311,lp605eefc965r312],[4,7071954452,4806833468,10510538326,174913382645,295349213915,117918386040,40,5583361199,39564156730,89403919358,235235029682,195956924436,-38846800708,7553269324,4275820168,3040556861,10406932204,14198717166]⟩]
private theorem lp605eefc965k14:FQ.allOk 18 lp605eefc965c14=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c15:List FQ.C:=[⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r313,lp605eefc965r314],[9,15911897517,10815375303,250226908266,1080130954986,908540419404,265316368590,90,19403815635,93580187934,65839860519,123343209258,109502580162,170307697074,-38403471532,16994855979,9620595378,27365011749,22912773748]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r315,lp605eefc965r316],[12,21215863356,14420500404,31531614978,524740147935,886047641745,353755158120,120,16750083597,118692470190,268211758074,748301240544,673063076304,-125535653188,22659807972,12827460504,9121670583,121173307252,35981004256]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r74,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r317,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r313,lp605eefc965r318,lp605eefc965r319],[12,21215863356,14420500404,4384214576677,378120440345,353755158120,120,25871754180,124773583912,1589507666217,375140426850,787483322637,999588481212,-179956554006,22659807972,12827460504,36486682332,306604630743,852162696927]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r320,lp605eefc965r321],[12,21215863356,14420500404,114787072610,524740147935,886047641745,353755158120,120,16750083597,118692470190,268211758074,705705089046,587870773308,-111336936022,22659807972,12827460504,9121670583,20813864408,21782287090]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r322,lp605eefc965r323],[12,21215863356,14420500404,114787072610,524740147935,886047641745,353755158120,120,16750083597,118692470190,268211758074,705705089046,587870773308,-111336936022,22659807972,12827460504,9121670583,20813864408,21782287090]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r324],[4,7071954452,4806833468,48373784102,288503119973,295349213915,117918386040,40,5583361199,39564156730,79938107914,221036312516,28397434332,205422735880,-38846800708,7553269324,4275820168,3040556861,941120760]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r239,lp605eefc965r325,lp605eefc965r326],[12,21215863356,14420500404,114787072610,524740147935,886047641745,353755158120,120,16750083597,118692470190,268211758074,727487376136,587870773308,-111336936022,22659807972,12827460504,9121670583,20813864408,43564574180]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r189,lp605eefc965r327,lp605eefc965r328,lp605eefc965r329,lp605eefc965r330],[3,5303965839,3605125101,1266611763600,1237513715720,88438789530,30,55911764550,129017734266,559117647300,1180562201478,-221602941075,5664951993,3206865126,46790093967,186372549620,149098038880,22364705880,38261473215]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r189,lp605eefc965r331,lp605eefc965r332],[7,12375920291,8411958569,238797382160,109098019400,109098039000,206357175570,70,130460783950,22124183500,-42725488500,42725489900,-28518261618,4769608025,13218221317,7482685294,109176885923,15091856605,46854044846]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r333],[6,10607931678,7210250202,157147142780,769094509390,465691558440,176877579060,60,111823529100,97929342200,127538244050,320512498156,-60591150000,11329903986,6413730252,93580187934,33249956750,6467938545,2958980432]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r166,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r334,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r189,lp605eefc965r335,lp605eefc965r336,lp605eefc965r227],[6,10607931678,7210250202,1018293208090,176877579060,60,111823529100,2958980432,92467760450,212723895900,35070483600,320512498156,-60591150000,11329903986,6413730252,93580187934,232845779220,6467938545,602204532120]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r317,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r301,lp605eefc965r162,lp605eefc965r247,lp605eefc965r189,lp605eefc965r337,lp605eefc965r338],[3,5303965839,3605125101,465851617320,241805148385,88438789530,30,55911764550,23039285366,344046459935,150008302625,435220456950,332734610278,-62635267725,5664951993,3206865126,46790093967,47144143650,6467938545]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r248,lp605eefc965r339,lp605eefc965r239],[4,7071954452,7553269324,4806833468,48373784102,288503119973,295349213915,117918386040,40,5583361199,39564156730,15131371472,79938107914,221036312516,28397434332,205422735880,38846800708,4275820168,3040556861]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r248,lp605eefc965r339,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329],[6,10607931678,11329903986,7210250202,157147142780,769094509390,465691558440,176877579060,60,111823529100,26565305438,97929342200,127538244050,320512498156,60591150000,6413730252,93580187934,33249956750,6467938545]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r334,lp605eefc965r223,lp605eefc965r248,lp605eefc965r339,lp605eefc965r189,lp605eefc965r335,lp605eefc965r336],[6,10607931678,11329903986,7210250202,416088675970,401469688080,176877579060,60,111823529100,26565305438,92467760450,212723895900,35070483600,320512498156,60591150000,6413730252,93580187934,32110935180,6467938545]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r317,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r248,lp605eefc965r339,lp605eefc965r189,lp605eefc965r337,lp605eefc965r338],[3,5303965839,5664951993,3605125101,465851617320,241805148385,88438789530,30,55911764550,67182140594,344046459935,150008302625,435220456950,332734610278,62635267725,3206865126,46790093967,47144143650,6467938545]⟩]
private theorem lp605eefc965k15:FQ.allOk 18 lp605eefc965c15=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c16:List FQ.C:=[⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r215,lp605eefc965r340,lp605eefc965r239],[4,7071954452,7553269324,4806833468,48373784102,288503119973,295349213915,117918386040,40,5583361199,39564156730,36874891508,79938107914,221036312516,28397434332,205422735880,4275820168,38846800708,3040556861]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r267,lp605eefc965r300,lp605eefc965r223,lp605eefc965r215,lp605eefc965r340,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329],[6,10607931678,11329903986,7210250202,157147142780,769094509390,465691558440,176877579060,60,111823529100,61501534430,97929342200,127538244050,320512498156,6413730252,60591150000,93580187934,33249956750,6467938545]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r334,lp605eefc965r223,lp605eefc965r215,lp605eefc965r340,lp605eefc965r189,lp605eefc965r335,lp605eefc965r336],[6,10607931678,11329903986,7210250202,416088675970,401469688080,176877579060,60,111823529100,61501534430,92467760450,212723895900,35070483600,320512498156,6413730252,60591150000,93580187934,32110935180,6467938545]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r317,lp605eefc965r299,lp605eefc965r267,lp605eefc965r223,lp605eefc965r215,lp605eefc965r340,lp605eefc965r189,lp605eefc965r337,lp605eefc965r338],[3,5303965839,5664951993,3605125101,241805148385,465851617320,88438789530,30,55911764550,116989947815,585851608320,150008302625,435220456950,332734610278,3206865126,62635267725,46790093967,47144143650,6467938545]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r212,lp605eefc965r265,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r344],[3,5664951993,3605125101,89458822080,51462746060,44729403120,7454901820,43709377410,30,6467938545,9121670583,37274509700,12796553874,22364706060,-67094117580,-77165294121,-5303965839,3206865126,13226470755]⟩,⟨[lp605eefc965r208,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r212,lp605eefc965r265,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r345,lp605eefc965r162],[3,3605125101,89458822080,51462746060,44729403120,7454901820,43709377410,30,6467938545,9121670583,37274509700,5235035112,22364706060,-67094117580,-77165294121,-5303965839,3206865126,13226470755,5664951993]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r240,lp605eefc965r241,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r239],[4,7553269324,4806833468,48373784102,288503119973,295349213915,117918386040,40,5583361199,39564156730,618848168,79938107914,221036312516,28397434332,198350781428,-7071954452,4275820168,38846800708,3040556861]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r347,lp605eefc965r348],[44,83085962564,52875168148,192773009582,2366544804910,3415071428560,1297102246440,440,820039213400,484328395375,1804993259322,-77791498972,47034021848,358174989368,686254711516,711473244350,47431549330,344640442528,356819899747]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r349,lp605eefc965r350],[44,83085962564,52875168148,192773009582,2366544804910,3415071428560,1297102246440,440,820039213400,484328395375,1804993259322,-77791498972,47034021848,358174989368,686254711516,711473244350,47431549330,344640442528,356819899747]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r351,lp605eefc965r352],[44,83085962564,52875168148,192773009582,2366544804910,3415071428560,1297102246440,440,820039213400,484328395375,1804993259322,-77791498972,47034021848,358174989368,686254711516,711473244350,47431549330,344640442528,356819899747]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r353,lp605eefc965r354],[44,83085962564,52875168148,192773009582,2366544804910,3415071428560,1297102246440,440,820039213400,484328395375,1804993259322,-77791498972,47034021848,358174989368,686254711516,711473244350,47431549330,344640442528,356819899747]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r355,lp605eefc965r356,lp605eefc965r357],[2,3776634662,2403416734,269253310885,107570218405,155230519480,58959193020,20,37274509700,-26888711925,-7498599191,-3535977226,2137910084,31193395978,32339692925,2155979515,8263530633,80788200000,89543747342]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r327,lp605eefc965r328,lp605eefc965r329,lp605eefc965r358,lp605eefc965r359],[12,22659807972,14420500404,322024375740,715785160420,353755158120,120,223647058200,196709645349,621511054854,-21215863356,12827460504,121182300000,187160375868,107798978230,86239179320,12935877090,129240165948,126687283101]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r327,lp605eefc965r328,lp605eefc965r329,lp605eefc965r360,lp605eefc965r361],[12,22659807972,14420500404,322024375740,715785160420,353755158120,120,223647058200,196709645349,621511054854,-21215863356,12827460504,121182300000,187160375868,107798978230,86239179320,12935877090,129240165948,126687283101]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r299,lp605eefc965r300,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r329,lp605eefc965r362,lp605eefc965r363],[8,15106538648,9613666936,594330109925,287765858171,520550138171,222780860251,235836772080,80,149098038800,45513893217,21803924000,-29994396764,-14143908904,8551640336,124773583912,8623918060,323152800000,341647928102]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r327,lp605eefc965r329,lp605eefc965r364,lp605eefc965r365],[4,7553269324,4806833468,86239179320,21102279260,181102267260,117918386040,40,74549019400,65569881783,207170351618,-7071954452,4275820168,40394100000,62386791956,64679385850,4311959030,43080055316,42229094367]⟩]
private theorem lp605eefc965k16:FQ.allOk 18 lp605eefc965c16=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c17:List FQ.C:=[⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r329,lp605eefc965r366,lp605eefc965r367,lp605eefc965r368],[4,7553269324,4806833468,379490653588,21102279260,181102267260,146625737134,117918386040,40,74549019400,-45513893217,-14997198382,-7071954452,4275820168,62386791956,4311959030,57992253617,275984508834,114408108834]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r299,lp605eefc965r300,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r329,lp605eefc965r369,lp605eefc965r370],[8,15106538648,9613666936,917482909925,1903529858171,843702938171,222780860251,235836772080,80,149098038800,45513893217,344956724000,-29994396764,-14143908904,8551640336,124773583912,8623918060,323152800000,987953528102]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r327,lp605eefc965r329,lp605eefc965r371,lp605eefc965r372],[4,7553269324,4806833468,86239179320,21102279260,181102267260,117918386040,40,74549019400,65569881783,207170351618,-7071954452,4275820168,40394100000,62386791956,64679385850,4311959030,43080055316,42229094367]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r299,lp605eefc965r300,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r329,lp605eefc965r373,lp605eefc965r374],[8,15106538648,9613666936,917482909925,1903529858171,843702938171,222780860251,235836772080,80,149098038800,45513893217,344956724000,-29994396764,-14143908904,8551640336,124773583912,8623918060,323152800000,987953528102]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r317,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r375,lp605eefc965r376,lp605eefc965r377],[174,328567215594,209097255858,3759999376720,5129449792740,1740,3242882343900,2000000092880,-105891148577,3095548283108,-307630018662,185998177308,681441165950,2713825450086,1200000008400,79999999400,215140436810,1873982406246,2105891150977]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r299,lp605eefc965r300,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r378,lp605eefc965r379,lp605eefc965r380],[8,15106538648,9613666936,368319382419,51124883141,183458296349,183458318749,235836772080,80,149098038800,45513893217,46916640698,-29994396764,-14143908904,8551640336,124773583912,46916639098,17247836120,21803922400]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r327,lp605eefc965r329,lp605eefc965r378,lp605eefc965r381,lp605eefc965r382],[4,7553269324,4806833468,86239179320,21102279260,181102267260,117918386040,40,74549019400,124818054125,325666696302,-7071954452,4275820168,62386791956,64679385850,4311959030,17019077975,161576400000,681327789368]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r300,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r383],[6,11329903986,7210250202,157147142780,769094509390,465691558440,176877579060,60,111823529100,97929342200,127538244050,309904566478,-10607931678,6413730252,60591150000,93580187934,33249956750,6467938545,1701921898]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r384,lp605eefc965r385],[22,41542981282,26437584074,96386504791,1183272402455,1707535714280,648551123220,220,410019606700,420574147561,902496629661,-38895749486,23517010924,179087494684,343127355758,355736622175,23715774665,172320221264,356819899747]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r327,lp605eefc965r328,lp605eefc965r329,lp605eefc965r386],[6,11329903986,7210250202,161012187870,357892580210,176877579060,60,111823529100,129240165948,161698464225,246135444453,-10607931678,6413730252,60591150000,93580187934,53899489115,43119589660,6467938545,191307366075]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r334,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r335,lp605eefc965r336,lp605eefc965r227],[6,11329903986,7210250202,1018293208090,176877579060,60,111823529100,1701921898,92467760450,212723895900,35070483600,309904566478,-10607931678,6413730252,60591150000,93580187934,232845779220,6467938545,602204532120]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r212,lp605eefc965r317,lp605eefc965r299,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r346,lp605eefc965r189,lp605eefc965r337,lp605eefc965r338],[3,5664951993,3605125101,465851617320,241805148385,88438789530,30,55911764550,11630858524,344046459935,150008302625,435220456950,327430644439,-5303965839,3206865126,62635267725,46790093967,47144143650,6467938545]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r241,lp605eefc965r217,lp605eefc965r212,lp605eefc965r265,lp605eefc965r267,lp605eefc965r387,lp605eefc965r343,lp605eefc965r388],[3,5664951993,3605125101,89458822080,51462746060,44729403120,7454901820,43709377410,30,6467938545,9121670583,37274509700,5303965839,5299057626,22364706060,-67094117580,-77165294121,3206865126,13226470755]⟩,⟨[lp605eefc965r208,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r178,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r184,lp605eefc965r389,lp605eefc965r272,lp605eefc965r274,lp605eefc965r275,lp605eefc965r390,lp605eefc965r278,lp605eefc965r391,lp605eefc965r162,lp605eefc965r277],[3,89458822080,51462746060,44729403120,7454901820,43709377410,30,6467938545,9121670583,37274509700,5303965839,1342663965,22364706060,-67094117580,-77165294121,3206865126,13226470755,5664951993,3605125101]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r154,lp605eefc965r240,lp605eefc965r241,lp605eefc965r217,lp605eefc965r212,lp605eefc965r299,lp605eefc965r267,lp605eefc965r300,lp605eefc965r387,lp605eefc965r343,lp605eefc965r392],[3,5664951993,3605125101,77327855700,323556969330,308927920190,88438789530,30,9121670583,6467938545,37274509700,5303965839,2964346236,28027733895,53276630530,24338632610,51465266519,3206865126,10891759365]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r236,lp605eefc965r151,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r240,lp605eefc965r241,lp605eefc965r212,lp605eefc965r299,lp605eefc965r300,lp605eefc965r393,lp605eefc965r394,lp605eefc965r343],[6,11329903986,7210250202,189779409655,116034325075,183367632075,22965685025,176877579060,60,10891759365,18243341166,2044117725,74549019400,8001338942,31823528900,24529413900,2640301844,10607931678,6413730252]⟩]
private theorem lp605eefc965k17:FQ.allOk 18 lp605eefc965c17=true:=by decide +kernel
@[reducible] private noncomputable def lp605eefc965c18:List FQ.C:=[⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r178,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r184,lp605eefc965r272,lp605eefc965r273,lp605eefc965r222,lp605eefc965r277,lp605eefc965r395,lp605eefc965r396,lp605eefc965r397,lp605eefc965r398],[3,5303965839,111823528140,51462746060,44729403120,29819607880,66074083470,22364706060,30,6467938545,9121670583,37274509700,35448348156,71861328282,52905883020,3605125101,5664951993,11108577402,3206865126,16773529395]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r178,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r184,lp605eefc965r272,lp605eefc965r273,lp605eefc965r222,lp605eefc965r399,lp605eefc965r400,lp605eefc965r401,lp605eefc965r402,lp605eefc965r398],[3,5303965839,111823528140,51462746060,44729403120,29819607880,66074083470,22364706060,30,6467938545,9121670583,37274509700,56057903730,71861328282,52905883020,3605125101,13168404294,5664951993,3206865126,16773529395]⟩,⟨[lp605eefc965r208,lp605eefc965r149,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r178,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r184,lp605eefc965r272,lp605eefc965r273,lp605eefc965r222,lp605eefc965r395,lp605eefc965r403,lp605eefc965r404,lp605eefc965r405,lp605eefc965r398],[3,5303965839,111823528140,51462746060,44729403120,29819607880,66074083470,22364706060,30,6467938545,9121670583,37274509700,65337555318,71861328282,52905883020,5664951993,11108577402,3605125101,3206865126,16773529395]⟩,⟨[lp605eefc965r208,lp605eefc965r166,lp605eefc965r74,lp605eefc965r176,lp605eefc965r178,lp605eefc965r151,lp605eefc965r211,lp605eefc965r161,lp605eefc965r153,lp605eefc965r154,lp605eefc965r184,lp605eefc965r389,lp605eefc965r272,lp605eefc965r222,lp605eefc965r277,lp605eefc965r395,lp605eefc965r399,lp605eefc965r406,lp605eefc965r407,lp605eefc965r398],[3,111823528140,51462746060,44729403120,29819607880,66074083470,22364706060,30,6467938545,9121670583,37274509700,5303965839,128647967907,52905883020,2117143077,5664951993,1487982024,77165294121,3206865126,16773529395]⟩,⟨[lp605eefc965r208,lp605eefc965r209,lp605eefc965r210,lp605eefc965r74,lp605eefc965r176,lp605eefc965r151,lp605eefc965r161,lp605eefc965r168,lp605eefc965r408,lp605eefc965r409,lp605eefc965r267,lp605eefc965r341,lp605eefc965r342,lp605eefc965r343,lp605eefc965r189,lp605eefc965r328,lp605eefc965r329,lp605eefc965r410,lp605eefc965r411,lp605eefc965r412],[2,3776634662,2403416734,269268685750,263029497710,58959193020,20,37274509700,107798978230,107798978230,89358771620,-7498599191,-3535977226,2137910084,31193395978,86239182040,2155979515,89358772660,80788200000,224231436457]⟩]
private theorem lp605eefc965k18:FQ.allOk 19 lp605eefc965c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x398taltr7 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp605eefc965k9 0 ζ h.q.hc h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 re un ue ezr kwz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f9 lp605eefc965k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp605eefc965k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor hmin ezr erz z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp605eefc965k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av hmin ezr erz az z0x0 z0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut hmin ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut hmin ez erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp605eefc965k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp605eefc965k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 5 ζ h.pay.pos h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 hmin ezr z0x0 z0x1 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hmin hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin hz.hw z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin hz.hw z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 9 ζ h.pay.pos h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hmin erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp605eefc965k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp605eefc965k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut hmin hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hmin hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin hz.hw z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin hz.hw z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp605eefc965k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp605eefc965k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut hmin hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 14 ζ h.pay.pos h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hmin hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin hz.hw z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hmin hz.hw z0x0 z0x1 d1x0 d2x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f9 lp605eefc965k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp605eefc965k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor hmin ezr erz z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz um hmin ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut hmin ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut hmin ez erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut hmin ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 4 ζ h.pay.pos h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hmin erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut hmin ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut hmin ez z0x0 z0x1 d0x0 d1x0 d1x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f9 lp605eefc965k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp605eefc965k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor hmin ezr erz z0x0 z0x1 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut av hmin ezr erz az z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp605eefc965k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos um ut uv uk hmin ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·by_cases tt:0<T
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.q.hK h.bi h.so h.cz h.pay.pos ut uk hmin hg z0x1 d0x0 (h.pay.fixed67 tt)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av uk hmin hg lf z0x1 d0x0 (le_of_not_gt tt)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hmin gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm hmin gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm hmin gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp605eefc965k18 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk hX lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp605eefc965k18 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg hk xmu wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp605eefc965k18 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 11 ζ h.q.hc h.q.hr h.q.hs h.bi h.cz h.pay.pos re ut ue hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 12 ζ h.q.hc h.q.hr h.q.hs h.bi h.cz h.pay.pos re ue hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases splitGap53 h.modT (by decide) (1) with d3x0|d3x0
       ·rcases step53 r (1) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz um hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x2 d2x4 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0 d2x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 13 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pos uk ur ue hmin hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp605eefc965k12 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin hk hs g0x0 wax0 wax1 wax2 d0x0 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp605eefc965k18 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hmin hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 11 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos ut uv uk ur ue cm hmin hk lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact False.elim (FQ.f9 lp605eefc965k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lp605eefc965k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitMultiple53 hgre (by decide) (-101) with d0x0|d0x0
    ·rcases splitMultiple53 hkpe (by decide) (334) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k13 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitMultiple53 hgap (by decide) (309) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (335) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lp605eefc965k5 0 h.q.hv.1 h.q.ha h.b0 h.so ie d0x0 d2x0 d3x0)
       ·rcases splitMultiple53 hgre (by decide) (-102) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (2023) with d5x0|d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d2x0 d6x0 d7x0 d7x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d2x0 d6x1 d6x2
         ·rcases step53 G (2076) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d5x0 d6x0
          ·rcases splitMultiple53 hwke (by decide) (2024) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lp605eefc965k4 0 high.eq g0x0 wax0 d4x0 d6x0 d7x0)
           ·rcases splitGap53 h.q.hp (by decide) (726) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lp605eefc965k4 1 hg high.eq wax0 d4x0 d7x0 d8x0)
            ·rcases splitMultiple53 hgap (by decide) (312) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d8x0 d9x0
             ·rcases splitMultiple53 hgre (by decide) (-103) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 d9x0 d10x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 d3x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 av hmin hg la high.eq wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp605eefc965k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x0]
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0 d3x0
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp605eefc965k6 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d4x0 d5x0)
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp605eefc965k6 6 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d4x0 d5x0 d6x0)
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d6x0 d7x0
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lp605eefc965k6 7 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d7x0 d8x0)
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d1x1 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d1x1 d7x0 d10x2
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·exact False.elim (FQ.f9 lp605eefc965k6 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d9x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp605eefc965k4 2 high.eq g0x0 wax0 d9x0 d10x0 d11x0)
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·exact False.elim (FQ.f9 lp605eefc965k6 9 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d11x0 d12x0)
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k14 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d11x0 d13x0
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·exact False.elim (FQ.f9 lp605eefc965k6 10 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d13x0 d14x0)
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·exact False.elim (FQ.f9 lp605eefc965k6 11 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 wax0 d15x0 d16x0)
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·exact False.elim (FQ.f6 lp605eefc965k3 0 g0x0 wax0 d15x0 d16x0 d17x0)
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·linarith only[h.pay.pos,h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d17x0,d18x0]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d18x0 d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·exact False.elim (FQ.f9 lp605eefc965k6 12 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d19x0 d20x0)
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lp605eefc965k4 3 h.q.he.2 hg high.eq wax0 d19x0 d20x0 d21x0)
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d21x0 d22x0
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor av ie high.eq high.w2 g0x0 wax0 wax1 wax2 d18x0 d22x0 d23x0
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d23x0 d24x0
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·exact False.elim (FQ.f9 lp605eefc965k6 13 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d24x0 d25x0)
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d25x0 d26x0
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·exact False.elim (FQ.f9 lp605eefc965k6 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d26x0 d27x0)
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lp605eefc965k4 4 high.eq g0x0 wax0 d26x0 d27x0 d28x0)
                                ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d28x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d14x0 d15x0
    ·rcases step53 p (6773) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 7 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 10 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut hmin lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp605eefc965k3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp605eefc965k0 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av hmin lm high.eq high.w2 g0x0 wax0 y7 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz ut hmin lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k15 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp605eefc965k0 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av hmin lm high.eq high.w2 g0x0 wax1 ge8 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz ut hmin lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 5 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp605eefc965k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av hmin lm high.eq high.w2 g0x0 g0x1 y d0x0 d2x1
    ·rcases splitMultiple53 hrp (by decide) (-684) with d2x0|d2x0
     ·rcases splitMultiple53 hkpe (by decide) (726) with d3x0|d3x0
      ·exact False.elim (FQ.f9 lp605eefc965k6 15 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d0x0 d1x1 d2x0 d3x0)
      ·rcases splitMultiple53 hgap (by decide) (684) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d3x0 d4x0
       ·rcases splitMultiple53 hkpe (by decide) (727) with d5x0|d5x0
        ·exact False.elim (FQ.f7 lp605eefc965k4 5 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d4x0 d5x0)
        ·rcases splitMultiple53 hgap (by decide) (685) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d5x0 d6x0
         ·rcases splitMultiple53 hkpe (by decide) (728) with d7x0|d7x0
          ·exact False.elim (FQ.f7 lp605eefc965k4 6 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d6x0 d7x0)
          ·rcases splitMultiple53 hgap (by decide) (686) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d7x0 d8x0
           ·rcases splitMultiple53 hkpe (by decide) (729) with d9x0|d9x0
            ·exact False.elim (FQ.f7 lp605eefc965k4 7 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d8x0 d9x0)
            ·rcases splitMultiple53 hgap (by decide) (687) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d9x0 d10x0
             ·rcases splitMultiple53 hkpe (by decide) (730) with d11x0|d11x0
              ·exact False.elim (FQ.f7 lp605eefc965k4 8 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d10x0 d11x0)
              ·rcases splitMultiple53 hrp (by decide) (-689) with d12x0|d12x0
               ·rcases splitMultiple53 hkpe (by decide) (731) with d13x0|d13x0
                ·exact False.elim (FQ.f9 lp605eefc965k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d0x0 d1x1 d12x0 d13x0)
                ·rcases splitGap53 h.q.hp (by decide) (1376) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d1x0 d1x2 d1x3 d12x0 d13x0 d14x0
                 ·rcases splitMultiple53 hgap (by decide) (689) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 12 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d1x3 d14x0 d15x0
                  ·rcases splitMultiple53 hwke (by decide) (4221) with d16x0|d16x0
                   ·exact False.elim (FQ.f7 lp605eefc965k4 9 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d15x0 d16x0)
                   ·rcases step53 G (4136) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp605eefc965k18 4 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn ya high.eq g0x0 g0x1 y d1x0 d1x2 d1x3 d15x0 d16x0 d17x0
                    ·rcases splitMultiple53 hwke (by decide) (4222) with d18x0|d18x0
                     ·exact False.elim (FQ.f9 lp605eefc965k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d0x0 d17x0 d18x0)
                     ·rcases splitGap53 h.q.hp (by decide) (1378) with d19x0|d19x0
                      ·exact False.elim (FQ.f6 lp605eefc965k3 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d17x0 d19x0)
                      ·rcases splitMultiple53 hgap (by decide) (690) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 13 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d1x3 d19x0 d20x0
                       ·rcases splitMultiple53 hwke (by decide) (4227) with d21x0|d21x0
                        ·exact False.elim (FQ.f7 lp605eefc965k4 10 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d20x0 d21x0)
                        ·rcases step53 k (2933) with d22x0|d22x0
                         ·exact False.elim (FQ.f7 lp605eefc965k4 11 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d21x0 d22x0)
                         ·rcases splitGap53 h.q.hp (by decide) (1380) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut lm high.w2 g0x0 g0x1 y d1x0 d1x3 d22x0 d23x0
                          ·rcases splitMultiple53 hgap (by decide) (691) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k16 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3 d23x0 d24x0
                           ·rcases step53 k (2937) with d25x0|d25x0
                            ·exact False.elim (FQ.f7 lp605eefc965k4 12 h.q.he.2 h.q.ha high.eq g0x0 d0x0 d1x1 d24x0 d25x0)
                            ·rcases splitMultiple53 hwke (by decide) (4234) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut high.eq g0x0 g0x1 y d1x0 d1x3 d24x0 d25x0 d26x0
                             ·rcases splitGap53 h.q.hp (by decide) (1382) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut lm high.w2 g0x0 g0x1 y d1x0 d1x3 d26x0 d27x0
                              ·rcases splitMultiple53 hgap (by decide) (692) with d28x0|d28x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3 d27x0 d28x0
                               ·rcases step53 p (3408) with d29x0|d29x0
                                ·exact False.elim (FQ.f10 lp605eefc965k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 d0x0 d1x1 d1x3 d28x0 d29x0)
                                ·rcases splitMultiple53 hwke (by decide) (4240) with d30x0|d30x0
                                 ·rcases splitMultiple53 hb0 (by omega) (11) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (129) with d32x0|d32x0
                                   ·exact False.elim (FQ.f7 lp605eefc965k4 13 high.eq g0x0 d26x0 d28x0 d31x0 d32x0)
                                   ·exact False.elim (FQ.f9 lp605eefc965k7 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d0x0 d30x0 d32x0)
                                  ·exact False.elim (FQ.f5 lp605eefc965k2 0 hmin d27x0 d30x0 d31x0)
                                 ·rcases splitGap53 h.q.hp (by decide) (1384) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut lm high.w2 g0x0 g0x1 y d1x0 d1x3 d30x0 d31x0
                                  ·rcases splitMultiple53 hgap (by decide) (693) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 4 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d29x0 d31x0 d32x0
                                   ·rcases step53 p (3413) with d33x0|d33x0
                                    ·exact False.elim (FQ.f10 lp605eefc965k8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 d0x0 d1x1 d1x3 d32x0 d33x0)
                                    ·rcases splitMultiple53 hwke (by decide) (4246) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut lm high.w2 g0x0 g0x1 y d1x0 d32x0 d33x0 d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (130) with d35x0|d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d1x0 d1x1 d1x3 d32x0 d34x0 d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d35x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d11x0 d12x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 9 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d1x3 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 10 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut hmin lm high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lp605eefc965k3 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 11 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 11 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hmin la high.eq g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 13 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hmin la high.eq g0x0 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor av cm hmin lm high.eq high.w2 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp605eefc965k17 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor av hmin lm high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x398taltr7

section ProofsLocalPay71PriceProofG25663x354
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpcb5c14f5f1r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpcb5c14f5f1r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpcb5c14f5f1r2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpcb5c14f5f1r3:FQ.R:=.le (.mul (4) (.add (.k 215) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcb5c14f5f1r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpcb5c14f5f1r5:FQ.R:=.le (.add (.k 868) (.k 1)) (.v 1)
private noncomputable def lpcb5c14f5f1r6:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 217))
private noncomputable def lpcb5c14f5f1r7:FQ.R:=.le (.mul (4) (.add (.k 216) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcb5c14f5f1r8:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpcb5c14f5f1r9:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def lpcb5c14f5f1r10:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def lpcb5c14f5f1r11:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpcb5c14f5f1r12:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpcb5c14f5f1r13:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpcb5c14f5f1r14:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpcb5c14f5f1r15:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpcb5c14f5f1r16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpcb5c14f5f1r17:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpcb5c14f5f1r18:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpcb5c14f5f1r19:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpcb5c14f5f1r20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpcb5c14f5f1r21:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpcb5c14f5f1r22:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpcb5c14f5f1r23:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lpcb5c14f5f1r24:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpcb5c14f5f1r25:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lpcb5c14f5f1r26:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def lpcb5c14f5f1r27:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpcb5c14f5f1r28:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpcb5c14f5f1r29:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpcb5c14f5f1r30:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpcb5c14f5f1r31:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpcb5c14f5f1r32:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpcb5c14f5f1r33:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpcb5c14f5f1r34:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcb5c14f5f1r35:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpcb5c14f5f1r36:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 3))
private noncomputable def lpcb5c14f5f1r37:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 3))
private noncomputable def lpcb5c14f5f1r38:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 5)
private noncomputable def lpcb5c14f5f1r39:FQ.R:=.le (.v 4) (.k 172)
private noncomputable def lpcb5c14f5f1r40:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpcb5c14f5f1r41:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpcb5c14f5f1r42:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lpcb5c14f5f1r43:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lpcb5c14f5f1r44:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lpcb5c14f5f1r45:FQ.R:=.le (.v 6) (.k 10189)
private noncomputable def lpcb5c14f5f1r46:FQ.R:=.le (.v 4) (.neg (.k 2566))
private noncomputable def lpcb5c14f5f1r47:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcb5c14f5f1r48:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpcb5c14f5f1r49:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpcb5c14f5f1r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpcb5c14f5f1r51:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpcb5c14f5f1r52:FQ.R:=.le (.v 3) (.add (.add (.mul (2) (.v 4)) (.v 2)) (.k 1))
private noncomputable def lpcb5c14f5f1r53:FQ.R:=.le (.v 5) (.add (.v 4) (.v 2))
private noncomputable def lpcb5c14f5f1r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 5))) (.k 256)
private noncomputable def lpcb5c14f5f1r55:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 7)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 5))) (.v 3)) (.v 0)))) (.mul (15) (.sub (.k 1) (.v 0)))) (.mul (42) (.v 2))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 0))) (.v 1)) (.mul (2) (.v 2)))))
private noncomputable def lpcb5c14f5f1r56:FQ.R:=.le (.v 7) (.k 351)
private noncomputable def lpcb5c14f5f1r57:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpcb5c14f5f1r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lpcb5c14f5f1r59:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpcb5c14f5f1r60:FQ.R:=.le (.neg (.v 1)) (.v 2)
private noncomputable def lpcb5c14f5f1r61:FQ.R:=.le (.v 3) (.add (.v 2) (.v 1))
private noncomputable def lpcb5c14f5f1r62:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 2)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1)))) (.mul (40) (.v 5))) (.k 66)) (.mul (3) (.add (.add (.v 6) (.mul (8) (.v 7))) (.mul (4) (.v 3))))
private noncomputable def lpcb5c14f5f1r63:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpcb5c14f5f1r64:FQ.R:=.le (.v 5) (.k 511)
private noncomputable def lpcb5c14f5f1r65:FQ.R:=.le (.v 6) (.k 10193)
private noncomputable def lpcb5c14f5f1r66:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcb5c14f5f1r67:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpcb5c14f5f1r68:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpcb5c14f5f1r69:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpcb5c14f5f1r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpcb5c14f5f1r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpcb5c14f5f1r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (4) (.k 256))
private noncomputable def lpcb5c14f5f1r73:FQ.R:=.le (.v 7) (.k 204)
private noncomputable def lpcb5c14f5f1r74:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpcb5c14f5f1r75:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpcb5c14f5f1r76:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpcb5c14f5f1r77:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpcb5c14f5f1r78:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def lpcb5c14f5f1r79:FQ.R:=.le (.v 7) (.k 276)
private noncomputable def lpcb5c14f5f1r80:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def lpcb5c14f5f1r81:FQ.R:=.le (.v 5) (.k 3)
private noncomputable def lpcb5c14f5f1r82:FQ.R:=.le (.v 7) (.k 277)
private noncomputable def lpcb5c14f5f1r83:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpcb5c14f5f1r84:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpcb5c14f5f1r85:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpcb5c14f5f1r86:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpcb5c14f5f1r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpcb5c14f5f1r88:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpcb5c14f5f1r89:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcb5c14f5f1r90:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpcb5c14f5f1r91:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpcb5c14f5f1r92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpcb5c14f5f1r93:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpcb5c14f5f1r94:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpcb5c14f5f1r95:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 5)) (.v 6)
private noncomputable def lpcb5c14f5f1r96:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpcb5c14f5f1r97:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def lpcb5c14f5f1r98:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 8)) (.v 4)) (.v 9))
private noncomputable def lpcb5c14f5f1r99:FQ.R:=.eq (.v 8) (.k 256)
private noncomputable def lpcb5c14f5f1r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 9)) (.v 2))) (.mul (7) (.k 256))
private noncomputable def lpcb5c14f5f1r101:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.v 4)) (.v 5))) (.mul (4) (.v 10))) (.mul (10) (.v 7))) (.mul (48) (.v 3))) (.k 28)) (.v 6)
private noncomputable def lpcb5c14f5f1r102:FQ.R:=.le (.add (.k 276) (.k 1)) (.v 1)
private noncomputable def lpcb5c14f5f1r103:FQ.R:=.le (.v 6) (.k 789)
private noncomputable def lpcb5c14f5f1r104:FQ.R:=.le (.v 10) (.k 868)
private noncomputable def lpcb5c14f5f1r105:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def lpcb5c14f5f1r106:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 3))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpcb5c14f5f1r107:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 6))) (.v 5)) (.v 2))) (.mul (4) (.v 8))) (.mul (10) (.v 9))) (.mul (48) (.v 1))) (.k 28)) (.v 10)
private noncomputable def lpcb5c14f5f1r108:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def lpcb5c14f5f1r109:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 9))) (.mul (4) (.k 213))
private noncomputable def lpcb5c14f5f1r110:FQ.R:=.le (.v 10) (.k 817)
private noncomputable def lpcb5c14f5f1r111:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (8682503021) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-5026127994) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-13708636015) (.v 6))) (.mul (-5026135994) (.sub (.v 7) (.v 5)))) (.mul (3873538210) (.v 8))) (.mul (1747510708) (.v 9))) (.mul (2230605376) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (541523030) (.v 12))) (.mul (1072501005) (.v 13))) (.k 0)
private noncomputable def lpcb5c14f5f1r112:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpcb5c14f5f1r113:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpcb5c14f5f1r114:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpcb5c14f5f1r115:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcb5c14f5f1r116:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpcb5c14f5f1r117:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpcb5c14f5f1r118:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpcb5c14f5f1r119:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpcb5c14f5f1r120:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpcb5c14f5f1r121:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpcb5c14f5f1r122:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpcb5c14f5f1r123:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpcb5c14f5f1r124:FQ.R:=.le (.mul (-2) (.k 256)) (.v 12)
private noncomputable def lpcb5c14f5f1r125:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpcb5c14f5f1r126:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpcb5c14f5f1r127:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpcb5c14f5f1r128:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpcb5c14f5f1r129:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpcb5c14f5f1r130:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpcb5c14f5f1r131:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpcb5c14f5f1r132:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpcb5c14f5f1r133:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpcb5c14f5f1r134:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpcb5c14f5f1r135:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpcb5c14f5f1r136:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpcb5c14f5f1r137:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lpcb5c14f5f1r138:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def lpcb5c14f5f1r139:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcb5c14f5f1r140:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lpcb5c14f5f1r141:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpcb5c14f5f1r142:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpcb5c14f5f1r143:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpcb5c14f5f1r144:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpcb5c14f5f1r145:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpcb5c14f5f1r146:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpcb5c14f5f1r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcb5c14f5f1r148:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lpcb5c14f5f1r149:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcb5c14f5f1r150:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcb5c14f5f1r151:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpcb5c14f5f1r152:FQ.R:=.le (.add (.k 351) (.k 1)) (.v 9)
private noncomputable def lpcb5c14f5f1r153:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcb5c14f5f1r154:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcb5c14f5f1r155:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcb5c14f5f1r156:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcb5c14f5f1r157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpcb5c14f5f1r158:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcb5c14f5f1r159:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcb5c14f5f1r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcb5c14f5f1r161:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcb5c14f5f1r162:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcb5c14f5f1r163:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcb5c14f5f1r164:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcb5c14f5f1r165:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpcb5c14f5f1r166:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpcb5c14f5f1r167:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def lpcb5c14f5f1r168:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpcb5c14f5f1r169:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcb5c14f5f1r170:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def lpcb5c14f5f1r171:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (8682503021) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-5026127994) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-13708636015) (.v 6))) (.mul (-5026135994) (.sub (.v 7) (.v 5)))) (.mul (3873538210) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1747510708) (.v 9))) (.mul (2230605376) (.v 10))) (.mul (-11277072138) (.v 11))) (.mul (30000000100) (.v 12))) (.mul (541523030) (.v 13))) (.mul (1072501005) (.v 14))) (.k 0)
private noncomputable def lpcb5c14f5f1r172:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lpcb5c14f5f1r173:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpcb5c14f5f1r174:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpcb5c14f5f1r175:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpcb5c14f5f1r176:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpcb5c14f5f1r177:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpcb5c14f5f1r178:FQ.R:=.le (.v 4) (.k 511)
private noncomputable def lpcb5c14f5f1r179:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 49)))
private noncomputable def lpcb5c14f5f1r180:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpcb5c14f5f1r181:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpcb5c14f5f1r182:FQ.R:=.le (.v 7) (.neg (.k 2566))
private noncomputable def lpcb5c14f5f1r183:FQ.R:=.le (.mul (256) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcb5c14f5f1r184:FQ.R:=.le (.add (.k 10189) (.k 1)) (.v 9)
private noncomputable def lpcb5c14f5f1r185:FQ.R:=.le (.add (.neg (.k 2566)) (.k 1)) (.v 7)
private noncomputable def lpcb5c14f5f1r186:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpcb5c14f5f1r187:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpcb5c14f5f1r188:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r189:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpcb5c14f5f1r190:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpcb5c14f5f1r191:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcb5c14f5f1r192:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 14)
private noncomputable def lpcb5c14f5f1r193:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcb5c14f5f1r194:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpcb5c14f5f1r195:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpcb5c14f5f1r196:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpcb5c14f5f1r197:FQ.R:=.le (.mul (3) (.k 256)) (.v 13)
private noncomputable def lpcb5c14f5f1r198:FQ.R:=.le (.mul (9) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r199:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpcb5c14f5f1r200:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r201:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpcb5c14f5f1r202:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpcb5c14f5f1r203:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpcb5c14f5f1r204:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcb5c14f5f1r205:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpcb5c14f5f1r206:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpcb5c14f5f1r207:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r208:FQ.R:=.le (.mul (2) (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcb5c14f5f1r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpcb5c14f5f1r210:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r211:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcb5c14f5f1r212:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpcb5c14f5f1r213:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpcb5c14f5f1r214:FQ.R:=.le (.add (.k 511) (.k 1)) (.v 4)
private noncomputable def lpcb5c14f5f1r215:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpcb5c14f5f1r216:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpcb5c14f5f1r217:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpcb5c14f5f1r218:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpcb5c14f5f1r219:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpcb5c14f5f1r220:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpcb5c14f5f1r221:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpcb5c14f5f1r222:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpcb5c14f5f1r223:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpcb5c14f5f1r224:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lpcb5c14f5f1r225:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpcb5c14f5f1r226:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpcb5c14f5f1r227:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpcb5c14f5f1r228:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpcb5c14f5f1r229:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpcb5c14f5f1r230:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcb5c14f5f1r231:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r232:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcb5c14f5f1r233:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def lpcb5c14f5f1r234:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r235:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpcb5c14f5f1r236:FQ.R:=.le (.v 15) (.mul (2) (.k 256))
private noncomputable def lpcb5c14f5f1r237:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r238:FQ.R:=.le (.v 15) (.mul (3) (.k 256))
private noncomputable def lpcb5c14f5f1r239:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def lpcb5c14f5f1r240:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 256))) (.v 13)
private noncomputable def lpcb5c14f5f1r241:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpcb5c14f5f1r242:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 15))) (.v 14)
private noncomputable def lpcb5c14f5f1r243:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpcb5c14f5f1r244:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpcb5c14f5f1r245:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpcb5c14f5f1r246:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r247:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpcb5c14f5f1r248:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 102))
private noncomputable def lpcb5c14f5f1r249:FQ.R:=.le (.v 3) (.k 153)
private noncomputable def lpcb5c14f5f1r250:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 4)
private noncomputable def lpcb5c14f5f1r251:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpcb5c14f5f1r252:FQ.R:=.le (.add (.k 153) (.k 1)) (.v 3)
private noncomputable def lpcb5c14f5f1r253:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lpcb5c14f5f1r254:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def lpcb5c14f5f1r255:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcb5c14f5f1r256:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 215))
private noncomputable def lpcb5c14f5f1r257:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def lpcb5c14f5f1r258:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpcb5c14f5f1r259:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def lpcb5c14f5f1r260:FQ.R:=.le (.v 10) (.k 853)
private noncomputable def lpcb5c14f5f1r261:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpcb5c14f5f1r262:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 10)
private noncomputable def lpcb5c14f5f1r263:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpcb5c14f5f1r264:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcb5c14f5f1r265:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpcb5c14f5f1r266:FQ.R:=.le (.mul (4) (.add (.k 215) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcb5c14f5f1r267:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def lpcb5c14f5f1r268:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpcb5c14f5f1r269:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lpcb5c14f5f1r270:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 216))
private noncomputable def lpcb5c14f5f1r271:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 256))
private noncomputable def lpcb5c14f5f1r272:FQ.R:=.le (.mul (4) (.add (.k 216) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcb5c14f5f1r273:FQ.R:=.le (.add (.k 276) (.k 1)) (.v 3)
private noncomputable def lpcb5c14f5f1r274:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 15)
private noncomputable def lpcb5c14f5f1r275:FQ.R:=.le (.mul (4) (.add (.k 217) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcb5c14f5f1r276:FQ.R:=.le (.add (.k 789) (.k 1)) (.v 9)
private noncomputable def lpcb5c14f5f1r277:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpcb5c14f5f1r278:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpcb5c14f5f1r279:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 213))
private noncomputable def lpcb5c14f5f1r280:FQ.R:=.le (.v 9) (.k 817)
private noncomputable def lpcb5c14f5f1r281:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def lpcb5c14f5f1r282:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpcb5c14f5f1r283:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcb5c14f5f1r284:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def lpcb5c14f5f1r285:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpcb5c14f5f1r286:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpcb5c14f5f1r287:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpcb5c14f5f1r288:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcb5c14f5f1r289:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcb5c14f5f1r290:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpcb5c14f5f1r291:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpcb5c14f5f1r292:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcb5c14f5f1r293:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpcb5c14f5f1r294:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lpcb5c14f5f1r295:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lpcb5c14f5f1r296:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcb5c14f5f1r297:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpcb5c14f5f1r298:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpcb5c14f5f1r299:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpcb5c14f5f1r300:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lpcb5c14f5f1r301:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 13)
private noncomputable def lpcb5c14f5f1r302:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 16))) (.v 14)
@[reducible] private noncomputable def lpcb5c14f5f1c0:List FQ.C:=[⟨[lpcb5c14f5f1r0,lpcb5c14f5f1r1],[1,1]⟩,⟨[lpcb5c14f5f1r1,lpcb5c14f5f1r0],[1,1]⟩]
private theorem lpcb5c14f5f1k0:FQ.allOk 1 lpcb5c14f5f1c0=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c1:List FQ.C:=[⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r3,lpcb5c14f5f1r4],[2,1,1]⟩,⟨[lpcb5c14f5f1r1,lpcb5c14f5f1r5,lpcb5c14f5f1r6],[2,1,1]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r7,lpcb5c14f5f1r4],[2,1,1]⟩,⟨[lpcb5c14f5f1r8,lpcb5c14f5f1r9,lpcb5c14f5f1r10],[1,1,1]⟩]
private theorem lpcb5c14f5f1k1:FQ.allOk 2 lpcb5c14f5f1c1=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c2:List FQ.C:=[⟨[lpcb5c14f5f1r11,lpcb5c14f5f1r12],[1,1]⟩]
private theorem lpcb5c14f5f1k2:FQ.allOk 3 lpcb5c14f5f1c2=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c3:List FQ.C:=[⟨[lpcb5c14f5f1r13,lpcb5c14f5f1r14,lpcb5c14f5f1r15,lpcb5c14f5f1r16,lpcb5c14f5f1r17,lpcb5c14f5f1r18,lpcb5c14f5f1r19],[10,12,-6,1,-6,2,10]⟩,⟨[lpcb5c14f5f1r13,lpcb5c14f5f1r20,lpcb5c14f5f1r21,lpcb5c14f5f1r22,lpcb5c14f5f1r23,lpcb5c14f5f1r24,lpcb5c14f5f1r25],[5,3,3,3,4,1,6]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r20,lpcb5c14f5f1r26,lpcb5c14f5f1r27,lpcb5c14f5f1r28,lpcb5c14f5f1r29,lpcb5c14f5f1r30],[3,3,4,3,1,2,8]⟩,⟨[lpcb5c14f5f1r13,lpcb5c14f5f1r20,lpcb5c14f5f1r21,lpcb5c14f5f1r31,lpcb5c14f5f1r32,lpcb5c14f5f1r33,lpcb5c14f5f1r34],[5,3,3,4,1,3,6]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r14,lpcb5c14f5f1r35,lpcb5c14f5f1r36,lpcb5c14f5f1r37,lpcb5c14f5f1r38,lpcb5c14f5f1r39],[3,4,3,1,2,3,8]⟩]
private theorem lpcb5c14f5f1k3:FQ.allOk 6 lpcb5c14f5f1c3=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c4:List FQ.C:=[⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r40,lpcb5c14f5f1r41,lpcb5c14f5f1r42,lpcb5c14f5f1r43,lpcb5c14f5f1r44,lpcb5c14f5f1r45,lpcb5c14f5f1r46],[39,38,1,8,1,1,1,4]⟩]
private theorem lpcb5c14f5f1k4:FQ.allOk 7 lpcb5c14f5f1c4=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c5:List FQ.C:=[⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r20,lpcb5c14f5f1r21,lpcb5c14f5f1r22,lpcb5c14f5f1r47,lpcb5c14f5f1r48,lpcb5c14f5f1r49,lpcb5c14f5f1r50,lpcb5c14f5f1r51],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r20,lpcb5c14f5f1r21,lpcb5c14f5f1r52,lpcb5c14f5f1r53,lpcb5c14f5f1r54,lpcb5c14f5f1r55,lpcb5c14f5f1r56,lpcb5c14f5f1r57],[10,52,72,10,60,-10,1,2,40]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r20,lpcb5c14f5f1r21,lpcb5c14f5f1r22,lpcb5c14f5f1r47,lpcb5c14f5f1r48,lpcb5c14f5f1r49,lpcb5c14f5f1r58,lpcb5c14f5f1r51],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r20,lpcb5c14f5f1r21,lpcb5c14f5f1r22,lpcb5c14f5f1r47,lpcb5c14f5f1r48,lpcb5c14f5f1r49,lpcb5c14f5f1r59,lpcb5c14f5f1r51],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r40,lpcb5c14f5f1r60,lpcb5c14f5f1r61,lpcb5c14f5f1r62,lpcb5c14f5f1r63,lpcb5c14f5f1r46,lpcb5c14f5f1r64,lpcb5c14f5f1r65],[195,195,28,12,1,24,20,40,3]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r40,lpcb5c14f5f1r41,lpcb5c14f5f1r22,lpcb5c14f5f1r66,lpcb5c14f5f1r67,lpcb5c14f5f1r68,lpcb5c14f5f1r69,lpcb5c14f5f1r70],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r40,lpcb5c14f5f1r41,lpcb5c14f5f1r22,lpcb5c14f5f1r66,lpcb5c14f5f1r67,lpcb5c14f5f1r68,lpcb5c14f5f1r69,lpcb5c14f5f1r71],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r40,lpcb5c14f5f1r41,lpcb5c14f5f1r22,lpcb5c14f5f1r66,lpcb5c14f5f1r67,lpcb5c14f5f1r69,lpcb5c14f5f1r72,lpcb5c14f5f1r73],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r40,lpcb5c14f5f1r74,lpcb5c14f5f1r75,lpcb5c14f5f1r76,lpcb5c14f5f1r77,lpcb5c14f5f1r78,lpcb5c14f5f1r79],[12,8,4,4,12,8,3,12]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r74,lpcb5c14f5f1r75,lpcb5c14f5f1r76,lpcb5c14f5f1r77,lpcb5c14f5f1r78,lpcb5c14f5f1r80,lpcb5c14f5f1r81,lpcb5c14f5f1r82],[3,3,1,4,4,1,2,1,4]⟩]
private theorem lpcb5c14f5f1k5:FQ.allOk 8 lpcb5c14f5f1c5=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c6:List FQ.C:=[⟨[lpcb5c14f5f1r13,lpcb5c14f5f1r20,lpcb5c14f5f1r21,lpcb5c14f5f1r22,lpcb5c14f5f1r83,lpcb5c14f5f1r84,lpcb5c14f5f1r85,lpcb5c14f5f1r86,lpcb5c14f5f1r87,lpcb5c14f5f1r88],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r20,lpcb5c14f5f1r41,lpcb5c14f5f1r89,lpcb5c14f5f1r67,lpcb5c14f5f1r90,lpcb5c14f5f1r91,lpcb5c14f5f1r92,lpcb5c14f5f1r93,lpcb5c14f5f1r94],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem lpcb5c14f5f1k6:FQ.allOk 9 lpcb5c14f5f1c6=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c7:List FQ.C:=[⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r95,lpcb5c14f5f1r96,lpcb5c14f5f1r97,lpcb5c14f5f1r98,lpcb5c14f5f1r99,lpcb5c14f5f1r100,lpcb5c14f5f1r101,lpcb5c14f5f1r102,lpcb5c14f5f1r103,lpcb5c14f5f1r104,lpcb5c14f5f1r105],[406,106,600,406,812,1624,203,60,4060,166,240,406]⟩,⟨[lpcb5c14f5f1r2,lpcb5c14f5f1r74,lpcb5c14f5f1r75,lpcb5c14f5f1r76,lpcb5c14f5f1r106,lpcb5c14f5f1r77,lpcb5c14f5f1r78,lpcb5c14f5f1r107,lpcb5c14f5f1r108,lpcb5c14f5f1r109,lpcb5c14f5f1r110,lpcb5c14f5f1r82],[292,292,92,316,80,584,139,8,16,32,8,236]⟩]
private theorem lpcb5c14f5f1k7:FQ.allOk 11 lpcb5c14f5f1c7=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c8:List FQ.C:=[⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r116,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r119,lpcb5c14f5f1r120,lpcb5c14f5f1r121,lpcb5c14f5f1r122,lpcb5c14f5f1r123],[3,11620614630,3874071455,26047493063,29921644518,63952491937,8000,90000000300,5242532124,6691816128,15078342982,44999979500,15078399982,1624569090,3217503015]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r126,lpcb5c14f5f1r127,lpcb5c14f5f1r128,lpcb5c14f5f1r129,lpcb5c14f5f1r130,lpcb5c14f5f1r131,lpcb5c14f5f1r132],[1,3873538210,541523030,2582740970,21317499979,30000000100,1747510708,6804033239,2230605376,13708620015,8000,16291376985,24973872006,4282498985,1072501005]⟩]
private theorem lpcb5c14f5f1k8:FQ.allOk 14 lpcb5c14f5f1c8=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c9:List FQ.C:=[⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r134,lpcb5c14f5f1r135,lpcb5c14f5f1r120,lpcb5c14f5f1r136,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r139],[2,7747076420,1083046060,83476772468,252178410346,98346547518,10659805026,42634999958,60000000200,2379718728,7956232168,7463010314,95474802016,-13399400339,2145002010,1115302688]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r125,lpcb5c14f5f1r120,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r141,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r142,lpcb5c14f5f1r139],[2,7747076420,1083046060,93133424762,117384297342,42634999958,60000000200,8799657428,14997529852,2877030858,17475107080,76685306822,-16572358643,2145002010,793239576,1115302688]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r145],[6,23241229260,3249138180,250218003282,365441276272,44992589556,127904999874,180000000600,157276011720,74921616018,64776709010,-79836355409,6435006030,3495021416,61537983762,209701332960]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r118,lpcb5c14f5f1r119,lpcb5c14f5f1r120,lpcb5c14f5f1r136,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r146,lpcb5c14f5f1r147,lpcb5c14f5f1r148],[2,7747076420,1083046060,28795385590,117863421179,42634999958,60000000200,4461210752,17262494896,33605119454,13869984626,-14962043083,2145002010,45490336927,1747510708,108455780934]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r134,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r149],[2,7747076420,1083046060,186906611572,142821397166,42634999958,60000000200,3495021416,24973872006,132920930846,34950230160,3495021416,-4476978835,2145002010,20512661254,42957701180]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r136,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r150,lpcb5c14f5f1r151],[2,7747076420,1083046060,253312018476,223206889734,42634999958,60000000200,17475107080,24973872006,108455780934,104850658480,-14962043083,2145002010,20512661254,1747510708,19952684308]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r134,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r152,lpcb5c14f5f1r149],[18,69723687780,9747414540,621200553772,383714999622,540000001800,11052136006,224764848054,318956937880,110521504060,11052136006,513303961,19305018090,184613951286,20403056738,427425424096]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r153],[2,7747076420,1083046060,59958279370,118356247254,108455780934,14997529852,42634999958,60000000200,17475107080,24973872006,34950230160,-14962043083,2145002010,20512661254,1747510708]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r146,lpcb5c14f5f1r154],[2,7747076420,1083046060,89953339074,130876199878,130886042470,42634999958,60000000200,24973872006,29995075704,22430261536,-14962043083,2145002010,20512661254,14997529852,1747510708]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r141,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r155],[6,23241229260,3249138180,92499254710,145367360802,325367342802,44992589556,127904999874,180000000600,34950214160,74921616018,104850690480,-44886129249,6435006030,61537983762,873755354]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r156],[6,23241229260,3249138180,232300159350,424969170082,325367342802,44992589556,127904999874,180000000600,17475107080,74921616018,139800904640,-44886129249,6435006030,61537983762,436877677]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r157],[18,69723687780,9747414540,331251343926,694396273976,344679101628,383714999622,540000001800,262126702200,224764848054,176855015950,-117183288667,19305018090,3495019816,184613951286,10485066648]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r146,lpcb5c14f5f1r158],[2,7747076420,1083046060,11315357214,130876199878,130886042470,42634999958,60000000200,24973872006,29995075704,22430261536,-14962043083,2145002010,20512661254,14997529852,1747510708]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r159,lpcb5c14f5f1r160],[150,581030731500,81228454500,8831702940845,2095616185380,3197624996850,4500000015000,5544794964510,1873040400450,7720430474280,-1084989612805,160875150750,7432723684,1538449594050,63673480629,56240736945]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r141,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r161],[2,7747076420,1083046060,25008049210,48455786934,108455780934,14997529852,42634999958,60000000200,17475107080,24973872006,34950230160,-14962043083,2145002010,20512661254,1747510708]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r126,lpcb5c14f5f1r141,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r159,lpcb5c14f5f1r162],[22,85217840620,11913506660,423626951490,480588335034,1140588269034,164972828372,468984999538,660000002200,274712592066,524253388400,-164582473913,23595022110,225639273794,5242532124,13980085664]⟩]
private theorem lpcb5c14f5f1k9:FQ.allOk 15 lpcb5c14f5f1c9=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c10:List FQ.C:=[⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r141,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r163],[6,23241229260,3249138180,92499254710,145367360802,325367342802,44992589556,127904999874,180000000600,34950214160,74921616018,104850690480,-44886129249,6435006030,61537983762,873755354]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r141,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r144,lpcb5c14f5f1r164],[6,23241229260,3249138180,92499254710,145367360802,325367342802,44992589556,127904999874,180000000600,17475107080,74921616018,139800904640,-44886129249,6435006030,61537983762,436877677]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r137,lpcb5c14f5f1r138,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r165],[2,7747076420,1083046060,65930890014,105794906934,14997529852,42634999958,60000000200,52425337240,24973872006,20135977080,-12049525903,2145002010,582503436,20512661254,873755554]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r134,lpcb5c14f5f1r135,lpcb5c14f5f1r120,lpcb5c14f5f1r136,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r139],[2,7747076420,1083046060,83476772468,252178410346,98346547518,10659805026,42634999958,60000000200,2379718728,7956232168,7463010314,95474802016,-13399400339,2145002010,1115302688]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r125,lpcb5c14f5f1r129,lpcb5c14f5f1r120,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r142,lpcb5c14f5f1r168],[54,209171063340,29242243620,5459593941964,6016540596738,1151144998866,1620000005400,471804315036,4404016103850,404933306004,1211328859440,471827891160,-291311307041,57915054270,29224587368,6691816128]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r145],[6,23241229260,3249138180,250218003282,365441276272,44992589556,127904999874,180000000600,157276011720,74921616018,64776709010,-79836355409,6435006030,3495021416,61537983762,209701332960]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r134,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r147],[30,116206146300,16245690900,968332979845,3286163915310,1888963320210,639524999370,900000003000,3096971535,374608080090,1273469612580,-174548935475,32175030150,8118159233,307689918810,12486936003]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r157],[18,69723687780,9747414540,331251343926,694396273976,344679101628,383714999622,540000001800,262126702200,224764848054,176855015950,-117183288667,19305018090,3495019816,184613951286,10485066648]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r144,lpcb5c14f5f1r146,lpcb5c14f5f1r158],[2,7747076420,1083046060,11315357214,130876199878,130886042470,42634999958,60000000200,24973872006,29995075704,22430261536,-14962043083,2145002010,20512661254,14997529852,1747510708]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r159],[30,116206146300,16245690900,936538016970,1530129493000,224962947780,639524999370,900000003000,681529392120,374608080090,306408433970,-172005333005,32175030150,10485062648,307689918810,10485066648]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r166,lpcb5c14f5f1r167,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r165],[2,7747076420,1083046060,65930890014,105794906934,14997529852,42634999958,60000000200,52425337240,24973872006,20135977080,-12049525903,2145002010,582503436,20512661254,873755554]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r134,lpcb5c14f5f1r135,lpcb5c14f5f1r129,lpcb5c14f5f1r120,lpcb5c14f5f1r136,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r139],[2,7747076420,1083046060,181823319986,252178410346,10659805026,42634999958,60000000200,2379718728,7956232168,98346547518,7463010314,95474802016,13399400339,2145002010,1115302688]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r125,lpcb5c14f5f1r129,lpcb5c14f5f1r120,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r142,lpcb5c14f5f1r168],[54,209171063340,29242243620,5459593941964,6016540596738,1151144998866,1620000005400,471804315036,4404016103850,404933306004,1211328859440,471827891160,291311307041,57915054270,29224587368,6691816128]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r145],[6,23241229260,3249138180,250218003282,365441276272,44992589556,127904999874,180000000600,157276011720,74921616018,64776709010,79836355409,6435006030,3495021416,61537983762,209701332960]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r134,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r147],[30,116206146300,16245690900,968332979845,3286163915310,1888963320210,639524999370,900000003000,3096971535,374608080090,1273469612580,174548935475,32175030150,8118159233,307689918810,12486936003]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r157],[18,69723687780,9747414540,331251343926,694396273976,344679101628,383714999622,540000001800,262126702200,224764848054,176855015950,117183288667,19305018090,3495019816,184613951286,10485066648]⟩]
private theorem lpcb5c14f5f1k10:FQ.allOk 15 lpcb5c14f5f1c10=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c11:List FQ.C:=[⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r126,lpcb5c14f5f1r136,lpcb5c14f5f1r140,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r144,lpcb5c14f5f1r146,lpcb5c14f5f1r158],[2,7747076420,1083046060,11315357214,130876199878,130886042470,42634999958,60000000200,24973872006,29995075704,22430261536,14962043083,2145002010,20512661254,14997529852,1747510708]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r159],[30,116206146300,16245690900,936538016970,1530129493000,224962947780,639524999370,900000003000,681529392120,374608080090,306408433970,172005333005,32175030150,10485062648,307689918810,10485066648]⟩,⟨[lpcb5c14f5f1r111,lpcb5c14f5f1r112,lpcb5c14f5f1r124,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r83,lpcb5c14f5f1r114,lpcb5c14f5f1r116,lpcb5c14f5f1r143,lpcb5c14f5f1r126,lpcb5c14f5f1r129,lpcb5c14f5f1r169,lpcb5c14f5f1r170,lpcb5c14f5f1r142,lpcb5c14f5f1r144,lpcb5c14f5f1r165],[2,7747076420,1083046060,65930890014,105794906934,14997529852,42634999958,60000000200,52425337240,24973872006,20135977080,12049525903,2145002010,582503436,20512661254,873755554]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r175,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r177,lpcb5c14f5f1r178,lpcb5c14f5f1r179],[6,23241229260,3249138180,519334652314,601586420404,209701332960,127904999874,180000000600,95891744514,97748213910,3495021416,6435006030,166388626242,67662432828,59858052924,5709292981]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r175,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r182,lpcb5c14f5f1r183],[6,23241229260,3249138180,459476599390,541728367480,127904999874,180000000600,95891744514,232024127244,97748213910,3495021416,6435006030,166388626242,149843280036,209701332960,46716040259]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r133,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r184,lpcb5c14f5f1r177,lpcb5c14f5f1r185,lpcb5c14f5f1r186,lpcb5c14f5f1r179],[1,3873538210,541523030,8000,24973880006,21317499979,30000000100,12486936003,16291368985,1072501005,10256330627,1747510708,11277072138,24973872006,13708620015,4282498985]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r133,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r184,lpcb5c14f5f1r186,lpcb5c14f5f1r183],[2,7747076420,1083046060,16000,16000,42634999958,60000000200,24973872006,77341343748,32582737970,2145002010,20512661254,49947744012,3495021416,27417240030,3921938033]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r126,lpcb5c14f5f1r127,lpcb5c14f5f1r187,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r137,lpcb5c14f5f1r188,lpcb5c14f5f1r181],[6,3249138180,48000,127904983874,16000,180000000600,10485064248,40824311434,13383632256,82251656090,23241229260,255265292504,97748213910,7539199991,6435006030,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r126,lpcb5c14f5f1r127,lpcb5c14f5f1r187,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r189,lpcb5c14f5f1r190,lpcb5c14f5f1r191,lpcb5c14f5f1r192],[2,1083046060,13608086478,36339649534,42634995958,60000000200,3495021416,4461210752,41025322508,7747076420,35140680156,18974655492,4000,49947748012,3921940033,2145002010]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r193,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r195,lpcb5c14f5f1r196,lpcb5c14f5f1r177,lpcb5c14f5f1r197,lpcb5c14f5f1r198],[3,11620614630,33795779973,3665004036,63952499937,90000000300,5242532124,6691816128,37460808009,15078326982,15078383982,8000,37460816009,33831216414,1624569090,3217503015]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r177,lpcb5c14f5f1r199,lpcb5c14f5f1r200,lpcb5c14f5f1r201,lpcb5c14f5f1r202,lpcb5c14f5f1r186,lpcb5c14f5f1r203],[6,23241229260,3249138180,52094986126,127904983874,16000,180000000600,10485064248,13383632256,67662432828,7539199991,6435006030,247591461946,149843232036,179999918000,97748213910]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r177,lpcb5c14f5f1r199,lpcb5c14f5f1r200,lpcb5c14f5f1r202,lpcb5c14f5f1r186,lpcb5c14f5f1r204],[6,23241229260,3249138180,247591461946,52094986126,127904983874,16000,180000000600,10485064248,13383632256,67662432828,7539199991,6435006030,149843232036,179999918000,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r174,lpcb5c14f5f1r177,lpcb5c14f5f1r205,lpcb5c14f5f1r206,lpcb5c14f5f1r207,lpcb5c14f5f1r208,lpcb5c14f5f1r202],[6,23241229260,67591543946,232094904126,127904983874,16000,180000000600,10485064248,13383632256,179999918000,67662432828,7539199991,3249138180,6435006030,149843248036,149843232036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r174,lpcb5c14f5f1r177,lpcb5c14f5f1r209,lpcb5c14f5f1r123,lpcb5c14f5f1r210,lpcb5c14f5f1r211,lpcb5c14f5f1r202],[6,23241229260,67591543946,232094904126,127904983874,16000,180000000600,10485064248,13383632256,179999918000,67662432828,7539199991,3249138180,6435006030,149843248036,149843232036]⟩]
private theorem lpcb5c14f5f1k11:FQ.allOk 15 lpcb5c14f5f1c11=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c12:List FQ.C:=[⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r212,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r126,lpcb5c14f5f1r187,lpcb5c14f5f1r174,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r185,lpcb5c14f5f1r179],[1,541523030,54444297597,66405414904,1747510708,35252198706,21317499979,30000000100,1747510708,12486936003,3873538210,18038879693,1072501005,10256330627,3701766964,14282062210,3357057244]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r212,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r126,lpcb5c14f5f1r187,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r183],[2,1083046060,108888595194,132810829808,3495021416,41940272992,42634999958,60000000200,3495021416,24973872006,7747076420,57128248840,36077759386,2145002010,20512661254,35967658348,426916617]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r212,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r175,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r177,lpcb5c14f5f1r214],[4,15494152840,2166092120,182556702754,231681921833,5709292981,94126544792,85269999916,120000000400,5709292981,52509243714,70874768921,426916617,4290004020,53832821018,45108288552,51443319080]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r128,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r175,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r215,lpcb5c14f5f1r216,lpcb5c14f5f1r202],[4,15494152840,2166092120,283125240913,85269999916,120000000400,5709292981,94126544792,57778349608,70874768921,426916617,4290004020,1323577304,51443319080,-234000021834,-5709292981,10891942636]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r212,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r175,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r217,lpcb5c14f5f1r218],[4,2166092120,234000021834,283125240913,5709292981,94126544792,85269999916,120000000400,5709292981,52509243714,70874768921,426916617,4290004020,53832821018,51443319080,-73272502448,-15494152840]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r212,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r175,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r219,lpcb5c14f5f1r220],[12,6498276360,702000065502,849375722739,17127878943,282379634376,255809999748,360000001200,17127878943,157527731142,212624306763,1280749851,12870012060,161498463054,154329957240,-204323354504,15494152840]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r212,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r175,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r181,lpcb5c14f5f1r221,lpcb5c14f5f1r222],[4,2166092120,234000021834,283125240913,5709292981,94126544792,85269999916,120000000400,5709292981,52509243714,70874768921,426916617,4290004020,53832821018,51443319080,57778349608,15494152840]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r126,lpcb5c14f5f1r187,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r223,lpcb5c14f5f1r176,lpcb5c14f5f1r144,lpcb5c14f5f1r224],[10,5415230300,62704823898,87138344138,149843248036,163227223778,49947776012,300000001000,17475107080,124869360030,38735382100,225651156792,100208865952,5364177841,10725010050,102563306270,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r173,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r213,lpcb5c14f5f1r225,lpcb5c14f5f1r128,lpcb5c14f5f1r187,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r176,lpcb5c14f5f1r226,lpcb5c14f5f1r181],[18,9747414540,819398698330,995559118006,102238136107,383714999622,540000001800,5080171951,24144415417,35297442297,321331315457,69723687780,483416243136,328542084027,19305018090,2230605376,308339926920]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r225,lpcb5c14f5f1r187,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r223,lpcb5c14f5f1r176,lpcb5c14f5f1r227,lpcb5c14f5f1r186,lpcb5c14f5f1r224],[10,5415230300,149843168036,66597008016,163227223778,49947776012,300000001000,17475107080,83246240020,38735382100,225651156792,13070521814,5364177841,10725010050,22306053760,3892104118,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r187,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r137,lpcb5c14f5f1r188,lpcb5c14f5f1r224],[10,5415230300,145951063918,3892104118,66597008016,163227223778,49947776012,300000001000,17475107080,22306053760,83246240020,38735382100,225651156792,16962625932,37539207991,10725010050,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r125,lpcb5c14f5f1r126,lpcb5c14f5f1r225,lpcb5c14f5f1r187,lpcb5c14f5f1r174,lpcb5c14f5f1r190,lpcb5c14f5f1r228,lpcb5c14f5f1r229,lpcb5c14f5f1r230,lpcb5c14f5f1r231],[2,1083046060,34475685270,33742307976,42634999958,60000000200,3495021416,30540258260,4461210752,3495021416,7747076420,57238349878,14807067856,21160590492,41940272992,4476978835,2145002010]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r125,lpcb5c14f5f1r126,lpcb5c14f5f1r225,lpcb5c14f5f1r187,lpcb5c14f5f1r174,lpcb5c14f5f1r190,lpcb5c14f5f1r228,lpcb5c14f5f1r229,lpcb5c14f5f1r232,lpcb5c14f5f1r188],[2,1083046060,34475685270,33742307976,42634999958,60000000200,3495021416,30540258260,4461210752,3495021416,7747076420,57238349878,14807067856,21160590492,41940272992,4476978835,2145002010]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r126,lpcb5c14f5f1r127,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r206,lpcb5c14f5f1r233,lpcb5c14f5f1r234,lpcb5c14f5f1r235],[3,11620614630,24000,63952491937,8000,90000000300,5242532124,20412155717,6691816128,41125828045,116012031622,48874106955,15078399982,1624569090,37460812009,3217503015,37460812009]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r126,lpcb5c14f5f1r127,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r236,lpcb5c14f5f1r123,lpcb5c14f5f1r237,lpcb5c14f5f1r235],[3,11620614630,24000,63952491937,8000,90000000300,5242532124,20412155717,6691816128,41125828045,116012031622,48874106955,15078399982,37460812009,1624569090,3217503015,37460812009]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r126,lpcb5c14f5f1r127,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r238,lpcb5c14f5f1r239,lpcb5c14f5f1r198,lpcb5c14f5f1r235],[3,11620614630,24000,63952491937,8000,90000000300,5242532124,20412155717,6691816128,41125828045,116012031622,48874106955,15078399982,37460812009,1624569090,3217503015,37460812009]⟩]
private theorem lpcb5c14f5f1k12:FQ.allOk 16 lpcb5c14f5f1c12=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c13:List FQ.C:=[⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r119,lpcb5c14f5f1r126,lpcb5c14f5f1r193,lpcb5c14f5f1r187,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r195,lpcb5c14f5f1r196,lpcb5c14f5f1r240,lpcb5c14f5f1r241,lpcb5c14f5f1r242,lpcb5c14f5f1r235],[6,41125788045,127904999874,180000000600,10485064248,4142199378,13383632256,63609083451,23241229260,97748213910,30156767964,16000,41125852045,3249138180,45795421512,6435006030,22554156270]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r212,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r243,lpcb5c14f5f1r244,lpcb5c14f5f1r245,lpcb5c14f5f1r166,lpcb5c14f5f1r246],[6,23241229260,3249138180,373349207706,35942988087,57260488066,180000000600,10485064248,13383632256,49947744012,174763543178,133070469814,35322255904,156535195907,-121212988003,53830563976,6435006030]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r118,lpcb5c14f5f1r213,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r199,lpcb5c14f5f1r200,lpcb5c14f5f1r202,lpcb5c14f5f1r215,lpcb5c14f5f1r216,lpcb5c14f5f1r204],[2,7747076420,1083046060,64945305864,42634999958,60000000200,4461210752,3495021416,155925963718,41940272992,106434690260,-4476978835,2145002010,49947744012,-95925969718,38445251576,119848204332]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r127,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r199,lpcb5c14f5f1r200,lpcb5c14f5f1r227,lpcb5c14f5f1r247],[10,38735382100,5415230300,149843168036,163227223778,49947776012,300000001000,17475107080,162600375922,87138344138,186915774692,13070521814,-149843248036,37539207991,10725010050,22306053760,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r126,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r243,lpcb5c14f5f1r245,lpcb5c14f5f1r205,lpcb5c14f5f1r206,lpcb5c14f5f1r207,lpcb5c14f5f1r248,lpcb5c14f5f1r249,lpcb5c14f5f1r250],[6,23241229260,192645322004,75809981748,180000000600,10485064248,13383632256,41025322508,142293212062,63952499937,-104977822445,17795534618,3249138180,6435006030,161700713847,86879629366,165540800930]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r251,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r119,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r245,lpcb5c14f5f1r205,lpcb5c14f5f1r206,lpcb5c14f5f1r207,lpcb5c14f5f1r248,lpcb5c14f5f1r252],[2,7747076420,37469506018,17365006042,42634999958,60000000200,3495021416,4461210752,130052237988,59999994000,97445843724,-59999994000,17513066497,1083046060,2145002010,70052243988,60000010000]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r127,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r205,lpcb5c14f5f1r206,lpcb5c14f5f1r207,lpcb5c14f5f1r227,lpcb5c14f5f1r247],[10,38735382100,149843168036,163227223778,49947776012,300000001000,17475107080,162600375922,87138344138,186915774692,13070521814,-149843248036,37539207991,5415230300,10725010050,22306053760,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r41,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r243,lpcb5c14f5f1r245,lpcb5c14f5f1r209,lpcb5c14f5f1r123,lpcb5c14f5f1r210,lpcb5c14f5f1r253],[6,23241229260,117539303958,49947728012,28009479850,180000000600,10485064248,13383632256,49947744012,232024031244,47800501898,49947760012,-149843232036,32513071997,3249138180,6435006030,99895472024]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r125,lpcb5c14f5f1r127,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r209,lpcb5c14f5f1r123,lpcb5c14f5f1r210,lpcb5c14f5f1r227,lpcb5c14f5f1r247],[10,38735382100,149843168036,163227223778,49947776012,300000001000,17475107080,162600375922,87138344138,186915774692,13070521814,-149843248036,37539207991,5415230300,10725010050,22306053760,149843248036]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r2,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r202,lpcb5c14f5f1r256,lpcb5c14f5f1r257],[2,7747076420,1083046060,235183879060,197281574782,42634999958,60000000200,9942148950,356943089028,50057845050,-189748616652,32437150163,2145002010,3495021416,4208832826,9518874912,399449917612]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r202,lpcb5c14f5f1r259,lpcb5c14f5f1r260],[6,23241229260,3249138180,177397276882,113706912834,127904999874,180000000600,179999982000,207223723732,674096492436,586960522772,97311450489,6435006030,10485064248,44992589556,44992589556,28556624736]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r202,lpcb5c14f5f1r259,lpcb5c14f5f1r261,lpcb5c14f5f1r262],[6,23241229260,3249138180,337150849830,127904999874,180000000600,10485064248,517150831830,81402952756,254693922516,251438466836,13430936505,6435006030,149843232036,128873103540,327514600916,13383632256]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r264,lpcb5c14f5f1r202,lpcb5c14f5f1r256,lpcb5c14f5f1r265],[12,46482458520,6498276360,42600959220,255809999748,360000001200,358002470695,1178858054565,79349751195,1061031092006,194622900978,12870012060,20970128496,10635427917,204211678056,57113249472,668984968912]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r119,lpcb5c14f5f1r225,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r266,lpcb5c14f5f1r267,lpcb5c14f5f1r268],[166,643007342860,89892822980,3538704996514,4980000016600,235183879060,2002505666042,1765933879090,3214065622910,6116381784800,14104757544508,810812431049,178035166830,54902898468,150668898544,7372617292490,14339632836996]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r202,lpcb5c14f5f1r266,lpcb5c14f5f1r269,lpcb5c14f5f1r261],[2,7747076420,1083046060,90904766020,42634999958,60000000200,3495021416,150904760020,19974700722,41940272992,26535887372,4476978835,2145002010,41025322508,4461210752,21478850590,94852299912]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r264,lpcb5c14f5f1r202,lpcb5c14f5f1r270,lpcb5c14f5f1r265,lpcb5c14f5f1r186],[2,7747076420,1083046060,42634999958,60000000200,7100159870,64075397960,209701300960,185655154356,32437150163,2145002010,3495021416,14997529852,34035279676,9518874912,122030612992,52899834130]⟩]
private theorem lpcb5c14f5f1k13:FQ.allOk 16 lpcb5c14f5f1c13=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c14:List FQ.C:=[⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r271,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r202,lpcb5c14f5f1r272,lpcb5c14f5f1r273,lpcb5c14f5f1r186,lpcb5c14f5f1r274],[332,1286014685720,179785645960,7077409993028,9960000033200,470367758120,469750584976,6428131245820,-2106869267396,1963283347151,356070333660,109805796936,6590591942456,301337797088,14339632836996,3531867758180,3126266010196]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r271,lpcb5c14f5f1r254,lpcb5c14f5f1r202,lpcb5c14f5f1r269,lpcb5c14f5f1r273,lpcb5c14f5f1r275],[4,15494152840,2166092120,61961327708,109805796936,85269999916,120000000400,6990042832,26827028144,72155518772,-35967658348,21008093413,4290004020,82050645016,42957701180,119848204332,8922421504]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r202,lpcb5c14f5f1r269,lpcb5c14f5f1r272,lpcb5c14f5f1r261],[2,7747076420,1083046060,90904766020,42634999958,60000000200,3495021416,150904760020,19974700722,41940272992,26535887372,4476978835,2145002010,41025322508,21478850590,4461210752,94852299912]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r271,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r264,lpcb5c14f5f1r202,lpcb5c14f5f1r272,lpcb5c14f5f1r273,lpcb5c14f5f1r186,lpcb5c14f5f1r265,lpcb5c14f5f1r4],[158,612019037180,85560638740,4740000015800,227761033968,469489323448,2720756044700,550649364349,169455158790,48345657896,3006893130052,3144309162340,159053017824,5164383821928,4739999526000,6050418753130,3368164996682]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r177,lpcb5c14f5f1r271,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r264,lpcb5c14f5f1r202,lpcb5c14f5f1r269,lpcb5c14f5f1r273,lpcb5c14f5f1r186,lpcb5c14f5f1r276,lpcb5c14f5f1r265,lpcb5c14f5f1r277],[2,7747076420,1083046060,113534535024,60000000200,22554144276,8089581437,2145002010,1115302688,27641690252,38794717132,5576513440,66918177280,59999994000,2379718728,65800941662,70899535066]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r127,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r271,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r278,lpcb5c14f5f1r279,lpcb5c14f5f1r280,lpcb5c14f5f1r281],[20,77470764200,10830460600,575566099760,2571141772996,426349999580,600000002000,599999940000,249738720060,725018882880,212434720015,21450020100,49947744012,289642202944,155178868528,14997529852,2747126080660]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r125,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r282,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r283,lpcb5c14f5f1r279,lpcb5c14f5f1r284],[2,7747076420,1083046060,380327494270,42634999958,60000000200,34035279676,440327488270,17475107080,125090704456,557867176260,140743982263,2145002010,3495021416,140088234308,9518874912,433227328400]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r127,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r271,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r278,lpcb5c14f5f1r247,lpcb5c14f5f1r279,lpcb5c14f5f1r281],[4,15494152840,2166092120,100115690100,370252068020,85269999916,120000000400,119999988000,19952684308,85013657168,34988179077,4290004020,6990042832,51929428648,14997529852,19037749824,399449917612]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r127,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r271,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r278,lpcb5c14f5f1r247,lpcb5c14f5f1r281],[4,15494152840,2166092120,75334449272,85269999916,120000000400,4759437456,114256496996,5743491004,-18122815340,8862657872,25469304165,4290004020,2230605376,36667062732,34035279676,209072419372]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r125,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r282,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r255,lpcb5c14f5f1r285],[10,38735382100,5415230300,151951606750,74219586364,213174999790,300000001000,11898593640,193973585660,377731990386,39781160840,87518569848,542407322452,66997001695,10725010050,5576513440,257694968228]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r251,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r144,lpcb5c14f5f1r286,lpcb5c14f5f1r287],[10,38735382100,5415230300,316985535840,133397777934,213174999790,300000001000,124869360030,284121768776,149755214380,3969550306,412281150140,74810215415,10725010050,102563306270,195777456914,8737553540]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r251,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r282,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r144,lpcb5c14f5f1r288,lpcb5c14f5f1r289],[6,23241229260,3249138180,308547536758,127904999874,180000000600,74921616018,298356197254,22562344020,15261710820,59858052924,247368690084,44886129249,6435006030,61537983762,13505572774,5242532124]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r144,lpcb5c14f5f1r290,lpcb5c14f5f1r291],[6,23241229260,3249138180,654755109834,50390464864,127904999874,180000000600,74921616018,784364626970,222221253584,674096492436,526970403364,97311450489,6435006030,61537983762,44992589556,10485064248]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r251,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r232,lpcb5c14f5f1r254,lpcb5c14f5f1r144,lpcb5c14f5f1r290,lpcb5c14f5f1r291],[6,23241229260,3249138180,50390464864,654755109834,127904999874,180000000600,74921616018,834755091834,222221253584,674096492436,526970403364,97311450489,6435006030,61537983762,44992589556,10485064248]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r213,lpcb5c14f5f1r225,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r177,lpcb5c14f5f1r188,lpcb5c14f5f1r292,lpcb5c14f5f1r255],[6,23241229260,3249138180,266826017370,96070745464,127904999874,180000000600,7139156184,38794717132,213894917718,92278007304,261908001284,24516404764,222366406180,6435006030,40198201017,3345908064]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r177,lpcb5c14f5f1r188,lpcb5c14f5f1r292,lpcb5c14f5f1r144,lpcb5c14f5f1r293,lpcb5c14f5f1r287],[2,7747076420,1083046060,170825585322,50921171372,42634999958,60000000200,24973872006,57534609562,29951042876,27473465648,82456230028,2145002010,14962043083,20512661254,12475935796,1747510708]⟩]
private theorem lpcb5c14f5f1k14:FQ.allOk 16 lpcb5c14f5f1c14=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c15:List FQ.C:=[⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r251,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r282,lpcb5c14f5f1r177,lpcb5c14f5f1r188,lpcb5c14f5f1r292,lpcb5c14f5f1r144,lpcb5c14f5f1r288,lpcb5c14f5f1r289],[6,23241229260,3249138180,308547536758,127904999874,180000000600,74921616018,298356197254,22562344020,15261710820,59858052924,247368690084,6435006030,44886129249,61537983762,13505572774,5242532124]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r188,lpcb5c14f5f1r292,lpcb5c14f5f1r144,lpcb5c14f5f1r290,lpcb5c14f5f1r291],[6,23241229260,3249138180,654755109834,50390464864,127904999874,180000000600,74921616018,784364626970,222221253584,674096492436,526970403364,6435006030,97311450489,61537983762,44992589556,10485064248]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r172,lpcb5c14f5f1r251,lpcb5c14f5f1r41,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r126,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r177,lpcb5c14f5f1r188,lpcb5c14f5f1r292,lpcb5c14f5f1r144,lpcb5c14f5f1r290,lpcb5c14f5f1r291],[6,23241229260,3249138180,50390464864,654755109834,127904999874,180000000600,74921616018,834755091834,222221253584,674096492436,526970403364,6435006030,97311450489,61537983762,44992589556,10485064248]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r213,lpcb5c14f5f1r225,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r217,lpcb5c14f5f1r218,lpcb5c14f5f1r207],[12,6498276360,391515551586,76646127622,255809999748,360000001200,13430936505,26767264512,7539191991,99895488024,235705483772,32669863961,5653295850,84817104042,-30530457008,-46482458520,12870012060]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r113,lpcb5c14f5f1r2,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r115,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r174,lpcb5c14f5f1r245,lpcb5c14f5f1r219,lpcb5c14f5f1r220,lpcb5c14f5f1r207,lpcb5c14f5f1r294],[30,16245690900,437853191754,11676312354,199791024048,489681671334,149843328036,900000003000,52425321240,66918161280,249738720060,50887877796,-449529744108,-638218088276,38735382100,32175030150,112617623973]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r113,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r119,lpcb5c14f5f1r225,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r219,lpcb5c14f5f1r220,lpcb5c14f5f1r207,lpcb5c14f5f1r295,lpcb5c14f5f1r206],[6,99895456024,127904999874,180000000600,10485064248,13383632256,33795755973,61212996003,9118025877,11265267991,-27417192030,27417240030,-47727176036,7747076420,6435006030,7539191991,3249138180]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r118,lpcb5c14f5f1r213,lpcb5c14f5f1r225,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r219,lpcb5c14f5f1r220,lpcb5c14f5f1r207,lpcb5c14f5f1r296],[6,3249138180,424083696378,284556899736,127904999874,180000000600,13383632256,10485064248,49947744012,153668572566,45435294408,96843203460,28977615516,64113509276,7747076420,6435006030,13430936505]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r172,lpcb5c14f5f1r41,lpcb5c14f5f1r133,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r213,lpcb5c14f5f1r225,lpcb5c14f5f1r187,lpcb5c14f5f1r174,lpcb5c14f5f1r258,lpcb5c14f5f1r245,lpcb5c14f5f1r263,lpcb5c14f5f1r222,lpcb5c14f5f1r207],[12,6498276360,391515551586,76646127622,255809999748,360000001200,13430936505,26767264512,7539191991,99895488024,15952001512,235705483772,32669863961,5653295850,84817104042,30530457008,12870012060]⟩]
private theorem lpcb5c14f5f1k15:FQ.allOk 16 lpcb5c14f5f1c15=true:=by decide +kernel
@[reducible] private noncomputable def lpcb5c14f5f1c16:List FQ.C:=[⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r195,lpcb5c14f5f1r206,lpcb5c14f5f1r297,lpcb5c14f5f1r234,lpcb5c14f5f1r298],[10,38735382100,99895392024,46055671894,66597008016,213174999790,300000001000,17475107080,22306053760,83246240020,186915774692,63018297826,50261279940,49947776012,5415230300,37460812009,10725010050,37460812009]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r195,lpcb5c14f5f1r299,lpcb5c14f5f1r123,lpcb5c14f5f1r237,lpcb5c14f5f1r298],[10,38735382100,99895392024,46055671894,66597008016,213174999790,300000001000,17475107080,22306053760,83246240020,186915774692,63018297826,50261279940,49947776012,37460812009,5415230300,10725010050,37460812009]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r112,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r180,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r195,lpcb5c14f5f1r300,lpcb5c14f5f1r239,lpcb5c14f5f1r198,lpcb5c14f5f1r298],[10,38735382100,99895392024,46055671894,66597008016,213174999790,300000001000,17475107080,22306053760,83246240020,186915774692,63018297826,50261279940,49947776012,37460812009,5415230300,10725010050,37460812009]⟩,⟨[lpcb5c14f5f1r171,lpcb5c14f5f1r113,lpcb5c14f5f1r41,lpcb5c14f5f1r212,lpcb5c14f5f1r114,lpcb5c14f5f1r122,lpcb5c14f5f1r117,lpcb5c14f5f1r118,lpcb5c14f5f1r225,lpcb5c14f5f1r187,lpcb5c14f5f1r174,lpcb5c14f5f1r194,lpcb5c14f5f1r195,lpcb5c14f5f1r206,lpcb5c14f5f1r301,lpcb5c14f5f1r241,lpcb5c14f5f1r302,lpcb5c14f5f1r298],[10,99895392024,46055671894,66597008016,213174999790,300000001000,17475107080,22306053760,83246240020,38735382100,63018297826,50261279940,49947776012,129448441,5285781859,225651156792,10725010050,37460812009]⟩]
private theorem lpcb5c14f5f1k16:FQ.allOk 17 lpcb5c14f5f1c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x354:MixRules62 .skip 256 ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcb5c14f5f1k8 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ezr z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz um ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpcb5c14f5f1k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x2 d1x3 d2x0
     ·rcases step53 p (351) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.limit hz.hw z0x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut ez erz az z0x0 z0x1 d1x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 6 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.floor ut ez erz az z0x0 z0x1 d1x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hz.hw z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 12 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpcb5c14f5f1k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hz.hw z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k9 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hz.hw z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hz.hw z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz um ez ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 7 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 3 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 12 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz um ez ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k10 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcb5c14f5f1k8 1 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pos um ut uv uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases step53 p (10189) with d2x0|d2x0
     ·rcases step53 w (-2566) with d3x0|d3x0
      ·exact False.elim (FQ.f7 lpcb5c14f5f1k4 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d2x0 d3x0)
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 0 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm ie z0x1 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 1 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut cm hg ie z0x1 d0x0 d1x0 d4x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (-2566) with d4x0|d4x0
       ·rcases step53 r (511) with d5x0|d5x0
        ·rcases step53 p (10193) with d6x0|d6x0
         ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 4 h.q.hv.1 h.q.hv.2 h.q.hK uk lf d0x0 d4x0 d5x0 d6x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.cz ut ie lf z0x1 d0x0 d3x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hg ie lf z0x1 d0x0 d1x0 d4x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d3x0 d5x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 5 ζ h.q.hc h.q.hX h.q.hv.2 h.q.hK h.bi h.cz ut ie z0x1 d0x0 d2x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 6 ζ h.q.hc h.q.hX h.q.hv.2 h.q.hK h.bi h.cz ut hg ie z0x1 d0x0 d1x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 3 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor uk hg ie lf z0x1 d0x0 d1x0 d5x0 d5x1 d5x5
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 4 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 5 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 6 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x0 d3x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 7 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 8 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.cz h.pay.pos h.pay.floor av uk cm hg ie z0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 9 ζ h.q.hX h.q.he.1 h.q.ha h.bi h.so h.cz h.pay.pos av cm hg ie z0x0 z0x1 d0x0 d0x1 d1x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 7 ζ h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 10 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 8 ζ h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 11 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 12 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcb5c14f5f1k16 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg ie hk hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 13 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcb5c14f5f1k16 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg ie hk hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 14 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcb5c14f5f1k16 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg ie hk hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k12 15 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ur ie hk hs rv g0x0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcb5c14f5f1k16 3 ζ h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm ie hk hs hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 0 ζ h.q.hi h.bi h.cz h.pay.pos un ut ur cm ie hk hs rv xmu g0x0 y d0x0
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lpcb5c14f5f1k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lpcb5c14f5f1k6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d1x0 d2x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpcb5c14f5f1k3 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d1x0 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 3 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos um uv hg ie high.eq wax0 wax1 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (102) with d0x0|d0x0
    ·rcases step53 k (153) with d1x0|d1x0
     ·rcases step53 r (204) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz h.pay.pos ut av hg la high.eq wax0 wax2 wax3 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax2 wax3 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 6 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um uv hg ie high.eq wax0 wax2 wax3 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 7 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcb5c14f5f1k11 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 8 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um uv hg ie high.eq wax0 wax1 wax2 d1x1 d1x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 0 d0x0 d1x0)
      ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
       ·exact False.elim (FQ.f6 lpcb5c14f5f1k3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.modT (by decide) (215) with d4x0|d4x0
         ·rcases step53 w (341) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 9 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz av hg ie high.eq wax0 y7 d1x1 d3x0 d4x0 d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·rcases step53 T (853) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ie lm high.eq g0x0 wax0 y7 d1x1 d3x0 d5x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 11 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 y7 d3x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 12 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x0 d3x0 d4x0 d6x0
         ·rcases step53 a (0) with d5x0|d5x0
          ·rcases step53 r (170) with d6x0|d6x0
           ·exact False.elim (FQ.f6 lpcb5c14f5f1k3 2 h.q.hv.1 h.q.ha hg ie lm d2x0 d6x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 13 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor un av ie high.eq g0x0 wax0 y7 d1x1 d4x0 d5x0 d6x0
          ·rcases splitGap53 h.modT (by decide) (216) with d6x0|d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 14 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 y7 d3x0 d4x0 d5x0 d7x0
            ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k13 15 ζ h.q.hc h.q.hX h.bi h.cz ie lm high.eq g0x0 wax0 y7 d1x1 d2x0 d3x0 d6x0 d7x0 d8x0
             ·exact False.elim (FQ.f2 lpcb5c14f5f1k1 0 un d4x0 d8x4)
           ·rcases step53 k (276) with d7x0|d7x0
            ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0)
            ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
             ·rcases step53 p (789) with d9x0|d9x0
              ·rcases step53 T (868) with d10x0|d10x0
               ·rcases step53 a (1) with d11x0|d11x0
                ·exact False.elim (FQ.f11 lpcb5c14f5f1k7 0 h.q.hv.1 h.pay.floor un ie high.eq g0x0 eq7 d1x1 d7x0 d9x0 d10x0 d11x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 0 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor hg ie high.eq eq7 y7 d1x1 d3x0 d6x0 d7x0 d8x0 d11x0
               ·rcases splitGap53 h.modT (by decide) (217) with d11x0|d11x0
                ·exact False.elim (FQ.f2 lpcb5c14f5f1k1 1 d3x0 d10x0 d11x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor hg ie high.eq eq7 y7 d3x0 d5x0 d7x0 d11x0
              ·rcases step53 e (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 2 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 y7 d3x0 d5x0 d6x0 d10x0
               ·rcases step53 b (0) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 3 ζ h.q.hc h.q.hX h.cz h.pay.floor high.eq g0x0 eq7 y7 d1x1 d2x0 d3x0 d6x0 d7x0 d8x0 d10x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 4 ζ h.q.hc h.q.hX h.bi h.cz g0x0 eq7 y7 d1x1 d2x0 d3x0 d5x0 d7x0 d8x0 d9x0 d10x0 d11x0
             ·exact False.elim (FQ.f2 lpcb5c14f5f1k1 2 un d6x0 d8x4)
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·exact False.elim (FQ.f6 lpcb5c14f5f1k3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x2 d4x0)
         ·rcases splitGap53 h.modT (by decide) (213) with d5x0|d5x0
          ·rcases step53 p (817) with d6x0|d6x0
           ·rcases step53 k (277) with d7x0|d7x0
            ·exact False.elim (FQ.f11 lpcb5c14f5f1k7 1 h.q.hv.1 ie lm high.eq high.w5 g0x0 wax0 d1x1 d3x0 d5x0 d6x0 d7x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 eq7 y7 d1x1 d3x0 d5x0 d6x0 d7x0
           ·rcases step53 k (277) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 6 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 y7 d1x1 d4x0 d5x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 eq7 y7 d1x1 d3x0 d3x2 d5x0 d7x0
          ·rcases step53 a (3) with d6x0|d6x0
           ·rcases step53 k (277) with d7x0|d7x0
            ·exact False.elim (FQ.f8 lpcb5c14f5f1k5 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d4x0 d6x0 d7x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 8 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.floor uv ie high.eq g0x0 eq7 y7 d1x1 d3x0 d3x2 d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact False.elim (FQ.f2 lpcb5c14f5f1k1 3 ay d6x0 d7x0)
            ·rcases step53 r (172) with d8x0|d8x0
             ·exact False.elim (FQ.f6 lpcb5c14f5f1k3 4 h.q.hv.1 hg ie lm d4x0 d6x0 d8x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d1x1 d8x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 11 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcb5c14f5f1k0 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 14 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k14 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 0 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 3 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 4 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 5 ζ h.q.he.1 h.bi h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq high.w2 g0x0 g0x1 y d0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 6 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpcb5c14f5f1k15 7 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor av cm ie lm high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x354
