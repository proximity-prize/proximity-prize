import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofE6463x120p0r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpcacaa16876r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpcacaa16876r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpcacaa16876r2:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpcacaa16876r3:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpcacaa16876r4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpcacaa16876r5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpcacaa16876r6:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lpcacaa16876r7:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpcacaa16876r8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpcacaa16876r9:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpcacaa16876r10:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpcacaa16876r11:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def lpcacaa16876r12:FQ.R:=.le (.v 2) (.add (.v 3) (.v 0))
private noncomputable def lpcacaa16876r13:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def lpcacaa16876r14:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lpcacaa16876r15:FQ.R:=.le (.mul (64) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def lpcacaa16876r16:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def lpcacaa16876r17:FQ.R:=.le (.add (.v 1) (.k 1)) (.v 2)
private noncomputable def lpcacaa16876r18:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 0)) (.v 3)) (.v 1))
private noncomputable def lpcacaa16876r19:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpcacaa16876r20:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 2))
private noncomputable def lpcacaa16876r21:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 1)) (.v 2))) (.mul (64) (.k 1))
private noncomputable def lpcacaa16876r22:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpcacaa16876r23:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpcacaa16876r24:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 0))
private noncomputable def lpcacaa16876r25:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lpcacaa16876r26:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (64) (.k 2))
private noncomputable def lpcacaa16876r27:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 0)
private noncomputable def lpcacaa16876r28:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpcacaa16876r29:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpcacaa16876r30:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lpcacaa16876r31:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpcacaa16876r32:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpcacaa16876r33:FQ.R:=.le (.v 5) (.k 42)
private noncomputable def lpcacaa16876r34:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpcacaa16876r35:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpcacaa16876r36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpcacaa16876r37:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpcacaa16876r38:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpcacaa16876r39:FQ.R:=.eq (.v 5) (.mul (2) (.k 64))
private noncomputable def lpcacaa16876r40:FQ.R:=.eq (.v 5) (.mul (3) (.k 64))
private noncomputable def lpcacaa16876r41:FQ.R:=.le (.mul (4) (.k 64)) (.v 5)
private noncomputable def lpcacaa16876r42:FQ.R:=.le (.k 64) (.v 2)
private noncomputable def lpcacaa16876r43:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lpcacaa16876r44:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lpcacaa16876r45:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lpcacaa16876r46:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 21))
private noncomputable def lpcacaa16876r47:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lpcacaa16876r48:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpcacaa16876r49:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpcacaa16876r50:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpcacaa16876r51:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpcacaa16876r52:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpcacaa16876r53:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lpcacaa16876r54:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def lpcacaa16876r55:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpcacaa16876r56:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lpcacaa16876r57:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lpcacaa16876r58:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 5)) (.v 3)) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lpcacaa16876r59:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lpcacaa16876r60:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lpcacaa16876r61:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lpcacaa16876r62:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpcacaa16876r63:FQ.R:=.le (.v 2) (.k 18)
private noncomputable def lpcacaa16876r64:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 0)
private noncomputable def lpcacaa16876r65:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcacaa16876r66:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpcacaa16876r67:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpcacaa16876r68:FQ.R:=.le (.v 4) (.k 37)
private noncomputable def lpcacaa16876r69:FQ.R:=.le (.mul (64) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpcacaa16876r70:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lpcacaa16876r71:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 4))
private noncomputable def lpcacaa16876r72:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpcacaa16876r73:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpcacaa16876r74:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lpcacaa16876r75:FQ.R:=.le (.mul (2) (.add (.k 6) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpcacaa16876r76:FQ.R:=.le (.v 4) (.k 50)
private noncomputable def lpcacaa16876r77:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpcacaa16876r78:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpcacaa16876r79:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def lpcacaa16876r80:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpcacaa16876r81:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpcacaa16876r82:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 2))
private noncomputable def lpcacaa16876r83:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 25))
private noncomputable def lpcacaa16876r84:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 1))
private noncomputable def lpcacaa16876r85:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lpcacaa16876r86:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lpcacaa16876r87:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lpcacaa16876r88:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpcacaa16876r89:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def lpcacaa16876r90:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lpcacaa16876r91:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lpcacaa16876r92:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def lpcacaa16876r93:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lpcacaa16876r94:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lpcacaa16876r95:FQ.R:=.le (.v 8) (.k 52)
private noncomputable def lpcacaa16876r96:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpcacaa16876r97:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpcacaa16876r98:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpcacaa16876r99:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lpcacaa16876r100:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def lpcacaa16876r101:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lpcacaa16876r102:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 2)))
private noncomputable def lpcacaa16876r103:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 3)
private noncomputable def lpcacaa16876r104:FQ.R:=.le (.v 5) (.k 52)
private noncomputable def lpcacaa16876r105:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8298956808) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-15352404537) (.v 2))) (.mul (3747763439) (.v 3))) (.mul (3928440730) (.sub (.v 4) (.v 5)))) (.mul (-6430703689) (.v 6))) (.mul (-4551190569) (.sub (.v 7) (.v 5)))) (.mul (1426177371) (.v 8))) (.mul (139567346) (.v 9))) (.mul (470900256) (.v 10))) (.k 0)
private noncomputable def lpcacaa16876r106:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpcacaa16876r107:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpcacaa16876r108:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcacaa16876r109:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpcacaa16876r110:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpcacaa16876r111:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpcacaa16876r112:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpcacaa16876r113:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpcacaa16876r114:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpcacaa16876r115:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpcacaa16876r116:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpcacaa16876r117:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpcacaa16876r118:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpcacaa16876r119:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 11)) (.v 6)) (.v 9)
private noncomputable def lpcacaa16876r120:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 11)
private noncomputable def lpcacaa16876r121:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpcacaa16876r122:FQ.R:=.le (.k 64) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcacaa16876r123:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8298956808) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-15352404537) (.v 2))) (.mul (3747763439) (.v 3))) (.mul (3928440730) (.sub (.v 4) (.v 5)))) (.mul (-6430703689) (.v 6))) (.mul (-4551190569) (.sub (.v 7) (.v 5)))) (.mul (1426177371) (.v 8))) (.mul (8893077176) (.v 6))) (.mul (139567346) (.v 9))) (.mul (470900256) (.v 10))) (.mul (200) (.v 11))) (.k 0)
private noncomputable def lpcacaa16876r124:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lpcacaa16876r125:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpcacaa16876r126:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lpcacaa16876r127:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 0))
private noncomputable def lpcacaa16876r128:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpcacaa16876r129:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lpcacaa16876r130:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lpcacaa16876r131:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcacaa16876r132:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def lpcacaa16876r133:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcacaa16876r134:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def lpcacaa16876r135:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1))
private noncomputable def lpcacaa16876r136:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcacaa16876r137:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def lpcacaa16876r138:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def lpcacaa16876r139:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def lpcacaa16876r140:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpcacaa16876r141:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcacaa16876r142:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcacaa16876r143:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def lpcacaa16876r144:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def lpcacaa16876r145:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def lpcacaa16876r146:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 26))
private noncomputable def lpcacaa16876r147:FQ.R:=.le (.mul (2) (.add (.k 26) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcacaa16876r148:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpcacaa16876r149:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 12)) (.v 6)) (.v 9)
private noncomputable def lpcacaa16876r150:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 12)
private noncomputable def lpcacaa16876r151:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpcacaa16876r152:FQ.R:=.le (.mul (64) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcacaa16876r153:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def lpcacaa16876r154:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 12)) (.v 4))
private noncomputable def lpcacaa16876r155:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpcacaa16876r156:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lpcacaa16876r157:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lpcacaa16876r158:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcacaa16876r159:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcacaa16876r160:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def lpcacaa16876r161:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def lpcacaa16876r162:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lpcacaa16876r163:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcacaa16876r164:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcacaa16876r165:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpcacaa16876r166:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpcacaa16876r167:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def lpcacaa16876r168:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcacaa16876r169:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpcacaa16876r170:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcacaa16876r171:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lpcacaa16876r172:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcacaa16876r173:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 24))
private noncomputable def lpcacaa16876r174:FQ.R:=.le (.v 12) (.k 14)
private noncomputable def lpcacaa16876r175:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def lpcacaa16876r176:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 12)
private noncomputable def lpcacaa16876r177:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 12)
private noncomputable def lpcacaa16876r178:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpcacaa16876r179:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpcacaa16876r180:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpcacaa16876r181:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lpcacaa16876r182:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpcacaa16876r183:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lpcacaa16876r184:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpcacaa16876r185:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lpcacaa16876r186:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lpcacaa16876r187:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def lpcacaa16876r188:FQ.R:=.le (.v 7) (.k 76)
private noncomputable def lpcacaa16876r189:FQ.R:=.le (.mul (64) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcacaa16876r190:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def lpcacaa16876r191:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 6))
private noncomputable def lpcacaa16876r192:FQ.R:=.le (.mul (2) (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcacaa16876r193:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 8))
private noncomputable def lpcacaa16876r194:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def lpcacaa16876r195:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lpcacaa16876r196:FQ.R:=.le (.v 7) (.k 93)
@[reducible] private noncomputable def lpcacaa16876c0:List FQ.C:=[⟨[lpcacaa16876r0,lpcacaa16876r1],[1,1]⟩,⟨[lpcacaa16876r1,lpcacaa16876r0],[1,1]⟩]
private theorem lpcacaa16876k0:FQ.allOk 1 lpcacaa16876c0=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c1:List FQ.C:=[⟨[lpcacaa16876r2,lpcacaa16876r0,lpcacaa16876r3],[1,1,1]⟩]
private theorem lpcacaa16876k1:FQ.allOk 2 lpcacaa16876c1=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c2:List FQ.C:=[⟨[lpcacaa16876r4,lpcacaa16876r5,lpcacaa16876r6,lpcacaa16876r7],[2,1,1,3]⟩,⟨[lpcacaa16876r8,lpcacaa16876r5,lpcacaa16876r9,lpcacaa16876r10],[3,1,1,2]⟩]
private theorem lpcacaa16876k2:FQ.allOk 3 lpcacaa16876c2=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c3:List FQ.C:=[⟨[lpcacaa16876r11,lpcacaa16876r12,lpcacaa16876r13,lpcacaa16876r14,lpcacaa16876r15],[2,2,2,-2,1]⟩,⟨[lpcacaa16876r16,lpcacaa16876r17,lpcacaa16876r18,lpcacaa16876r19,lpcacaa16876r20,lpcacaa16876r21],[2,5,-1,-1,2,2]⟩,⟨[lpcacaa16876r22,lpcacaa16876r23,lpcacaa16876r24,lpcacaa16876r25,lpcacaa16876r26,lpcacaa16876r27],[2,2,1,4,1,5]⟩]
private theorem lpcacaa16876k3:FQ.allOk 5 lpcacaa16876c3=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c4:List FQ.C:=[⟨[lpcacaa16876r4,lpcacaa16876r28,lpcacaa16876r29,lpcacaa16876r30,lpcacaa16876r31,lpcacaa16876r32,lpcacaa16876r33],[3,2,3,4,1,1,6]⟩,⟨[lpcacaa16876r8,lpcacaa16876r34,lpcacaa16876r35,lpcacaa16876r36,lpcacaa16876r37,lpcacaa16876r38,lpcacaa16876r39],[5,3,3,3,1,6,-4]⟩,⟨[lpcacaa16876r8,lpcacaa16876r34,lpcacaa16876r35,lpcacaa16876r36,lpcacaa16876r37,lpcacaa16876r38,lpcacaa16876r40],[5,3,3,3,1,6,-4]⟩,⟨[lpcacaa16876r8,lpcacaa16876r34,lpcacaa16876r35,lpcacaa16876r36,lpcacaa16876r37,lpcacaa16876r38,lpcacaa16876r41],[5,3,3,3,1,6,4]⟩]
private theorem lpcacaa16876k4:FQ.allOk 6 lpcacaa16876c4=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c5:List FQ.C:=[⟨[lpcacaa16876r4,lpcacaa16876r28,lpcacaa16876r42,lpcacaa16876r43,lpcacaa16876r44,lpcacaa16876r45,lpcacaa16876r46,lpcacaa16876r47],[6,4,2,2,2,3,3,3]⟩,⟨[lpcacaa16876r8,lpcacaa16876r48,lpcacaa16876r30,lpcacaa16876r49,lpcacaa16876r50,lpcacaa16876r51,lpcacaa16876r23,lpcacaa16876r52],[3,1,2,-1,1,3,-5,-1]⟩,⟨[lpcacaa16876r4,lpcacaa16876r53,lpcacaa16876r54,lpcacaa16876r55,lpcacaa16876r56,lpcacaa16876r57,lpcacaa16876r58,lpcacaa16876r59],[8,3,9,4,6,1,3,6]⟩,⟨[lpcacaa16876r22,lpcacaa16876r60,lpcacaa16876r55,lpcacaa16876r25,lpcacaa16876r61,lpcacaa16876r62,lpcacaa16876r63,lpcacaa16876r64],[12,3,2,36,2,11,12,27]⟩]
private theorem lpcacaa16876k5:FQ.allOk 7 lpcacaa16876c5=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c6:List FQ.C:=[⟨[lpcacaa16876r4,lpcacaa16876r28,lpcacaa16876r29,lpcacaa16876r36,lpcacaa16876r65,lpcacaa16876r66,lpcacaa16876r67,lpcacaa16876r68,lpcacaa16876r69],[28,12,2,4,4,4,-2,10,1]⟩,⟨[lpcacaa16876r70,lpcacaa16876r42,lpcacaa16876r71,lpcacaa16876r72,lpcacaa16876r73,lpcacaa16876r74,lpcacaa16876r55,lpcacaa16876r75,lpcacaa16876r76],[15,18,-15,3,2,2,11,15,27]⟩]
private theorem lpcacaa16876k6:FQ.allOk 8 lpcacaa16876c6=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c7:List FQ.C:=[⟨[lpcacaa16876r8,lpcacaa16876r34,lpcacaa16876r35,lpcacaa16876r36,lpcacaa16876r77,lpcacaa16876r78,lpcacaa16876r79,lpcacaa16876r80,lpcacaa16876r81,lpcacaa16876r82],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lpcacaa16876r8,lpcacaa16876r34,lpcacaa16876r35,lpcacaa16876r36,lpcacaa16876r77,lpcacaa16876r78,lpcacaa16876r79,lpcacaa16876r80,lpcacaa16876r83,lpcacaa16876r84],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lpcacaa16876r8,lpcacaa16876r34,lpcacaa16876r29,lpcacaa16876r36,lpcacaa16876r85,lpcacaa16876r86,lpcacaa16876r87,lpcacaa16876r82,lpcacaa16876r83,lpcacaa16876r73],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r88,lpcacaa16876r89,lpcacaa16876r90,lpcacaa16876r91,lpcacaa16876r92,lpcacaa16876r93,lpcacaa16876r94,lpcacaa16876r95],[7,1,1,6,3,-3,1,3,3,8]⟩,⟨[lpcacaa16876r96,lpcacaa16876r97,lpcacaa16876r98,lpcacaa16876r99,lpcacaa16876r100,lpcacaa16876r101,lpcacaa16876r102,lpcacaa16876r7,lpcacaa16876r103,lpcacaa16876r104],[27,24,60,49,288,108,49,1039,3,27]⟩]
private theorem lpcacaa16876k7:FQ.allOk 9 lpcacaa16876c7=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c8:List FQ.C:=[⟨[lpcacaa16876r105,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r29,lpcacaa16876r107,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r112,lpcacaa16876r113],[3,4278532113,8400,3383,802,6343334255,1868248715,418702038,1412700768,1868249517,19292111067,-7506789679]⟩,⟨[lpcacaa16876r105,lpcacaa16876r106,lpcacaa16876r114,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r115,lpcacaa16876r116,lpcacaa16876r117],[3,4278532113,6430713488,6430701488,12774039548,8298954008,418702038,1412700768,1868249517,12861397579,6430704491,5892661095]⟩]
private theorem lpcacaa16876k8:FQ.allOk 11 lpcacaa16876c8=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c9:List FQ.C:=[⟨[lpcacaa16876r105,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r110,lpcacaa16876r119,lpcacaa16876r111,lpcacaa16876r115,lpcacaa16876r112,lpcacaa16876r120,lpcacaa16876r121,lpcacaa16876r122],[2,2852354742,5163986805,4787159422,1803769062,941800512,279134692,1245499678,12002786156,5743473335,279134692,8234474415,3060533145]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r77,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r121,lpcacaa16876r7],[2,2852354742,4924746974,5600,2502263761,6731153799,3747763439,279134692,941800512,1245499678,400,5354617699,15713755318]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r23,lpcacaa16876r126,lpcacaa16876r127],[6,8557064226,14774257722,25548079096,16597908016,837404076,2825401536,3736499034,1200,14774240922,10948554236,12861408982,5354617699]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r128,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r129,lpcacaa16876r130,lpcacaa16876r127],[2,2852354742,20277160912,2983390360,279134692,941800512,28271061456,27025561778,400,3679247296,16597908016,1245499678,4551190569]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r121,lpcacaa16876r129,lpcacaa16876r7],[1,1426177371,2462373487,2502266561,2114445019,622749839,139567346,470900256,622749839,200,3928440730,2502263761,12861405181]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r131,lpcacaa16876r132,lpcacaa16876r23,lpcacaa16876r133],[1,1426177371,14689771025,1491695180,139567346,470900256,622749839,200,6390814217,3928440730,5354617699,8961590320,4551190569]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r128,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r121,lpcacaa16876r134,lpcacaa16876r135],[1,1426177371,5587389887,1491695180,139567346,470900256,14135530728,13512780889,200,1839623648,4551190569,3747763439,622749839]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r128,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r121,lpcacaa16876r136],[2,2852354742,7427016335,6731153799,3747763439,279134692,941800512,9532244261,8286744583,400,7427010735,5354617699,2502263761]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r34,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r7,lpcacaa16876r137,lpcacaa16876r138,lpcacaa16876r139,lpcacaa16876r140],[2,2852354742,2983390360,279134692,941800512,1245499678,400,3679247296,27025561778,4551190569,1245499678,16597908016,20277160912]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r29,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r141,lpcacaa16876r142,lpcacaa16876r143],[1,1426177371,1036199318,8206972638,6042885749,4551190569,139567346,1564550351,200,5354614899,3928440730,470900256,5354617699]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r7,lpcacaa16876r137,lpcacaa16876r142,lpcacaa16876r144],[1,1426177371,2462373487,6430707291,2114445019,622749839,139567346,1564550351,200,12861405181,1964220365,470900256,6430704491]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r29,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r141,lpcacaa16876r143],[1,1426177371,1036199318,8206972638,6042885749,4551190569,139567346,470900256,622749839,200,5354614899,3928440730,5354617699]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r7,lpcacaa16876r137,lpcacaa16876r145,lpcacaa16876r146],[6,8557064226,16800,25548079096,16597908016,837404076,2825401536,3736499034,1200,25722795158,5354617699,27635649904,14774240922]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r7,lpcacaa16876r137,lpcacaa16876r147],[6,8557064226,27635649904,16800,25548079096,16597908016,837404076,2825401536,3736499034,1200,25722795158,5354617699,12861408982]⟩]
private theorem lpcacaa16876k9:FQ.allOk 12 lpcacaa16876c9=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c10:List FQ.C:=[⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r148,lpcacaa16876r34,lpcacaa16876r149,lpcacaa16876r111,lpcacaa16876r128,lpcacaa16876r150,lpcacaa16876r151,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r121,lpcacaa16876r130,lpcacaa16876r152],[2,2852354742,14537054192,2983390360,161409628,16424656428,15165828122,161409628,39241688,400,840517132,20889324832,4245639470,5178235711]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r148,lpcacaa16876r34,lpcacaa16876r149,lpcacaa16876r111,lpcacaa16876r153,lpcacaa16876r154,lpcacaa16876r155,lpcacaa16876r156,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r159],[2,2852354742,3482896984,2983390360,43684564,3600000958,10009398420,31249130464,16155080598,12467710512,27221912090,22460666848,8631504255,235450128]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r155,lpcacaa16876r156,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r160,lpcacaa16876r161,lpcacaa16876r162],[2,2852354742,2983390360,941800512,1245499678,11788137658,10636410402,16992028002,25336766532,23576274916,6539110359,5024421656,5368042542,139567346]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r114,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r153,lpcacaa16876r154,lpcacaa16876r155,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r163,lpcacaa16876r164],[2,2852354742,13770197940,2983390360,941800512,1245499678,8789207412,24971948776,6828193518,38520577650,14787067504,6539110359,5024421656,139567346]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r29,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r150,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r154,lpcacaa16876r137,lpcacaa16876r165,lpcacaa16876r166],[10,14261773710,11762353888,10010,46867268154,31950316354,1395673460,12861408982,25722819964,12861380982,-12861408982,13211499159,27114865228,22405862668]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r137,lpcacaa16876r167,lpcacaa16876r144],[4,5704709484,9849493948,33195827232,5966780720,558269384,1883601024,2490999356,1245499678,61409618148,2490998556,8479631299,1245499678,31950316354]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r114,lpcacaa16876r29,lpcacaa16876r148,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r110,lpcacaa16876r149,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r154,lpcacaa16876r137,lpcacaa16876r168],[2,2852354742,23310283218,31005165964,11723651464,19044241864,16060851504,941800512,279134692,1245499678,27955895900,-13977947750,11196549297,14257082442]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r34,lpcacaa16876r149,lpcacaa16876r111,lpcacaa16876r125,lpcacaa16876r153,lpcacaa16876r154,lpcacaa16876r169,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r159],[2,2852354742,13901306976,2983390360,43684564,3600000958,3482896984,3863781610,12812280034,3687370086,27221912090,24918913572,8631504255,235450128]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r170,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r160,lpcacaa16876r162],[2,2852354742,887900376,10736085084,2983390360,941800512,1245499678,11788137658,6355617600,30704809074,23576274916,6539110359,10392464198,139567346]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r170,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r163,lpcacaa16876r161,lpcacaa16876r171],[2,2852354742,11328018668,2983390360,941800512,1245499678,11788137658,6355617600,31000775866,23576274916,6539110359,10688430990,10392464198,139567346]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r169,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r163,lpcacaa16876r172,lpcacaa16876r1,lpcacaa16876r173],[10,14261773710,14916951800,4709002560,6227498390,-6978367300,26367622236,181371501566,91513752344,32695551795,13890721596,697836730,22462773368,7773345354]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r114,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r172,lpcacaa16876r174,lpcacaa16876r175],[2,2852354742,657946866,16318778924,2983390360,941800512,1245499678,24971948776,33496155994,49943897152,6539110359,139567346,26367622236,45907050954]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r169,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r172,lpcacaa16876r1,lpcacaa16876r138,lpcacaa16876r176],[14,19966483194,20883732520,6592603584,8718497746,-51441879008,45249104088,234473091958,78112655536,45773772513,976971422,112014067972,85892580114,41672164788]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r149,lpcacaa16876r111,lpcacaa16876r154,lpcacaa16876r169,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r1,lpcacaa16876r177,lpcacaa16876r178],[2,2852354742,2983390360,941800512,279134692,1245499678,-904148010,4170334466,30704809074,14873041444,4864302207,12906934166,1183282702,13544550598]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r118,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r125,lpcacaa16876r153,lpcacaa16876r154,lpcacaa16876r169,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r179],[6,8557064226,20614873660,8950171080,2825401536,3736499034,63642692976,11766083086,39485269638,12110539794,28471734246,80348364908,27991371837,837404076]⟩,⟨[lpcacaa16876r123,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r153,lpcacaa16876r154,lpcacaa16876r180,lpcacaa16876r7,lpcacaa16876r181,lpcacaa16876r182],[2,5875531620,5600,6731153799,3747763439,279134692,941800512,1245499678,950784646,2852353938,2502263761,5704700274,-950785850,-2852354742]⟩]
private theorem lpcacaa16876k10:FQ.allOk 13 lpcacaa16876c10=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c11:List FQ.C:=[⟨[lpcacaa16876r123,lpcacaa16876r118,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r153,lpcacaa16876r154,lpcacaa16876r180,lpcacaa16876r7,lpcacaa16876r183,lpcacaa16876r184],[2,5875531620,5600,6731153799,3747763439,279134692,941800512,1245499678,950784646,2852353938,2502263761,5704700274,-936,950784914]⟩,⟨[lpcacaa16876r123,lpcacaa16876r4,lpcacaa16876r29,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r185,lpcacaa16876r125,lpcacaa16876r153,lpcacaa16876r154,lpcacaa16876r180,lpcacaa16876r186],[2,5875537220,170831346,6731153799,3747763439,279134692,941800512,1245499678,1901568892,5875531620,950784646,2852353938,2502263761,950785850]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r124,lpcacaa16876r125,lpcacaa16876r154,lpcacaa16876r23,lpcacaa16876r187,lpcacaa16876r188,lpcacaa16876r189],[2,2852354742,21522660590,2983390360,279134692,941800512,1245499678,30704817076,4924746974,-15352408338,25780062100,-15352408338,31950316354,3747763439]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r149,lpcacaa16876r111,lpcacaa16876r125,lpcacaa16876r154,lpcacaa16876r170,lpcacaa16876r23,lpcacaa16876r187,lpcacaa16876r157,lpcacaa16876r158],[2,2852354742,50681630024,2983390360,941800512,279134692,1245499678,42736891860,19947524320,37533010194,-12032082786,19668389628,39895048240,4864302207]⟩,⟨[lpcacaa16876r123,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r125,lpcacaa16876r154,lpcacaa16876r180,lpcacaa16876r23,lpcacaa16876r187,lpcacaa16876r181,lpcacaa16876r182],[2,5875537220,6731153799,3747763439,279134692,941800512,1245499678,4924746974,950784646,4403833053,-6826323868,950784646,-950785850,-2852354742]⟩,⟨[lpcacaa16876r123,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r125,lpcacaa16876r154,lpcacaa16876r180,lpcacaa16876r23,lpcacaa16876r187,lpcacaa16876r183,lpcacaa16876r184],[2,5875537220,6731153799,3747763439,279134692,941800512,1245499678,4924746974,950784646,4403833053,-6826323868,950784646,-936,950784914]⟩,⟨[lpcacaa16876r123,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r108,lpcacaa16876r109,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r185,lpcacaa16876r125,lpcacaa16876r154,lpcacaa16876r180,lpcacaa16876r23,lpcacaa16876r187,lpcacaa16876r186],[2,5875537220,6731153799,3747763439,279134692,941800512,1245499678,1901568892,4924746974,950784646,4403833053,-6826323868,950784646,950785850]⟩]
private theorem lpcacaa16876k11:FQ.allOk 13 lpcacaa16876c11=true:=by decide +kernel
@[reducible] private noncomputable def lpcacaa16876c12:List FQ.C:=[⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r190,lpcacaa16876r154,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r163,lpcacaa16876r172,lpcacaa16876r191,lpcacaa16876r192],[2,2852354742,46484848316,2983390360,941800512,1245499678,26367622236,24971948776,48579190690,49943897152,6539110359,15083034696,139567346,26367622236,45907050954]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r190,lpcacaa16876r154,lpcacaa16876r7,lpcacaa16876r157,lpcacaa16876r158,lpcacaa16876r163,lpcacaa16876r172,lpcacaa16876r193,lpcacaa16876r141],[2,2852354742,46484848316,2983390360,941800512,1245499678,26367622236,24971948776,48579190690,49943897152,6539110359,15083034696,139567346,26367622236,45907050954]⟩,⟨[lpcacaa16876r123,lpcacaa16876r106,lpcacaa16876r114,lpcacaa16876r4,lpcacaa16876r34,lpcacaa16876r110,lpcacaa16876r111,lpcacaa16876r194,lpcacaa16876r124,lpcacaa16876r154,lpcacaa16876r7,lpcacaa16876r158,lpcacaa16876r172,lpcacaa16876r195,lpcacaa16876r196],[2,2852354742,657946866,16318778924,2983390360,941800512,1245499678,19539428718,41870204756,-20935102178,33496155994,6539110359,139567346,19539428718,45907050954]⟩]
private theorem lpcacaa16876k12:FQ.allOk 14 lpcacaa16876c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x120p0r0:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpcacaa16876k8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 0 ζ h.q.hc h.q.he.1 h.b0 h.so h.pay.pole.1 h.pay.floor un ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpcacaa16876k8 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 un hg hw d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 2 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un hg ie d1x0 d1x2 d2x0
    ·exact False.elim (FQ.f5 lpcacaa16876k3 0 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 3 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un uv hg ie d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 0 ζ h.q.hc h.q.hv.2 h.b0 h.pay.floor un uv av rb hg ie hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un hg hw d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 5 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un hg ie d1x0 d2x0 d3x0 d3x3
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 6 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un uv hg ie hw d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 7 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg ie hw d3x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·exact False.elim (FQ.f6 lpcacaa16876k4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d1x0)
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (FQ.f9 lpcacaa16876k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d4x0)
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lpcacaa16876k0 0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 1 ζ h.q.hc h.q.hv.2 h.b0 h.pay.floor un lm high.eq d0x0 d1x0 d2x0 d3x0 d4x0 d6x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 2 ζ h.q.hc h.b0 h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x0 d4x0 d5x1 d5x2 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 3 ζ h.q.hc h.q.he.2 h.b0 h.pay.pole.1 un lm high.eq d0x0 d2x0 d3x0 d4x0 d5x1 d5x3
       ·exact False.elim (FQ.f7 lpcacaa16876k5 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d5x1)
       ·exact False.elim (FQ.f7 lpcacaa16876k5 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d5x1)
     ·exact False.elim (FQ.f6 lpcacaa16876k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d3x0)
     ·exact False.elim (FQ.f6 lpcacaa16876k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d3x0)
     ·exact False.elim (FQ.f6 lpcacaa16876k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d3x0)
    ·exact False.elim (FQ.f7 lpcacaa16876k5 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d2x0 d2x1)
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·rcases step53 k (37) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lpcacaa16876k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d4x0 d6x0)
        ·exact False.elim (FQ.f8 lpcacaa16876k6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d5x0 d6x0)
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lpcacaa16876k7 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d3x0 d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 8 ζ h.q.hc h.b0 h.pay.pos h.pay.pole.1 un hg ie d1x0 d3x0 d4x0 d5x0 d6x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos av hg ie high.eq d3x0 d5x0 d6x0
        ·rcases step53 k (38) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un hg ie d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos un hg d1x0 d3x0 d6x0 d7x0
       ·rcases step53 k (38) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg ie d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pos h.pay.pole.1 un high.eq d1x0 d2x0 d3x0 d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lpcacaa16876k1 0 ay d5x1 d6x0)
        ·rcases step53 r (52) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lpcacaa16876k7 3 h.q.hv.1 h.b0 h.so hg ie high.eq d3x0 d4x0 d5x1 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 12 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un hg d1x0 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpcacaa16876k9 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un hg d1x0 d3x0 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor un hg high.eq d3x0 d5x2
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lpcacaa16876k0 0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 7 ζ h.q.hc h.q.he.1 h.b0 h.pay.floor un ie lm high.eq high.w5 d1x0 d2x0 d3x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x3
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 lpcacaa16876k0 1 d4x0 d5x0)
       ·exact False.elim (FQ.f7 lpcacaa16876k5 2 h.q.hi high.eq d0x0 d1x0 d2x0 d4x1 d4x2 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 9 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x2 d5x3
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 a (18) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (25) with d9x0|d9x0
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 10 ζ h.q.hc h.b0 h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d5x3 d6x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcacaa16876k12 0 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x0 d4x1 d5x3 d11x0 d12x0
             ·rcases step53 r (50) with d12x0|d12x0
              ·exact False.elim (FQ.f8 lpcacaa16876k6 1 ya hg high.eq high.w5 d1x0 d4x1 d6x0 d11x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un high.eq d1x0 d2x0 d3x0 d5x3 d10x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 12 ζ h.q.hc h.b0 h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d3x0 d5x3 d6x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcacaa16876k12 1 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x0 d4x1 d5x3 d8x0 d9x0
          ·rcases step53 w (93) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcacaa16876k12 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ya hg high.eq d1x0 d3x0 d5x3 d8x0 d9x0
           ·exact False.elim (FQ.f7 lpcacaa16876k5 3 high.eq high.w5 d1x0 d2x0 d4x1 d6x0 d7x0 d9x0)
         ·rcases step53 p (52) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lpcacaa16876k7 4 h.pay.floor high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d6x0 d7x0 d8x0)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 lpcacaa16876k2 0 h.q.hi d1x0 d4x1 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 13 ζ h.q.hc h.b0 h.pay.pole.1 h.pay.floor un high.eq high.w5 d1x0 d2x0 d3x0 d6x0 d7x0 d9x0
        ·exact False.elim (FQ.f3 lpcacaa16876k2 1 h.q.he.2 d1x0 d4x1 d6x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 14 ζ h.q.hc h.q.he.1 h.b0 h.pay.pole.1 un ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 14 ζ h.q.hc h.q.he.1 h.b0 h.pay.pole.1 un ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k10 15 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un lm high.eq high.w2 d1x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k11 0 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un lm high.eq high.w2 d1x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k11 1 ζ h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un cm ie lm high.eq high.w2 d2x1
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases step53 w (76) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·exact False.elim (FQ.f5 lpcacaa16876k3 1 hg hw high.eq d1x1 d1x3 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k11 2 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un hg ie high.eq d1x0 d1x1 d4x0 d5x0
      ·exact False.elim (FQ.f5 lpcacaa16876k3 2 high.eq d1x1 d1x3 d2x0 d3x0 d4x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k11 3 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 h.pay.floor un ie high.eq d0x0 d1x0 d1x1 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k11 4 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ie high.eq high.w2 d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k11 5 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ie high.eq high.w2 d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpcacaa16876k11 6 ζ h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un cm ie high.eq high.w2 d1x0 d1x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x120p0r0

section ProofsLocalPay71PriceProofE6463x233p0r15
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp59cf75b8f0r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp59cf75b8f0r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp59cf75b8f0r2:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp59cf75b8f0r3:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 2))
private noncomputable def lp59cf75b8f0r4:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def lp59cf75b8f0r5:FQ.R:=.le (.sub (.add (.v 1) (.v 2)) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp59cf75b8f0r6:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp59cf75b8f0r7:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp59cf75b8f0r8:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp59cf75b8f0r9:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp59cf75b8f0r10:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp59cf75b8f0r11:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp59cf75b8f0r12:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp59cf75b8f0r13:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def lp59cf75b8f0r14:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def lp59cf75b8f0r15:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def lp59cf75b8f0r16:FQ.R:=.le (.sub (.add (.v 1) (.v 3)) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp59cf75b8f0r17:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp59cf75b8f0r18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp59cf75b8f0r19:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp59cf75b8f0r20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp59cf75b8f0r21:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp59cf75b8f0r22:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mulr (.v 4) (2))
private noncomputable def lp59cf75b8f0r23:FQ.R:=.le (.mul (4) (.add (.k 312) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp59cf75b8f0r24:FQ.R:=.le (.mul (4) (.add (.k 209) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp59cf75b8f0r25:FQ.R:=.le (.v 4) (.mul (16) (.k 130))
private noncomputable def lp59cf75b8f0r26:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp59cf75b8f0r27:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp59cf75b8f0r28:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp59cf75b8f0r29:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp59cf75b8f0r30:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp59cf75b8f0r31:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def lp59cf75b8f0r32:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lp59cf75b8f0r33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp59cf75b8f0r34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp59cf75b8f0r35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp59cf75b8f0r36:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp59cf75b8f0r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp59cf75b8f0r38:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def lp59cf75b8f0r39:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 8)) (.v 3)) (.v 9))
private noncomputable def lp59cf75b8f0r40:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 9)) (.v 6))) (.mulr (.v 7) (2))
private noncomputable def lp59cf75b8f0r41:FQ.R:=.le (.sub (.sub (.v 9) (.v 8)) (.v 0)) (.mul (2) (.neg (.k 206)))
private noncomputable def lp59cf75b8f0r42:FQ.R:=.le (.v 7) (.mul (16) (.k 128))
private noncomputable def lp59cf75b8f0r43:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 7)
private noncomputable def lp59cf75b8f0r44:FQ.R:=.le (.sub (.sub (.mul (3) (.v 9)) (.mul (2) (.v 8))) (.v 0)) (.mul (2) (.k 411))
private noncomputable def lp59cf75b8f0r45:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp59cf75b8f0r46:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mulr (.v 9) (2))
private noncomputable def lp59cf75b8f0r47:FQ.R:=.le (.mul (2) (.add (.k 411) (.k 1))) (.sub (.sub (.mul (3) (.v 8)) (.mul (2) (.v 7))) (.v 0))
private noncomputable def lp59cf75b8f0r48:FQ.R:=.le (.mul (4) (.add (.k 207) (.k 1))) (.add (.sub (.sub (.v 6) (.v 8)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp59cf75b8f0r49:FQ.R:=.le (.v 9) (.mul (16) (.k 129))
private noncomputable def lp59cf75b8f0r50:FQ.R:=.le (.mul (4) (.add (.k 210) (.k 1))) (.add (.sub (.sub (.v 6) (.v 9)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp59cf75b8f0r51:FQ.R:=.le (.add (.add (.v 5) (.v 3)) (.mul (2) (.v 0))) (.mul (4) (.k 315))
private noncomputable def lp59cf75b8f0r52:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 7)
private noncomputable def lp59cf75b8f0r53:FQ.R:=.le (.mul (2) (.add (.neg (.k 414)) (.k 1))) (.add (.sub (.sub (.v 6) (.mul (2) (.v 9))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lp59cf75b8f0r54:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10897593541) (.sub (.v 0) (.v 1))) (.mul (10688242529) (.v 1))) (.mul (-9743450159) (.v 2))) (.mul (3496721552) (.v 3))) (.mul (4697488593) (.sub (.v 4) (.v 5)))) (.mul (-8194209745) (.v 6))) (.mul (-4877720829) (.sub (.v 7) (.v 5)))) (.mul (172668659) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1562201826) (.v 11))) (.mul (139567346) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp59cf75b8f0r55:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp59cf75b8f0r56:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp59cf75b8f0r57:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp59cf75b8f0r58:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp59cf75b8f0r59:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp59cf75b8f0r60:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp59cf75b8f0r61:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp59cf75b8f0r62:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp59cf75b8f0r63:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp59cf75b8f0r64:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp59cf75b8f0r65:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp59cf75b8f0r66:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp59cf75b8f0r67:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp59cf75b8f0r68:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp59cf75b8f0r69:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp59cf75b8f0r70:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp59cf75b8f0r71:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp59cf75b8f0r72:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp59cf75b8f0r73:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp59cf75b8f0r74:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp59cf75b8f0r75:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp59cf75b8f0r76:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp59cf75b8f0r77:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp59cf75b8f0r78:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp59cf75b8f0r79:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp59cf75b8f0r80:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp59cf75b8f0r81:FQ.R:=.le (.k 2048) (.v 13)
private noncomputable def lp59cf75b8f0r82:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp59cf75b8f0r83:FQ.R:=.le (.v 13) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp59cf75b8f0r84:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp59cf75b8f0r85:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp59cf75b8f0r86:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def lp59cf75b8f0r87:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10897593541) (.sub (.v 0) (.v 1))) (.mul (10688242529) (.v 1))) (.mul (-9743450159) (.v 2))) (.mul (3496721552) (.v 3))) (.mul (4697488593) (.sub (.v 4) (.v 5)))) (.mul (-8194209745) (.v 6))) (.mul (-4877720829) (.sub (.v 7) (.v 5)))) (.mul (172668659) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1562201826) (.v 11))) (.mul (120) (.v 6))) (.mul (139567346) (.v 12))) (.mul (200) (.v 10))) (.mul (668662) (.v 13))) (.k 0)
private noncomputable def lp59cf75b8f0r88:FQ.R:=.le (.k 2048) (.v 14)
private noncomputable def lp59cf75b8f0r89:FQ.R:=.le (.v 14) (.v 13)
private noncomputable def lp59cf75b8f0r90:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp59cf75b8f0r91:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) (-1))
private noncomputable def lp59cf75b8f0r92:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp59cf75b8f0r93:FQ.R:=.le (.mulr (.v 14) (0)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp59cf75b8f0r94:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp59cf75b8f0r95:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp59cf75b8f0r96:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp59cf75b8f0r97:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lp59cf75b8f0r98:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp59cf75b8f0r99:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp59cf75b8f0r100:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp59cf75b8f0r101:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) (0))
private noncomputable def lp59cf75b8f0r102:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp59cf75b8f0r103:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp59cf75b8f0r104:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp59cf75b8f0r105:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp59cf75b8f0r106:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp59cf75b8f0r107:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp59cf75b8f0r108:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp59cf75b8f0r109:FQ.R:=.le (.mulr (.v 14) (1)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp59cf75b8f0r110:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp59cf75b8f0r111:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp59cf75b8f0r112:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) (2))
private noncomputable def lp59cf75b8f0r113:FQ.R:=.le (.mul (2) (.add (.k 411) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13))) (.v 6))
private noncomputable def lp59cf75b8f0r114:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 207))
private noncomputable def lp59cf75b8f0r115:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp59cf75b8f0r116:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 14)
private noncomputable def lp59cf75b8f0r117:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 312))
private noncomputable def lp59cf75b8f0r118:FQ.R:=.le (.mul (4) (.add (.k 312) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp59cf75b8f0r119:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 209))
private noncomputable def lp59cf75b8f0r120:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 14)
private noncomputable def lp59cf75b8f0r121:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 210))
private noncomputable def lp59cf75b8f0r122:FQ.R:=.le (.mul (4) (.add (.k 315) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp59cf75b8f0r123:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 211))
private noncomputable def lp59cf75b8f0r124:FQ.R:=.le (.mul (4) (.add (.k 211) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp59cf75b8f0r125:FQ.R:=.le (.mul (2) (.add (.neg (.k 206)) (.k 1))) (.sub (.sub (.v 4) (.v 13)) (.v 6))
private noncomputable def lp59cf75b8f0r126:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp59cf75b8f0r127:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp59cf75b8f0r128:FQ.R:=.le (.mulr (.v 14) (3)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp59cf75b8f0r129:FQ.R:=.eq (.v 13) (.v 14)
private noncomputable def lp59cf75b8f0r130:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp59cf75b8f0r131:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp59cf75b8f0r132:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp59cf75b8f0r133:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp59cf75b8f0r134:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp59cf75b8f0r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp59cf75b8f0r136:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp59cf75b8f0r137:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lp59cf75b8f0r138:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp59cf75b8f0r139:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp59cf75b8f0r140:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp59cf75b8f0r141:FQ.R:=.eq (.v 13) (.mul (2) (.v 14))
private noncomputable def lp59cf75b8f0r142:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp59cf75b8f0r143:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 11)
private noncomputable def lp59cf75b8f0r144:FQ.R:=.eq (.v 13) (.mul (3) (.v 14))
private noncomputable def lp59cf75b8f0r145:FQ.R:=.le (.mul (4) (.v 14)) (.v 11)
private noncomputable def lp59cf75b8f0r146:FQ.R:=.eq (.v 8) (.k 1)
@[reducible] private noncomputable def lp59cf75b8f0c0:List FQ.C:=[⟨[lp59cf75b8f0r0,lp59cf75b8f0r1],[1,1]⟩,⟨[lp59cf75b8f0r1,lp59cf75b8f0r0],[1,1]⟩]
private theorem lp59cf75b8f0k0:FQ.allOk 1 lp59cf75b8f0c0=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c1:List FQ.C:=[⟨[lp59cf75b8f0r2,lp59cf75b8f0r3,lp59cf75b8f0r4,lp59cf75b8f0r5],[2,1,3,2]⟩,⟨[lp59cf75b8f0r2,lp59cf75b8f0r6,lp59cf75b8f0r7,lp59cf75b8f0r8],[3,1,1,2]⟩]
private theorem lp59cf75b8f0k1:FQ.allOk 3 lp59cf75b8f0c1=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c2:List FQ.C:=[⟨[lp59cf75b8f0r2,lp59cf75b8f0r9,lp59cf75b8f0r10,lp59cf75b8f0r11,lp59cf75b8f0r12],[3,2,1,1,2]⟩]
private theorem lp59cf75b8f0k2:FQ.allOk 4 lp59cf75b8f0c2=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c3:List FQ.C:=[⟨[lp59cf75b8f0r2,lp59cf75b8f0r13,lp59cf75b8f0r14,lp59cf75b8f0r15,lp59cf75b8f0r16],[1,1,2,1,1]⟩,⟨[lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r19,lp59cf75b8f0r20,lp59cf75b8f0r21,lp59cf75b8f0r10],[4,1,1,1,3,2]⟩]
private theorem lp59cf75b8f0k3:FQ.allOk 5 lp59cf75b8f0c3=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c4:List FQ.C:=[⟨[lp59cf75b8f0r2,lp59cf75b8f0r22,lp59cf75b8f0r23,lp59cf75b8f0r24,lp59cf75b8f0r25],[8,1,2,2,2]⟩,⟨[lp59cf75b8f0r2,lp59cf75b8f0r18,lp59cf75b8f0r26,lp59cf75b8f0r27,lp59cf75b8f0r28,lp59cf75b8f0r29],[2,1,1,-3,1,1]⟩,⟨[lp59cf75b8f0r30,lp59cf75b8f0r31,lp59cf75b8f0r32,lp59cf75b8f0r28,lp59cf75b8f0r33],[1,1,-5,1,1]⟩]
private theorem lp59cf75b8f0k4:FQ.allOk 6 lp59cf75b8f0c4=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c5:List FQ.C:=[⟨[lp59cf75b8f0r2,lp59cf75b8f0r18,lp59cf75b8f0r34,lp59cf75b8f0r35,lp59cf75b8f0r36,lp59cf75b8f0r37,lp59cf75b8f0r38,lp59cf75b8f0r39,lp59cf75b8f0r40,lp59cf75b8f0r41,lp59cf75b8f0r42],[5,7,3,3,1,1,1,-3,1,5,1]⟩,⟨[lp59cf75b8f0r2,lp59cf75b8f0r18,lp59cf75b8f0r34,lp59cf75b8f0r35,lp59cf75b8f0r36,lp59cf75b8f0r37,lp59cf75b8f0r38,lp59cf75b8f0r39,lp59cf75b8f0r40,lp59cf75b8f0r43,lp59cf75b8f0r44],[5,21,9,9,3,3,8,-9,3,2,5]⟩,⟨[lp59cf75b8f0r2,lp59cf75b8f0r18,lp59cf75b8f0r34,lp59cf75b8f0r35,lp59cf75b8f0r36,lp59cf75b8f0r37,lp59cf75b8f0r45,lp59cf75b8f0r46,lp59cf75b8f0r47,lp59cf75b8f0r48,lp59cf75b8f0r49],[7,7,3,3,1,1,1,1,1,4,2]⟩,⟨[lp59cf75b8f0r2,lp59cf75b8f0r18,lp59cf75b8f0r34,lp59cf75b8f0r35,lp59cf75b8f0r36,lp59cf75b8f0r37,lp59cf75b8f0r38,lp59cf75b8f0r39,lp59cf75b8f0r40,lp59cf75b8f0r50,lp59cf75b8f0r51],[2,14,6,6,2,2,2,-1,1,3,2]⟩,⟨[lp59cf75b8f0r2,lp59cf75b8f0r18,lp59cf75b8f0r34,lp59cf75b8f0r35,lp59cf75b8f0r36,lp59cf75b8f0r37,lp59cf75b8f0r38,lp59cf75b8f0r39,lp59cf75b8f0r40,lp59cf75b8f0r52,lp59cf75b8f0r53],[15,21,9,9,3,3,8,-4,3,2,5]⟩]
private theorem lp59cf75b8f0k5:FQ.allOk 10 lp59cf75b8f0c5=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c6:List FQ.C:=[⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r17,lp59cf75b8f0r56,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r60,lp59cf75b8f0r61,lp59cf75b8f0r62,lp59cf75b8f0r63,lp59cf75b8f0r64,lp59cf75b8f0r65,lp59cf75b8f0r66],[2,3124403652,4627600696,13289940262,418701624,400,279134692,82552741,262784577,165105082,16223314408,262784577,-6993442304,690675036]⟩,⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r17,lp59cf75b8f0r36,lp59cf75b8f0r67,lp59cf75b8f0r57,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r63,lp59cf75b8f0r70,lp59cf75b8f0r71],[12,18746421912,27765601776,4842647771,7005434603,2512212144,1674808152,3153419724,990630492,2072023908,44521780742,13938920212,53808736198]⟩,⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r17,lp59cf75b8f0r56,lp59cf75b8f0r57,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r61,lp59cf75b8f0r63,lp59cf75b8f0r65,lp59cf75b8f0r72,lp59cf75b8f0r73],[1,1562201826,2403916266,6825202367,209351012,139567346,262784977,82552541,82552541,90116118,8284326263,-3586837670,90116118,90116518]⟩,⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r56,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r64,lp59cf75b8f0r65,lp59cf75b8f0r75],[3,4686605478,16058208926,7569453480,2886069775,7401052027,8029105063,418702038,788354931,247657623,518005977,518005977,14092465779,8524420309]⟩,⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r17,lp59cf75b8f0r56,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r63,lp59cf75b8f0r64,lp59cf75b8f0r65,lp59cf75b8f0r75],[1,1562201826,2313800348,6314759567,209350812,200,139567346,262784977,82552541,172668659,8029104463,172668659,-3331615870,165105282]⟩,⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r17,lp59cf75b8f0r56,lp59cf75b8f0r57,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r63,lp59cf75b8f0r64,lp59cf75b8f0r65,lp59cf75b8f0r76,lp59cf75b8f0r77],[10,15622018260,17606977233,65624167900,2093510120,1230568378,2627849770,825525410,1726686590,81529334745,2139453295,-31252347175,7016969985,82552541]⟩,⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r56,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r78,lp59cf75b8f0r63,lp59cf75b8f0r65,lp59cf75b8f0r76,lp59cf75b8f0r79],[47,73423485822,403591453442,26259375502,36098873066,2173784070,12350893919,3879969427,8115426973,31188191419,342974963616,-34475375905,145390414747,2192940596]⟩]
private theorem lp59cf75b8f0k6:FQ.allOk 13 lp59cf75b8f0c6=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c7:List FQ.C:=[⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r56,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r68,lp59cf75b8f0r80,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r81,lp59cf75b8f0r78,lp59cf75b8f0r63,lp59cf75b8f0r64,lp59cf75b8f0r82,lp59cf75b8f0r83],[1,1562201826,3248386959,95321402,114029610,262784977,139567346,82552541,172668659,2192600550,3573566120,4481076279,312236005,4601613414,2192600550]⟩,⟨[lp59cf75b8f0r54,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r84,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r81,lp59cf75b8f0r85,lp59cf75b8f0r86],[4,6248807304,32776838980,1070083425,4267419047,8906046111,9743450159,558269384,1051139908,330210164,690674636,9394977186,9022521215,9394977186]⟩]
private theorem lp59cf75b8f0k7:FQ.allOk 14 lp59cf75b8f0c7=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c8:List FQ.C:=[⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r84,lp59cf75b8f0r57,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r90,lp59cf75b8f0r21,lp59cf75b8f0r91],[2,3124403652,16388419250,4988064768,16388420290,418702024,279134692,525569954,165105082,345337318,4698825917,1337324,360464472,19486900318,4697488593]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r17,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r92,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r90,lp59cf75b8f0r21,lp59cf75b8f0r93],[1,1562201826,10688242009,209350752,260,139567346,262784977,8194209625,82552541,172668659,668662,668662,8374441601,9743449119,1748360516]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r94,lp59cf75b8f0r95,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r96,lp59cf75b8f0r91],[2,3124403652,16388419250,4988064768,58237552,360464472,279134692,690675036,15337281182,15667491346,345337318,4698825917,1337324,18045042430,4697488593]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r57,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r96,lp59cf75b8f0r97,lp59cf75b8f0r98,lp59cf75b8f0r99,lp59cf75b8f0r93],[1,1562201826,8194209625,10688242529,209351012,139567346,345337518,172668659,668662,668662,9743450159,8194210145,165105082,8374442381,1748360776]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r17,lp59cf75b8f0r57,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r100,lp59cf75b8f0r101,lp59cf75b8f0r90,lp59cf75b8f0r96,lp59cf75b8f0r98,lp59cf75b8f0r75],[2,3124403652,21376486098,418702024,279134692,690675036,345337318,1337324,1337324,1040,4697488593,16748884762,19486899278,330210164,16388420290]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r101,lp59cf75b8f0r102,lp59cf75b8f0r21],[2,3124403652,16388419250,20655556114,58237552,360464472,279134692,525569954,165105082,345337318,1337324,1337324,4697488593,15667491346,18045042430]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r101,lp59cf75b8f0r103,lp59cf75b8f0r1,lp59cf75b8f0r96,lp59cf75b8f0r98],[2,3124403652,16388419250,7775508121,8194210145,279134692,690675036,345337318,1337324,1337324,4697488593,7833745673,2787443353,-13289940262,330210164]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r56,lp59cf75b8f0r104,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r92,lp59cf75b8f0r95,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r105],[1,1562201826,3496721032,13668107185,3900674028,4668369817,4877720829,139567346,345337518,4697488593,165105082,172668659,668662,668662,6423825188]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r104,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r101,lp59cf75b8f0r106,lp59cf75b8f0r107],[2,3124403652,16388419250,18045042430,58237552,360464472,279134692,525569954,165105082,345337318,1337324,1337324,4697488593,38700598544,15667491346]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r57,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r108,lp59cf75b8f0r60,lp59cf75b8f0r61,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r100,lp59cf75b8f0r82,lp59cf75b8f0r109],[3,4686605478,51485087438,34384555715,87356328,540696708,418702038,1036012554,165105082,352900895,165105082,4706391606,2005986,26902458563,23501237019,4704385620]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r56,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r89,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r112,lp59cf75b8f0r113,lp59cf75b8f0r114],[1,1562201826,6634315436,3104573789,4264230555,1950430407,139567346,262784977,82552541,172668659,2927290422,1261575580,-1358158889,1463645211,105151991,96583309]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r56,lp59cf75b8f0r115,lp59cf75b8f0r18,lp59cf75b8f0r59,lp59cf75b8f0r94,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r89,lp59cf75b8f0r100,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r112,lp59cf75b8f0r116,lp59cf75b8f0r117],[4,6248807304,139280122960,21963304916,54623670392,558269384,2102279816,1381350072,690674636,27012282924,67331774716,27730537220,-13504804138,2642575117,21727132690,36189037998]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r56,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r89,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r112,lp59cf75b8f0r118,lp59cf75b8f0r119],[2,3124403652,13689238836,6209147578,8528461110,3900860814,279134692,525569954,165105082,345337318,6064884826,2523151160,-3031773751,3032442413,210303982,298318609]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r56,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r89,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r112,lp59cf75b8f0r120,lp59cf75b8f0r121],[2,3124403652,12848022908,6209147578,8528461110,3900860814,279134692,525569954,165105082,345337318,6064884826,2523151160,-3031773751,2927290422,210303982,508622591]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r56,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r89,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r112,lp59cf75b8f0r122,lp59cf75b8f0r123],[2,3124403652,13689238836,6209147578,8528461110,3900860814,279134692,525569954,165105082,345337318,6064884826,2523151160,-3031773751,3032442413,210303982,298318609]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r56,lp59cf75b8f0r115,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r89,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r112,lp59cf75b8f0r124],[1,1562201826,7265227382,3525181753,630911946,4053926573,2371038371,139567346,262784977,82552541,172668659,3137594404,946119607,-1568462871,1568797202,8568682]⟩]
private theorem lp59cf75b8f0k8:FQ.allOk 15 lp59cf75b8f0c8=true:=by decide +kernel
@[reducible] private noncomputable def lp59cf75b8f0c9:List FQ.C:=[⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r56,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r112,lp59cf75b8f0r125],[3,4686605478,16748883202,7569453480,4267419047,7746389345,8374442381,418702038,788354931,247657623,518005977,1577031553,7835751659,3129360053,7833745673]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r104,lp59cf75b8f0r57,lp59cf75b8f0r80,lp59cf75b8f0r94,lp59cf75b8f0r61,lp59cf75b8f0r88,lp59cf75b8f0r126,lp59cf75b8f0r111,lp59cf75b8f0r127,lp59cf75b8f0r21,lp59cf75b8f0r128,lp59cf75b8f0r129,lp59cf75b8f0r130],[6,9373210956,17574964822,2121938655,1256106072,319397799,4189432278,1036011954,1135046384,19024407992,61018665114,4828227876,56338762299,22127881392,65248597792,518006277]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r56,lp59cf75b8f0r104,lp59cf75b8f0r57,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r111,lp59cf75b8f0r131,lp59cf75b8f0r128,lp59cf75b8f0r129,lp59cf75b8f0r132,lp59cf75b8f0r133],[3,4686605478,494912341,20209945430,8131872924,628053036,788354931,247657623,518005977,23577196,14137368457,7316141179,9432102708,28272730928,12043858267,209351019]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r57,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r126,lp59cf75b8f0r111,lp59cf75b8f0r21,lp59cf75b8f0r128,lp59cf75b8f0r129,lp59cf75b8f0r134,lp59cf75b8f0r135,lp59cf75b8f0r136],[3,4686605478,26694916007,628053036,788354931,247657623,518005977,23577196,11773509913,37684388283,35254622952,9432102708,28272730928,1837252095,209351019,4457368734]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r57,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r88,lp59cf75b8f0r111,lp59cf75b8f0r21,lp59cf75b8f0r128,lp59cf75b8f0r129,lp59cf75b8f0r134,lp59cf75b8f0r137,lp59cf75b8f0r132,lp59cf75b8f0r138],[6,9373210956,18069302275,1256106072,1576709862,495315246,1036011954,47154392,28274736914,35188716165,18864205416,56545461856,15448014103,15668294312,38719998892,418702038]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r68,lp59cf75b8f0r80,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r88,lp59cf75b8f0r111,lp59cf75b8f0r127,lp59cf75b8f0r21,lp59cf75b8f0r128,lp59cf75b8f0r129,lp59cf75b8f0r139,lp59cf75b8f0r6,lp59cf75b8f0r1],[6,9373210956,34459225884,1576709862,4052578,495315246,1036011954,39049236,-3126692958,15684504624,66794215934,18839889948,56480620608,416675749,1256106072,13995943290]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r104,lp59cf75b8f0r57,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r61,lp59cf75b8f0r88,lp59cf75b8f0r100,lp59cf75b8f0r126,lp59cf75b8f0r111,lp59cf75b8f0r127,lp59cf75b8f0r21,lp59cf75b8f0r128,lp59cf75b8f0r129,lp59cf75b8f0r140],[1,1562201826,5029316564,209351012,262784977,82552541,172668659,473083552,3091332925,3241711954,10595641251,1230568378,1622800670,4539707696,13146039536,139567346]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r126,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r21,lp59cf75b8f0r141,lp59cf75b8f0r142],[3,18317011742,2865067860,6969222102,2892889518,418702038,788354931,247657623,518005977,3132296876,3913424323,2352192810,9388080159,8250021165,-1566148438,-4686605478]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r143,lp59cf75b8f0r88,lp59cf75b8f0r126,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r21,lp59cf75b8f0r144],[3,18317011742,2865067860,6969222102,2892889518,418702038,788354931,247657623,518005977,4686605478,11839836,3913424323,2352192810,9388080159,8250021165,-1566148438]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r69,lp59cf75b8f0r60,lp59cf75b8f0r143,lp59cf75b8f0r88,lp59cf75b8f0r126,lp59cf75b8f0r110,lp59cf75b8f0r111,lp59cf75b8f0r21,lp59cf75b8f0r145],[3,18317011742,2865067860,6969222102,2892889518,418702038,788354931,247657623,518005977,3120457040,3144136712,3913424323,2352192810,9388080159,8250021165,1566148438]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r60,lp59cf75b8f0r88,lp59cf75b8f0r89,lp59cf75b8f0r111,lp59cf75b8f0r96,lp59cf75b8f0r146,lp59cf75b8f0r98,lp59cf75b8f0r112],[5,7811009130,40971048125,4782010127,15521897466,16568652526,697836730,1726687590,863343295,17137364,15670834656,-7833745673,-17557359309,-7833745673,825525410,7826848646]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r55,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r57,lp59cf75b8f0r68,lp59cf75b8f0r61,lp59cf75b8f0r88,lp59cf75b8f0r111,lp59cf75b8f0r131,lp59cf75b8f0r96,lp59cf75b8f0r146,lp59cf75b8f0r98,lp59cf75b8f0r128,lp59cf75b8f0r129,lp59cf75b8f0r133],[3,4686605478,24582628875,3911985343,628053036,1036012554,518005977,23577196,14137368457,19359999446,-48209647307,11525852290,495315246,9432102708,28272730928,209351019]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r61,lp59cf75b8f0r88,lp59cf75b8f0r111,lp59cf75b8f0r131,lp59cf75b8f0r96,lp59cf75b8f0r146,lp59cf75b8f0r98,lp59cf75b8f0r141,lp59cf75b8f0r142],[3,24582628875,9130684993,4617029292,5245082328,418702038,1036012554,518005977,3132296876,1561231513,7826848646,-23057373419,1043225536,495315246,-1566148438,-4686605478]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r61,lp59cf75b8f0r143,lp59cf75b8f0r88,lp59cf75b8f0r111,lp59cf75b8f0r131,lp59cf75b8f0r96,lp59cf75b8f0r146,lp59cf75b8f0r98,lp59cf75b8f0r144],[3,24582628875,9130684993,4617029292,5245082328,418702038,1036012554,518005977,4686605478,11839836,1561231513,7826848646,-23057373419,1043225536,495315246,-1566148438]⟩,⟨[lp59cf75b8f0r87,lp59cf75b8f0r74,lp59cf75b8f0r17,lp59cf75b8f0r18,lp59cf75b8f0r58,lp59cf75b8f0r59,lp59cf75b8f0r68,lp59cf75b8f0r60,lp59cf75b8f0r143,lp59cf75b8f0r88,lp59cf75b8f0r111,lp59cf75b8f0r131,lp59cf75b8f0r96,lp59cf75b8f0r146,lp59cf75b8f0r98,lp59cf75b8f0r145],[3,24582628875,9130684993,4617029292,5245082328,418702038,1036012554,518005977,3120457040,3144136712,1561231513,7826848646,-23057373419,1561231513,495315246,1566148438]⟩]
private theorem lp59cf75b8f0k9:FQ.allOk 15 lp59cf75b8f0c9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x233p0r15 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos yn ay ezr erz az d0x0 d1x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 1 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 ut yn erz kz d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 2 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut yn ay erz d0x0 d1x1 d2x0
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp59cf75b8f0k3 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay az d0x0 d2x0
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp59cf75b8f0k3 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d2x0
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp59cf75b8f0k3 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 5 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d1x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp59cf75b8f0k6 6 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp59cf75b8f0k7 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor ut ay hmin ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp59cf75b8f0k7 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hmin kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.pay.pos h.pay.pole.1 ut yn hmin hg d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 re ut yn hmin hg d1x0 d2x0 d3x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un uk yn hmin hg d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 yn hmin hg d2x0 d2x2 d2x5 d3x0 d4x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f3 lp59cf75b8f0k1 0 h.q.he.2 d2x3 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 4 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 yn hmin hg ie d0x0 d1x0 d2x0 d2x5 d4x0
   ·rcases step53 i (0) with d2x0|d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact False.elim (FQ.f5 lp59cf75b8f0k3 1 h.q.hv.1 h.b0 h.so d1x0 d2x0 d3x0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut yn hmin hg d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 6 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 yn hmin hg d0x0 d1x0 d2x0 d4x0 d4x5
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 re uk yn hmin hg d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut yn hmin hg d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 av yn ay hmin hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hrp (by decide) (-206) with d2x0|d2x0
    ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
     ·exact False.elim (FQ.f10 lp59cf75b8f0k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0 d3x0)
     ·rcases splitMultiple53 htri (by decide) (411) with d4x0|d4x0
      ·exact False.elim (FQ.f10 lp59cf75b8f0k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d3x0 d4x0)
      ·rcases splitMultiple53 hgap (by decide) (207) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg la high.eq d1x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (129) with d6x0|d6x0
        ·exact False.elim (FQ.f10 lp59cf75b8f0k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so high.eq d1x0 d4x0 d5x0 d6x0)
        ·rcases splitMultiple53 hgre (by decide) (-414) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (312) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 11 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.pay.pos un ut yn hg ie la high.eq d1x0 d6x0 d8x0
          ·rcases splitMultiple53 hgap (by decide) (209) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg la high.eq d1x0 d8x0 d9x0
           ·rcases splitMultiple53 h.hd (by decide) (130) with d10x0|d10x0
            ·exact False.elim (FQ.f6 lp59cf75b8f0k4 0 h.q.he.2 d1x0 d8x0 d9x0 d10x0)
            ·rcases splitMultiple53 hgap (by decide) (210) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg la high.eq d1x0 d10x0 d11x0
             ·rcases splitMultiple53 hkpe (by decide) (315) with d12x0|d12x0
              ·exact False.elim (FQ.f10 lp59cf75b8f0k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d11x0 d12x0)
              ·rcases splitMultiple53 hgap (by decide) (211) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg la high.eq d1x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k8 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg la high.eq d1x0 d13x0
         ·exact False.elim (FQ.f10 lp59cf75b8f0k5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d6x0 d7x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hmin hg d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exact False.elim (FQ.f1 lp59cf75b8f0k0 0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un ay hmin lm high.eq high.w5 d0x0 d1x0 d2x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut yn hmin high.eq high.w2 d1x0 d2x0 d3x2 d3x3
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lp59cf75b8f0k0 1 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn hmin lm high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 4 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay hmin high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2 d4x3
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 5 ζ h.q.hc h.q.he.2 h.pay.pole.1 h.pay.floor ut ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0
        ·exact False.elim (FQ.f3 lp59cf75b8f0k1 1 h.q.he.2 d0x0 d3x1 d6x0)
       ·exact False.elim (FQ.f4 lp59cf75b8f0k2 0 h.q.he.2 h.bi d0x0 d3x1 d5x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 6 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 6 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hmin lm la high.eq d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut yn cm hmin lm la high.eq d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut yn cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn hmin hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact False.elim (FQ.f1 lp59cf75b8f0k0 1 d0x4 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ay hmin high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0 d3x3
     ·exact False.elim (FQ.f6 lp59cf75b8f0k4 1 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d3x2)
     ·exact False.elim (FQ.f6 lp59cf75b8f0k4 2 ie high.w2 d0x0 d0x1 d3x1)
     ·exact False.elim (FQ.f6 lp59cf75b8f0k4 2 ie high.w2 d0x0 d0x1 d3x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ay hmin high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ay cm hmin high.eq high.w2 d0x0 d0x1 d0x5 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp59cf75b8f0k9 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn cm hmin high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x233p0r15

section ProofsLocalPay71PriceProofE6463x88y0r5
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpf2f92bc93fr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpf2f92bc93fr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpf2f92bc93fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpf2f92bc93fr3:FQ.R:=.le (.v 1) (.k 205)
private noncomputable def lpf2f92bc93fr4:FQ.R:=.le (.mul (2) (.add (.k 102) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lpf2f92bc93fr5:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpf2f92bc93fr6:FQ.R:=.le (.add (.k 205) (.k 1)) (.v 1)
private noncomputable def lpf2f92bc93fr7:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 102))
private noncomputable def lpf2f92bc93fr8:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpf2f92bc93fr9:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpf2f92bc93fr10:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpf2f92bc93fr11:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpf2f92bc93fr12:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpf2f92bc93fr13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lpf2f92bc93fr14:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def lpf2f92bc93fr15:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 4))
private noncomputable def lpf2f92bc93fr16:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 5)) (.v 0)) (.k 0)
private noncomputable def lpf2f92bc93fr17:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpf2f92bc93fr18:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 86))
private noncomputable def lpf2f92bc93fr19:FQ.R:=.le (.v 3) (.k 343)
private noncomputable def lpf2f92bc93fr20:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lpf2f92bc93fr21:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def lpf2f92bc93fr22:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lpf2f92bc93fr23:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lpf2f92bc93fr24:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpf2f92bc93fr25:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpf2f92bc93fr26:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpf2f92bc93fr27:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lpf2f92bc93fr28:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpf2f92bc93fr29:FQ.R:=.le (.mul (2) (.add (.k 86) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lpf2f92bc93fr30:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpf2f92bc93fr31:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpf2f92bc93fr32:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpf2f92bc93fr33:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 1)) (.v 5)))
private noncomputable def lpf2f92bc93fr34:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lpf2f92bc93fr35:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lpf2f92bc93fr36:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpf2f92bc93fr37:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpf2f92bc93fr38:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpf2f92bc93fr39:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpf2f92bc93fr40:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpf2f92bc93fr41:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpf2f92bc93fr42:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpf2f92bc93fr43:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (256) (.k 2))
private noncomputable def lpf2f92bc93fr44:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 101))
private noncomputable def lpf2f92bc93fr45:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 3)))
private noncomputable def lpf2f92bc93fr46:FQ.R:=.le (.add (.v 4) (.v 1)) (.v 0)
private noncomputable def lpf2f92bc93fr47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpf2f92bc93fr48:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lpf2f92bc93fr49:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpf2f92bc93fr50:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 5))) (.v 2)) (.v 0))) (.mul (35) (.v 0))) (.k 25)) (.mul (21) (.v 4))) (.v 9)
private noncomputable def lpf2f92bc93fr51:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 1))
private noncomputable def lpf2f92bc93fr52:FQ.R:=.le (.v 9) (.k 1666)
private noncomputable def lpf2f92bc93fr53:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 8)
private noncomputable def lpf2f92bc93fr54:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7133957697) (.sub (.v 0) (.v 1))) (.mul (5566291351) (.v 1))) (.mul (-5355747953) (.v 2))) (.mul (2519177770) (.v 3))) (.mul (1863849177) (.sub (.v 4) (.v 5)))) (.mul (-642340097) (.v 6))) (.mul (-2506189075) (.sub (.v 7) (.v 5)))) (.mul (629351603) (.v 8))) (.mul (120) (.v 6))) (.mul (200) (.v 9))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lpf2f92bc93fr55:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpf2f92bc93fr56:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpf2f92bc93fr57:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf2f92bc93fr58:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpf2f92bc93fr59:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lpf2f92bc93fr60:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpf2f92bc93fr61:FQ.R:=.le (.k 256) (.v 10)
private noncomputable def lpf2f92bc93fr62:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpf2f92bc93fr63:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpf2f92bc93fr64:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpf2f92bc93fr65:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpf2f92bc93fr66:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpf2f92bc93fr67:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lpf2f92bc93fr68:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpf2f92bc93fr69:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lpf2f92bc93fr70:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpf2f92bc93fr71:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lpf2f92bc93fr72:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf2f92bc93fr73:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpf2f92bc93fr74:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lpf2f92bc93fr75:FQ.R:=.le (.sub (.v 10) (.k 256)) (.v 8)
private noncomputable def lpf2f92bc93fr76:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpf2f92bc93fr77:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.k 2))
private noncomputable def lpf2f92bc93fr78:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpf2f92bc93fr79:FQ.R:=.le (.mul (2) (.add (.k 101) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf2f92bc93fr80:FQ.R:=.le (.add (.k 205) (.k 1)) (.v 4)
private noncomputable def lpf2f92bc93fr81:FQ.R:=.le (.mul (2) (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf2f92bc93fr82:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpf2f92bc93fr83:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpf2f92bc93fr84:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf2f92bc93fr85:FQ.R:=.eq (.v 10) (.k 256)
private noncomputable def lpf2f92bc93fr86:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lpf2f92bc93fr87:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpf2f92bc93fr88:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpf2f92bc93fr89:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpf2f92bc93fr90:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 86))
private noncomputable def lpf2f92bc93fr91:FQ.R:=.le (.add (.k 343) (.k 1)) (.v 7)
private noncomputable def lpf2f92bc93fr92:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpf2f92bc93fr93:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 11)) (.v 0))
private noncomputable def lpf2f92bc93fr94:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 11)) (.v 4))
private noncomputable def lpf2f92bc93fr95:FQ.R:=.le (.v 4) (.k 205)
private noncomputable def lpf2f92bc93fr96:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 102))
private noncomputable def lpf2f92bc93fr97:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 4))) (.v 0))
private noncomputable def lpf2f92bc93fr98:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 5))
private noncomputable def lpf2f92bc93fr99:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 5)) (.v 7)))
private noncomputable def lpf2f92bc93fr100:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 10))) (.mul (4) (.k 0))
private noncomputable def lpf2f92bc93fr101:FQ.R:=.le (.v 11) (.k 1665)
private noncomputable def lpf2f92bc93fr102:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 2)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 10))) (.mul (48) (.v 4))) (.k 28)) (.v 11)
private noncomputable def lpf2f92bc93fr103:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 11) (.v 0))) (.v 6))
private noncomputable def lpf2f92bc93fr104:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 11))
private noncomputable def lpf2f92bc93fr105:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 11))
private noncomputable def lpf2f92bc93fr106:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpf2f92bc93fr107:FQ.R:=.eq (.v 11) (.k 1)
private noncomputable def lpf2f92bc93fr108:FQ.R:=.le (.v 11) (.k 1)
private noncomputable def lpf2f92bc93fr109:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def lpf2f92bc93fr110:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpf2f92bc93fr111:FQ.R:=.eq (.v 10) (.mul (2) (.k 256))
private noncomputable def lpf2f92bc93fr112:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lpf2f92bc93fr113:FQ.R:=.eq (.v 10) (.mul (3) (.k 256))
private noncomputable def lpf2f92bc93fr114:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def lpf2f92bc93fr115:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpf2f92bc93fr116:FQ.R:=.le (.v 11) (.add (.k 1) (.sub (.v 11) (.v 12)))
private noncomputable def lpf2f92bc93fr117:FQ.R:=.le (.sub (.v 11) (.v 12)) (.mul (2) (.k 1))
private noncomputable def lpf2f92bc93fr118:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpf2f92bc93fr119:FQ.R:=.le (.sub (.v 11) (.v 12)) (.v 11)
private noncomputable def lpf2f92bc93fr120:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 11) (.v 12))
private noncomputable def lpf2f92bc93fr121:FQ.R:=.le (.v 7) (.k 343)
private noncomputable def lpf2f92bc93fr122:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 13)
private noncomputable def lpf2f92bc93fr123:FQ.R:=.le (.v 13) (.k 1647)
@[reducible] private noncomputable def lpf2f92bc93fc0:List FQ.C:=[⟨[lpf2f92bc93fr0,lpf2f92bc93fr1],[1,1]⟩,⟨[lpf2f92bc93fr1,lpf2f92bc93fr0],[1,1]⟩]
private theorem lpf2f92bc93fk0:FQ.allOk 1 lpf2f92bc93fc0=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc1:List FQ.C:=[⟨[lpf2f92bc93fr2,lpf2f92bc93fr3,lpf2f92bc93fr4],[1,1,1]⟩,⟨[lpf2f92bc93fr5,lpf2f92bc93fr6,lpf2f92bc93fr7],[1,1,1]⟩]
private theorem lpf2f92bc93fk1:FQ.allOk 2 lpf2f92bc93fc1=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc2:List FQ.C:=[⟨[lpf2f92bc93fr5,lpf2f92bc93fr8,lpf2f92bc93fr9,lpf2f92bc93fr10,lpf2f92bc93fr11,lpf2f92bc93fr12],[2,1,1,1,-3,1]⟩,⟨[lpf2f92bc93fr13,lpf2f92bc93fr14,lpf2f92bc93fr15,lpf2f92bc93fr16,lpf2f92bc93fr17,lpf2f92bc93fr18,lpf2f92bc93fr19],[2,6,-3,1,2,1,4]⟩,⟨[lpf2f92bc93fr20,lpf2f92bc93fr21,lpf2f92bc93fr22,lpf2f92bc93fr23,lpf2f92bc93fr12],[1,1,1,-5,1]⟩]
private theorem lpf2f92bc93fk2:FQ.allOk 6 lpf2f92bc93fc2=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc3:List FQ.C:=[⟨[lpf2f92bc93fr2,lpf2f92bc93fr24,lpf2f92bc93fr25,lpf2f92bc93fr26,lpf2f92bc93fr27,lpf2f92bc93fr28,lpf2f92bc93fr29,lpf2f92bc93fr30],[10,4,6,2,5,8,2,10]⟩]
private theorem lpf2f92bc93fk3:FQ.allOk 7 lpf2f92bc93fc3=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc4:List FQ.C:=[⟨[lpf2f92bc93fr5,lpf2f92bc93fr31,lpf2f92bc93fr32,lpf2f92bc93fr33,lpf2f92bc93fr34,lpf2f92bc93fr35,lpf2f92bc93fr36,lpf2f92bc93fr30],[7,2,6,3,4,3,3,6]⟩]
private theorem lpf2f92bc93fk4:FQ.allOk 8 lpf2f92bc93fc4=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc5:List FQ.C:=[⟨[lpf2f92bc93fr5,lpf2f92bc93fr8,lpf2f92bc93fr37,lpf2f92bc93fr38,lpf2f92bc93fr39,lpf2f92bc93fr40,lpf2f92bc93fr41,lpf2f92bc93fr42,lpf2f92bc93fr43,lpf2f92bc93fr44],[5,7,3,3,1,1,6,-3,1,5]⟩]
private theorem lpf2f92bc93fk5:FQ.allOk 9 lpf2f92bc93fc5=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc6:List FQ.C:=[⟨[lpf2f92bc93fr2,lpf2f92bc93fr8,lpf2f92bc93fr45,lpf2f92bc93fr46,lpf2f92bc93fr47,lpf2f92bc93fr48,lpf2f92bc93fr49,lpf2f92bc93fr50,lpf2f92bc93fr51,lpf2f92bc93fr52,lpf2f92bc93fr53],[111,289,35,289,80,20,240,9,35,9,360]⟩]
private theorem lpf2f92bc93fk6:FQ.allOk 10 lpf2f92bc93fc6=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc7:List FQ.C:=[⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr2,lpf2f92bc93fr56,lpf2f92bc93fr39,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr60,lpf2f92bc93fr61,lpf2f92bc93fr62,lpf2f92bc93fr63],[1,629351603,850095953,914917431,282986471,1567666346,1284680275,200,642339977,200,938522729,616154922]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr64,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr61,lpf2f92bc93fr62,lpf2f92bc93fr66,lpf2f92bc93fr67],[1,629351603,642339977,2417762378,925326448,642339898,642340298,200,200,1863849177,2786388361,1234497974]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr64,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr61,lpf2f92bc93fr69,lpf2f92bc93fr70,lpf2f92bc93fr71,lpf2f92bc93fr72],[1,629351603,642339977,5566291351,1567666346,200,642339898,200,2493200380,5355747953,1863849177,2506189075]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr64,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr73,lpf2f92bc93fr61,lpf2f92bc93fr62,lpf2f92bc93fr74],[1,629351603,642339977,2417762378,925326448,642339898,3428728659,200,2786388361,200,1863849177,1234497974]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr56,lpf2f92bc93fr8,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr75,lpf2f92bc93fr61,lpf2f92bc93fr76,lpf2f92bc93fr77,lpf2f92bc93fr78,lpf2f92bc93fr79],[3,5205550741,322367807,5025366845,1927020894,600,1888054809,1888055409,1171327220,1246600190,7497099776,3098347151]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr2,lpf2f92bc93fr56,lpf2f92bc93fr8,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr75,lpf2f92bc93fr61,lpf2f92bc93fr77,lpf2f92bc93fr80,lpf2f92bc93fr81],[3,6325772556,4034223521,322367807,5025366845,1927020894,600,1888054809,1888055409,1246600190,1171327220,1927019931]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr82,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr83,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr86,lpf2f92bc93fr66,lpf2f92bc93fr87,lpf2f92bc93fr88],[2,1258703206,1284679638,4709183722,3135332692,1284679796,705510415,5138718784,642340298,10711495906,642339898,3627334710]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr65,lpf2f92bc93fr58,lpf2f92bc93fr76,lpf2f92bc93fr83,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr89,lpf2f92bc93fr90,lpf2f92bc93fr91],[7,4405461221,10973664422,4496382086,7570852148,9306978321,8817122195,37227911884,29919383523,1400,6546724655,11357323690]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr82,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr58,lpf2f92bc93fr83,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr89,lpf2f92bc93fr88],[2,1258703206,1284679638,4709183722,3135332692,1284680596,1284679796,705510415,5138718784,10711495906,400,3627334710]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr83,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr92,lpf2f92bc93fr66,lpf2f92bc93fr88],[2,1258703206,5565636814,3135332692,400,1284679796,1284679796,705510415,5138718784,428226546,11139722452,3627334710]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr76,lpf2f92bc93fr83,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr90,lpf2f92bc93fr91],[7,4405461221,10973664422,1400,4496379286,7570852148,9306978321,8817122195,37227911884,29919383523,6546724655,11357323690]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr82,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr83,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr88],[2,1258703206,1284679638,4709183722,3135332692,400,1284679796,1284679796,705510415,5138718784,10711495906,3627334710]⟩]
private theorem lpf2f92bc93fk7:FQ.allOk 11 lpf2f92bc93fc7=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc8:List FQ.C:=[⟨[lpf2f92bc93fr54,lpf2f92bc93fr56,lpf2f92bc93fr8,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr75,lpf2f92bc93fr61,lpf2f92bc93fr93,lpf2f92bc93fr94,lpf2f92bc93fr77,lpf2f92bc93fr95,lpf2f92bc93fr96,lpf2f92bc93fr1],[2,9389971474,6915400998,1284680596,400,1258703206,11309437296,5025366845,-5025366845,2506189075,2569359750,3740686891,5833551986]⟩,⟨[lpf2f92bc93fr2,lpf2f92bc93fr8,lpf2f92bc93fr45,lpf2f92bc93fr46,lpf2f92bc93fr97,lpf2f92bc93fr98,lpf2f92bc93fr99,lpf2f92bc93fr49,lpf2f92bc93fr86,lpf2f92bc93fr100,lpf2f92bc93fr51,lpf2f92bc93fr101,lpf2f92bc93fr102],[59,6,15,6,50,180,60,160,3,15,15,3,3]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr104,lpf2f92bc93fr105,lpf2f92bc93fr66],[3,1888054809,5401244522,4702999038,600,1927019694,3740687049,13149080841,3778766655,11335412886,1889235502,37784192,16029459667]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr64,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr94,lpf2f92bc93fr106,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr70,lpf2f92bc93fr107],[1,629351603,642339977,2430160087,1567666346,200,642339898,1889235581,3136131264,1259588885,3778470962,-7188777103,1889235581]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr92,lpf2f92bc93fr66,lpf2f92bc93fr108],[3,1888054809,4437734675,4702999038,600,1927019694,4704196896,15076100535,3778766655,11335412886,925725655,16992969514,963509847]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr92,lpf2f92bc93fr66,lpf2f92bc93fr109,lpf2f92bc93fr105],[3,1888054809,9141931571,4702999038,600,1927019694,5667706743,3778766655,11335412886,5629922551,12288772618,3740687049,9408393792]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr2,lpf2f92bc93fr110,lpf2f92bc93fr65,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr103,lpf2f92bc93fr93,lpf2f92bc93fr94,lpf2f92bc93fr106,lpf2f92bc93fr111,lpf2f92bc93fr112],[24,36757510779,2528271386,3467319845,26303594021,15416167152,4800,11489620229,3926539219,28014050082,1904354478,-5034824024,-15104438472]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr2,lpf2f92bc93fr110,lpf2f92bc93fr65,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr103,lpf2f92bc93fr93,lpf2f92bc93fr94,lpf2f92bc93fr106,lpf2f92bc93fr113,lpf2f92bc93fr114],[24,36757510779,2528271386,3467319845,26303594021,15416167152,4800,11489620229,3926539219,28014050082,1904354478,-11200,5034812824]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr2,lpf2f92bc93fr56,lpf2f92bc93fr65,lpf2f92bc93fr57,lpf2f92bc93fr58,lpf2f92bc93fr59,lpf2f92bc93fr75,lpf2f92bc93fr103,lpf2f92bc93fr93,lpf2f92bc93fr94,lpf2f92bc93fr106,lpf2f92bc93fr115],[3,4752705809,1264135693,275398019,3129932291,1927020894,600,1258701806,1278185567,648834364,3185722337,554078233,629353003]⟩]
private theorem lpf2f92bc93fk8:FQ.allOk 12 lpf2f92bc93fc8=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc9:List FQ.C:=[⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr65,lpf2f92bc93fr116,lpf2f92bc93fr76,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr86,lpf2f92bc93fr66,lpf2f92bc93fr87,lpf2f92bc93fr117,lpf2f92bc93fr118],[2,1258703206,3135332692,642339898,3639271420,4923951374,15414194020,5200907935,11132582144,642340298,7072224486,642339898,642339898,5363460330]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr82,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr116,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr85,lpf2f92bc93fr86,lpf2f92bc93fr66,lpf2f92bc93fr87,lpf2f92bc93fr117,lpf2f92bc93fr88],[3,1888054809,257999195,10143816675,4702999038,963509847,2185019126,7518567225,6297057346,963510447,16067243859,963509847,963509847,7557533310]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr65,lpf2f92bc93fr119,lpf2f92bc93fr76,lpf2f92bc93fr103,lpf2f92bc93fr83,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr86,lpf2f92bc93fr66,lpf2f92bc93fr87,lpf2f92bc93fr120,lpf2f92bc93fr90],[4,2517406412,6270665384,3407197107,1243499083,1135732369,4020293476,5038355540,11538243628,1284680596,20179492729,1284679796,3407197107,5363460330]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr65,lpf2f92bc93fr58,lpf2f92bc93fr116,lpf2f92bc93fr76,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr89,lpf2f92bc93fr117,lpf2f92bc93fr118],[2,1258703206,3135332692,1284680596,642339898,3639271420,4923951374,15414194020,5200907935,11132582144,7072224486,400,642339898,5363460330]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr82,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr58,lpf2f92bc93fr116,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr89,lpf2f92bc93fr117,lpf2f92bc93fr88],[3,1888054809,257999195,10143816675,4702999038,1927020894,963509847,2185019126,7518567225,6297057346,16067243859,600,963509847,7557533310]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr64,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr58,lpf2f92bc93fr119,lpf2f92bc93fr61,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr66,lpf2f92bc93fr89,lpf2f92bc93fr120,lpf2f92bc93fr121],[1,629351603,642339977,5566291351,1567666346,642340298,4383026947,8766054094,-4383026947,1259588885,5355747953,200,4383026947,9408393792]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr116,lpf2f92bc93fr76,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr117,lpf2f92bc93fr118],[2,1258703206,3135332692,400,1284679796,642339898,3639271420,4923951374,15414194020,5200907935,11132582144,7072224486,642339898,5363460330]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr82,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr68,lpf2f92bc93fr58,lpf2f92bc93fr116,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr117,lpf2f92bc93fr88],[3,1888054809,257999195,10143816675,4702999038,600,1927019694,963509847,2185019126,7518567225,6297057346,16067243859,963509847,7557533310]⟩]
private theorem lpf2f92bc93fk9:FQ.allOk 13 lpf2f92bc93fc9=true:=by decide +kernel
@[reducible] private noncomputable def lpf2f92bc93fc10:List FQ.C:=[⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr65,lpf2f92bc93fr58,lpf2f92bc93fr116,lpf2f92bc93fr76,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr84,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr122,lpf2f92bc93fr117,lpf2f92bc93fr123,lpf2f92bc93fr118],[1,629351603,1567666346,642340398,321170199,1819637285,2461977012,7707101485,2600455705,5566294722,3536110668,50,321170199,50,2681731640]⟩,⟨[lpf2f92bc93fr54,lpf2f92bc93fr55,lpf2f92bc93fr82,lpf2f92bc93fr2,lpf2f92bc93fr65,lpf2f92bc93fr58,lpf2f92bc93fr116,lpf2f92bc93fr103,lpf2f92bc93fr94,lpf2f92bc93fr85,lpf2f92bc93fr66,lpf2f92bc93fr122,lpf2f92bc93fr117,lpf2f92bc93fr123,lpf2f92bc93fr88],[3,1888054809,258000445,10143822375,4702999038,1927021194,963510597,2185019626,7518570225,6297061346,16067243859,150,963510597,150,7557539310]⟩]
private theorem lpf2f92bc93fk10:FQ.allOk 14 lpf2f92bc93fc10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x88y0r5:EvenRules53 256 ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hr h.so un ut ue hg hw d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut hg hw d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d1x0 d1x2 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv hg hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 r (205) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 0 ζ h.q.hv.1 h.b0 un ut cm hg la high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (101) with d4x0|d4x0
      ·exact False.elim (FQ.f9 lpf2f92bc93fk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 4 ζ h.q.hv.1 h.b0 h.so un ut cm hg ie d0x0 d3x0 d4x0
    ·exact False.elim (FQ.f2 lpf2f92bc93fk1 0 h.q.he.1 d1x0 d2x0)
   ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
    ·exact False.elim (FQ.f2 lpf2f92bc93fk1 1 h.q.he.2 d1x0 d2x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 5 ζ h.q.hi h.q.hv.1 h.b0 h.so un ut cm hg d0x0 d1x0 d2x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 p (1665) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 lpf2f92bc93fk0 0 d2x0 d7x0)
         ·exact False.elim (FQ.f12 lpf2f92bc93fk8 1 h.q.he.1 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0 d7x1)
        ·rcases step53 k (213) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 0 ζ h.q.hc h.bi ay ie lm high.eq d0x0 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay lm high.eq d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
       ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 2 ζ h.q.hc h.bi ya ie lm high.w5 d0x0 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 k (213) with d7x0|d7x0
         ·exact False.elim (FQ.f7 lpf2f92bc93fk3 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi high.w5 d0x0 d1x0 d2x0 d3x0 d4x0 d7x0
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lpf2f92bc93fk0 0 d2x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 p (1647) with d7x0|d7x0
         ·rcases step53 k (213) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf2f92bc93fk10 0 ζ h.q.hc h.bi un ay ie lm high.eq d0x0 d1x0 d3x0 d5x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf2f92bc93fk10 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay lm high.eq d1x0 d3x0 d5x1 d6x0 d7x0 d8x0
         ·rcases step53 k (213) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 3 ζ h.q.hc h.bi un ay ie lm high.eq d0x0 d1x0 d3x0 d4x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay lm high.eq d1x0 d3x0 d4x0 d6x0 d8x0
        ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
         ·rcases step53 w (343) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ya hg high.eq d0x0 d3x0 d4x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 7 ζ h.q.hc h.bi un ie high.w5 d0x0 d1x0 d3x0 d4x0 d7x0 d8x0
         ·rcases step53 k (213) with d8x0|d8x0
          ·exact False.elim (FQ.f7 lpf2f92bc93fk3 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi un high.w5 d0x0 d1x0 d3x0 d4x0 d8x0
     ·exact False.elim (FQ.f1 lpf2f92bc93fk0 0 d2x0 d3x4)
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un lm high.eq d0x0 d1x0 d2x1 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.eq high.w2 d0x0 d1x0 d3x0 d3x1
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lpf2f92bc93fk0 1 d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un lm high.eq d0x0 d1x0 d2x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x1 d3x0 d4x1 d4x2
      ·rcases step53 k (213) with d5x0|d5x0
       ·exact False.elim (FQ.f8 lpf2f92bc93fk4 0 h.q.he.2 lm high.eq d0x0 d1x0 d2x1 d3x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x1 d3x0 d5x0
     ·exact False.elim (FQ.f6 lpf2f92bc93fk2 0 h.q.he.2 h.q.hi high.w2 d2x2 d3x0 d3x1)
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (1666) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 6 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f10 lpf2f92bc93fk6 0 h.q.he.1 h.q.hv.1 ay ie high.eq high.w5 d1x0 d2x3 d4x0 d5x0 d6x0)
       ·rcases step53 k (213) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 6 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d1x0 d3x0 d4x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·rcases step53 w (343) with d6x0|d6x0
        ·exact False.elim (FQ.f6 lpf2f92bc93fk2 1 ya hg high.eq d2x1 d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 10 ζ h.q.hc h.bi h.pay.pole.1 un ie high.w5 d0x0 d1x0 d3x0 d5x0 d6x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·exact False.elim (FQ.f7 lpf2f92bc93fk3 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d3x0 d6x0
     ·exact False.elim (FQ.f6 lpf2f92bc93fk2 2 ie high.w2 d2x1 d3x0 d3x1)
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (1666) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 6 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f10 lpf2f92bc93fk6 0 h.q.he.1 h.q.hv.1 ay ie high.eq high.w5 d1x0 d2x3 d4x0 d5x0 d6x0)
       ·rcases step53 k (213) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 6 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf2f92bc93fk9 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d1x0 d3x0 d4x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (86) with d5x0|d5x0
       ·rcases step53 w (343) with d6x0|d6x0
        ·exact False.elim (FQ.f6 lpf2f92bc93fk2 1 ya hg high.eq d2x1 d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 10 ζ h.q.hc h.bi h.pay.pole.1 un ie high.w5 d0x0 d1x0 d3x0 d5x0 d6x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·exact False.elim (FQ.f7 lpf2f92bc93fk3 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf2f92bc93fk7 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d3x0 d6x0
     ·exact False.elim (FQ.f6 lpf2f92bc93fk2 2 ie high.w2 d2x1 d3x0 d3x1)
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 6 ζ h.q.hi h.q.ha h.bi h.so un ut lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 7 ζ h.q.hi h.q.ha h.bi h.so un ut lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf2f92bc93fk8 8 ζ h.q.hi h.q.hv.1 h.bi h.so un ut cm lm la high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x88y0r5
