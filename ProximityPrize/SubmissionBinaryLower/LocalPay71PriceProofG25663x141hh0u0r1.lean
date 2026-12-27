import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofG25663x141hh0u0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpcd361dbae6r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpcd361dbae6r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpcd361dbae6r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpcd361dbae6r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpcd361dbae6r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpcd361dbae6r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpcd361dbae6r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lpcd361dbae6r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lpcd361dbae6r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpcd361dbae6r10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lpcd361dbae6r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpcd361dbae6r12:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcd361dbae6r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpcd361dbae6r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpcd361dbae6r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpcd361dbae6r16:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpcd361dbae6r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lpcd361dbae6r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lpcd361dbae6r19:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpcd361dbae6r20:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lpcd361dbae6r21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r22:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lpcd361dbae6r23:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 4)
private noncomputable def lpcd361dbae6r24:FQ.R:=.le (.v 3) (.k 232)
private noncomputable def lpcd361dbae6r25:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpcd361dbae6r26:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lpcd361dbae6r27:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lpcd361dbae6r28:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpcd361dbae6r29:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lpcd361dbae6r30:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpcd361dbae6r31:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpcd361dbae6r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r33:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpcd361dbae6r34:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpcd361dbae6r35:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpcd361dbae6r36:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpcd361dbae6r37:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpcd361dbae6r38:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpcd361dbae6r39:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpcd361dbae6r40:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpcd361dbae6r41:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpcd361dbae6r42:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpcd361dbae6r43:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpcd361dbae6r44:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpcd361dbae6r45:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcd361dbae6r46:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpcd361dbae6r47:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpcd361dbae6r48:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lpcd361dbae6r49:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpcd361dbae6r50:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lpcd361dbae6r51:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpcd361dbae6r52:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpcd361dbae6r53:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpcd361dbae6r54:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpcd361dbae6r55:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpcd361dbae6r56:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpcd361dbae6r57:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpcd361dbae6r58:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpcd361dbae6r59:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpcd361dbae6r60:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lpcd361dbae6r61:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcd361dbae6r62:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpcd361dbae6r63:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpcd361dbae6r64:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpcd361dbae6r65:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpcd361dbae6r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lpcd361dbae6r67:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpcd361dbae6r68:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcd361dbae6r69:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpcd361dbae6r70:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpcd361dbae6r71:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpcd361dbae6r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpcd361dbae6r73:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpcd361dbae6r74:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpcd361dbae6r75:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpcd361dbae6r76:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpcd361dbae6r77:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpcd361dbae6r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpcd361dbae6r79:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpcd361dbae6r80:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpcd361dbae6r81:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpcd361dbae6r82:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpcd361dbae6r83:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpcd361dbae6r84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r85:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpcd361dbae6r86:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcd361dbae6r87:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpcd361dbae6r88:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpcd361dbae6r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r90:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpcd361dbae6r91:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpcd361dbae6r92:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcd361dbae6r93:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lpcd361dbae6r94:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpcd361dbae6r95:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lpcd361dbae6r96:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpcd361dbae6r97:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def lpcd361dbae6r98:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lpcd361dbae6r99:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lpcd361dbae6r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r101:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lpcd361dbae6r102:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def lpcd361dbae6r103:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpcd361dbae6r104:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpcd361dbae6r105:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpcd361dbae6r106:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpcd361dbae6r107:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpcd361dbae6r108:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpcd361dbae6r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcd361dbae6r110:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpcd361dbae6r111:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lpcd361dbae6r112:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpcd361dbae6r113:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpcd361dbae6r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpcd361dbae6r115:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpcd361dbae6r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpcd361dbae6r117:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcd361dbae6r118:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lpcd361dbae6r119:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpcd361dbae6r120:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lpcd361dbae6r121:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lpcd361dbae6r122:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lpcd361dbae6r123:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcd361dbae6r124:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpcd361dbae6r125:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lpcd361dbae6r126:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpcd361dbae6r127:FQ.R:=.le (.v 9) (.k 355)
private noncomputable def lpcd361dbae6r128:FQ.R:=.le (.v 10) (.k 271)
private noncomputable def lpcd361dbae6r129:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpcd361dbae6r130:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lpcd361dbae6r131:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lpcd361dbae6r132:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (16263749163) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (3402571963) (.v 3))) (.mul (11597428437) (.sub (.v 4) (.v 5)))) (.mul (-15000000000) (.v 6))) (.mul (-2660040290) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (361891765) (.v 9))) (.mul (533094600) (.v 10))) (.mul (30000000010) (.v 11))) (.mul (616778990) (.v 12))) (.mul (638343778) (.v 13))) (.k 0)
private noncomputable def lpcd361dbae6r133:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpcd361dbae6r134:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpcd361dbae6r135:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcd361dbae6r136:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpcd361dbae6r137:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpcd361dbae6r138:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpcd361dbae6r139:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpcd361dbae6r140:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpcd361dbae6r141:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpcd361dbae6r142:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpcd361dbae6r143:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpcd361dbae6r144:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpcd361dbae6r145:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpcd361dbae6r146:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpcd361dbae6r147:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcd361dbae6r148:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lpcd361dbae6r149:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpcd361dbae6r150:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpcd361dbae6r151:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lpcd361dbae6r152:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lpcd361dbae6r153:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lpcd361dbae6r154:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpcd361dbae6r155:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpcd361dbae6r156:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpcd361dbae6r157:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpcd361dbae6r158:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpcd361dbae6r159:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpcd361dbae6r160:FQ.R:=.le (.mul (0) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r161:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpcd361dbae6r162:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpcd361dbae6r163:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpcd361dbae6r164:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpcd361dbae6r165:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpcd361dbae6r166:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpcd361dbae6r167:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r168:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpcd361dbae6r169:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lpcd361dbae6r170:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lpcd361dbae6r171:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpcd361dbae6r172:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpcd361dbae6r173:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpcd361dbae6r174:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpcd361dbae6r175:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpcd361dbae6r176:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def lpcd361dbae6r177:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpcd361dbae6r178:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpcd361dbae6r179:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpcd361dbae6r180:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcd361dbae6r181:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpcd361dbae6r182:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lpcd361dbae6r183:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpcd361dbae6r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lpcd361dbae6r185:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcd361dbae6r186:FQ.R:=.le (.mul (-3) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r187:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lpcd361dbae6r188:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpcd361dbae6r189:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcd361dbae6r190:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpcd361dbae6r191:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpcd361dbae6r192:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcd361dbae6r193:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lpcd361dbae6r194:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcd361dbae6r195:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcd361dbae6r196:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcd361dbae6r197:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcd361dbae6r198:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcd361dbae6r199:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpcd361dbae6r200:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcd361dbae6r201:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcd361dbae6r202:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcd361dbae6r203:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcd361dbae6r204:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcd361dbae6r205:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcd361dbae6r206:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpcd361dbae6r207:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpcd361dbae6r208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpcd361dbae6r209:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r210:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcd361dbae6r211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (16263749163) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (3402571963) (.v 3))) (.mul (11597428437) (.sub (.v 4) (.v 5)))) (.mul (-15000000000) (.v 6))) (.mul (-2660040290) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (30000000120) (.v 6))) (.mul (361891765) (.v 9))) (.mul (533094600) (.v 10))) (.mul (-6297178429) (.v 11))) (.mul (30000000010) (.v 12))) (.mul (616778990) (.v 13))) (.mul (638343778) (.v 14))) (.k 0)
private noncomputable def lpcd361dbae6r212:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r213:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpcd361dbae6r214:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpcd361dbae6r215:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpcd361dbae6r216:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpcd361dbae6r217:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpcd361dbae6r218:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpcd361dbae6r219:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpcd361dbae6r220:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpcd361dbae6r221:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r222:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpcd361dbae6r223:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpcd361dbae6r224:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpcd361dbae6r225:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpcd361dbae6r226:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpcd361dbae6r227:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcd361dbae6r228:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpcd361dbae6r229:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpcd361dbae6r230:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r231:FQ.R:=.le (.mul (6) (.k 256)) (.v 14)
private noncomputable def lpcd361dbae6r232:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r233:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lpcd361dbae6r234:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcd361dbae6r235:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def lpcd361dbae6r236:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpcd361dbae6r237:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpcd361dbae6r238:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcd361dbae6r239:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpcd361dbae6r240:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpcd361dbae6r241:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpcd361dbae6r242:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lpcd361dbae6r243:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpcd361dbae6r244:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpcd361dbae6r245:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcd361dbae6r246:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcd361dbae6r247:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpcd361dbae6r248:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpcd361dbae6r249:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def lpcd361dbae6r250:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r251:FQ.R:=.le (.v 15) (.mul (2) (.k 256))
private noncomputable def lpcd361dbae6r252:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpcd361dbae6r253:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcd361dbae6r254:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r255:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lpcd361dbae6r256:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpcd361dbae6r257:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpcd361dbae6r258:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpcd361dbae6r259:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpcd361dbae6r260:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpcd361dbae6r261:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpcd361dbae6r262:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lpcd361dbae6r263:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpcd361dbae6r264:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcd361dbae6r265:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def lpcd361dbae6r266:FQ.R:=.le (.add (.k 232) (.k 1)) (.v 4)
private noncomputable def lpcd361dbae6r267:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpcd361dbae6r268:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpcd361dbae6r269:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpcd361dbae6r270:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lpcd361dbae6r271:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcd361dbae6r272:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpcd361dbae6r273:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpcd361dbae6r274:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcd361dbae6r275:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpcd361dbae6r276:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpcd361dbae6r277:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpcd361dbae6r278:FQ.R:=.le (.v 10) (.k 355)
private noncomputable def lpcd361dbae6r279:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpcd361dbae6r280:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def lpcd361dbae6r281:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpcd361dbae6r282:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcd361dbae6r283:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpcd361dbae6r284:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lpcd361dbae6r285:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpcd361dbae6r286:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lpcd361dbae6r287:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpcd361dbae6r288:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpcd361dbae6r289:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpcd361dbae6r290:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpcd361dbae6r291:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpcd361dbae6r292:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpcd361dbae6r293:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcd361dbae6r294:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcd361dbae6r295:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpcd361dbae6r296:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpcd361dbae6r297:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcd361dbae6r298:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpcd361dbae6r299:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpcd361dbae6r300:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpcd361dbae6r301:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpcd361dbae6r302:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lpcd361dbae6r303:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpcd361dbae6r304:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lpcd361dbae6r305:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpcd361dbae6r306:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpcd361dbae6r307:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def lpcd361dbae6r308:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
@[reducible] private noncomputable def lpcd361dbae6c0:List FQ.C:=[⟨[lpcd361dbae6r0,lpcd361dbae6r1],[1,1]⟩,⟨[lpcd361dbae6r1,lpcd361dbae6r0],[1,1]⟩,⟨[lpcd361dbae6r2,lpcd361dbae6r3],[1,1]⟩]
private theorem lpcd361dbae6k0:FQ.allOk 1 lpcd361dbae6c0=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c1:List FQ.C:=[⟨[lpcd361dbae6r4,lpcd361dbae6r5,lpcd361dbae6r6],[4,1,1]⟩,⟨[lpcd361dbae6r4,lpcd361dbae6r5,lpcd361dbae6r7],[4,1,1]⟩,⟨[lpcd361dbae6r4,lpcd361dbae6r5,lpcd361dbae6r8],[4,1,1]⟩,⟨[lpcd361dbae6r1,lpcd361dbae6r9,lpcd361dbae6r10],[2,1,1]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r12,lpcd361dbae6r13],[2,1,1]⟩]
private theorem lpcd361dbae6k1:FQ.allOk 2 lpcd361dbae6c1=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c2:List FQ.C:=[⟨[lpcd361dbae6r14,lpcd361dbae6r15],[1,1]⟩,⟨[lpcd361dbae6r16,lpcd361dbae6r17],[1,1]⟩,⟨[lpcd361dbae6r18,lpcd361dbae6r19],[1,1]⟩,⟨[lpcd361dbae6r19,lpcd361dbae6r18],[1,1]⟩]
private theorem lpcd361dbae6k2:FQ.allOk 3 lpcd361dbae6c2=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c3:List FQ.C:=[⟨[lpcd361dbae6r4,lpcd361dbae6r20,lpcd361dbae6r21,lpcd361dbae6r22,lpcd361dbae6r23,lpcd361dbae6r24],[8,-4,1,4,4,8]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r25,lpcd361dbae6r26,lpcd361dbae6r27,lpcd361dbae6r28,lpcd361dbae6r29],[2,2,-1,1,1,4]⟩]
private theorem lpcd361dbae6k3:FQ.allOk 5 lpcd361dbae6c3=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c4:List FQ.C:=[⟨[lpcd361dbae6r30,lpcd361dbae6r25,lpcd361dbae6r31,lpcd361dbae6r32,lpcd361dbae6r33,lpcd361dbae6r34,lpcd361dbae6r35],[10,12,-6,1,-6,2,10]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r36,lpcd361dbae6r37,lpcd361dbae6r38,lpcd361dbae6r39,lpcd361dbae6r40,lpcd361dbae6r41],[3,2,3,4,1,1,6]⟩,⟨[lpcd361dbae6r30,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r38,lpcd361dbae6r44,lpcd361dbae6r45,lpcd361dbae6r46],[5,3,3,4,1,6,3]⟩,⟨[lpcd361dbae6r30,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r47,lpcd361dbae6r48,lpcd361dbae6r49,lpcd361dbae6r50],[5,3,3,3,4,1,6]⟩,⟨[lpcd361dbae6r30,lpcd361dbae6r42,lpcd361dbae6r51,lpcd361dbae6r52,lpcd361dbae6r53,lpcd361dbae6r54],[2,1,1,1,-3,1]⟩]
private theorem lpcd361dbae6k4:FQ.allOk 6 lpcd361dbae6c4=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c5:List FQ.C:=[⟨[lpcd361dbae6r11,lpcd361dbae6r55,lpcd361dbae6r38,lpcd361dbae6r56,lpcd361dbae6r57,lpcd361dbae6r58,lpcd361dbae6r59,lpcd361dbae6r60],[3,3,4,3,1,2,3,8]⟩]
private theorem lpcd361dbae6k5:FQ.allOk 7 lpcd361dbae6c5=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c6:List FQ.C:=[⟨[lpcd361dbae6r11,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r47,lpcd361dbae6r61,lpcd361dbae6r62,lpcd361dbae6r63,lpcd361dbae6r64,lpcd361dbae6r65],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r47,lpcd361dbae6r61,lpcd361dbae6r62,lpcd361dbae6r63,lpcd361dbae6r66,lpcd361dbae6r65],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r47,lpcd361dbae6r61,lpcd361dbae6r62,lpcd361dbae6r63,lpcd361dbae6r67,lpcd361dbae6r65],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r36,lpcd361dbae6r37,lpcd361dbae6r47,lpcd361dbae6r68,lpcd361dbae6r69,lpcd361dbae6r70,lpcd361dbae6r71,lpcd361dbae6r72],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r36,lpcd361dbae6r37,lpcd361dbae6r47,lpcd361dbae6r68,lpcd361dbae6r69,lpcd361dbae6r70,lpcd361dbae6r71,lpcd361dbae6r73],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r36,lpcd361dbae6r74,lpcd361dbae6r75,lpcd361dbae6r76,lpcd361dbae6r77,lpcd361dbae6r78,lpcd361dbae6r79],[12,8,4,4,12,8,-3,12]⟩]
private theorem lpcd361dbae6k6:FQ.allOk 8 lpcd361dbae6c6=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c7:List FQ.C:=[⟨[lpcd361dbae6r30,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r47,lpcd361dbae6r80,lpcd361dbae6r81,lpcd361dbae6r82,lpcd361dbae6r83,lpcd361dbae6r84,lpcd361dbae6r85],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r42,lpcd361dbae6r37,lpcd361dbae6r86,lpcd361dbae6r69,lpcd361dbae6r87,lpcd361dbae6r88,lpcd361dbae6r89,lpcd361dbae6r90,lpcd361dbae6r91],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpcd361dbae6r30,lpcd361dbae6r42,lpcd361dbae6r37,lpcd361dbae6r92,lpcd361dbae6r69,lpcd361dbae6r93,lpcd361dbae6r89,lpcd361dbae6r94,lpcd361dbae6r95],[7,5,2,2,6,-3,1,1,3]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r42,lpcd361dbae6r96,lpcd361dbae6r97,lpcd361dbae6r98,lpcd361dbae6r99,lpcd361dbae6r100,lpcd361dbae6r101,lpcd361dbae6r102,lpcd361dbae6r103],[56,8,8,8,24,-4,-1,4,20,24]⟩,⟨[lpcd361dbae6r30,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r47,lpcd361dbae6r61,lpcd361dbae6r69,lpcd361dbae6r93,lpcd361dbae6r89,lpcd361dbae6r101,lpcd361dbae6r94],[10,14,6,2,2,12,-6,1,6,10]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r104,lpcd361dbae6r105,lpcd361dbae6r106,lpcd361dbae6r107,lpcd361dbae6r108,lpcd361dbae6r109,lpcd361dbae6r110,lpcd361dbae6r111,lpcd361dbae6r112],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lpcd361dbae6r30,lpcd361dbae6r42,lpcd361dbae6r43,lpcd361dbae6r113,lpcd361dbae6r77,lpcd361dbae6r114,lpcd361dbae6r115,lpcd361dbae6r116,lpcd361dbae6r117,lpcd361dbae6r118],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpcd361dbae6k7:FQ.allOk 9 lpcd361dbae6c7=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c8:List FQ.C:=[⟨[lpcd361dbae6r11,lpcd361dbae6r42,lpcd361dbae6r119,lpcd361dbae6r120,lpcd361dbae6r121,lpcd361dbae6r122,lpcd361dbae6r123,lpcd361dbae6r124,lpcd361dbae6r125,lpcd361dbae6r126,lpcd361dbae6r127,lpcd361dbae6r128],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[lpcd361dbae6r11,lpcd361dbae6r42,lpcd361dbae6r119,lpcd361dbae6r120,lpcd361dbae6r121,lpcd361dbae6r129,lpcd361dbae6r122,lpcd361dbae6r123,lpcd361dbae6r124,lpcd361dbae6r130,lpcd361dbae6r131,lpcd361dbae6r111],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lpcd361dbae6k8:FQ.allOk 11 lpcd361dbae6c8=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c9:List FQ.C:=[⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r144,lpcd361dbae6r145],[6,180000000000,24250459012,85457257672,12125219306,180000000060,2171350590,24250436212,65749548188,15600,3835006834,3700673940,3830062668,42135951347,38937383747]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r80,lpcd361dbae6r135,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r142,lpcd361dbae6r141,lpcd361dbae6r143,lpcd361dbae6r147,lpcd361dbae6r148],[2,60000000000,42926177599,150907351850,42531069673,32527492326,60000000020,723783530,65054978652,7871198947,1233557980,-27207411746,1276687556,1066189200,85457252472]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r149,lpcd361dbae6r150,lpcd361dbae6r139,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r147,lpcd361dbae6r151,lpcd361dbae6r152],[1,30000000000,3000,16263746163,30000000010,361891765,1500,22128798053,14999998500,2660040290,616778990,638343778,533094600,6062611853,6062612253]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r147,lpcd361dbae6r153,lpcd361dbae6r154],[8,240000000000,127988327345,2121641959,240000000080,2895134120,46379232065,31484795788,42135972147,-22977291786,4934231920,5106750224,4264756800,42135951347,37892640229]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r80,lpcd361dbae6r135,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r142,lpcd361dbae6r141,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r148],[2,60000000000,35054978652,135164953956,50402268620,32527492326,60000000020,723783530,8937388147,65054978652,1233557980,-27207411746,1276687556,7871198947,85457252472]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r149,lpcd361dbae6r150,lpcd361dbae6r139,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r151,lpcd361dbae6r152],[1,30000000000,3000,16263746163,30000000010,361891765,533094600,1500,21062608853,14999998500,2660040290,616778990,638343778,6062611853,6062612253]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r158,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r153,lpcd361dbae6r154],[2,60000000000,5749556988,32527492326,60000000020,723783530,8937388147,12125218506,12125224506,-6805143926,1233557980,1276687556,7871198947,17874776294,23624326482]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r159,lpcd361dbae6r160],[3,90000000000,12125229506,42728628836,6062609653,1085675295,1599283800,38937383747,12125218106,32874774094,7800,1917503417,1850336970,90000000030,1915031334]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r163,lpcd361dbae6r138,lpcd361dbae6r164,lpcd361dbae6r165,lpcd361dbae6r166,lpcd361dbae6r167],[12,360000000000,7401347880,31200,195164953956,360000000120,4342701180,6397135200,74468681552,19985705812,180000000000,52765641224,107248657764,34792285311,7660125336]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r137,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r163,lpcd361dbae6r138,lpcd361dbae6r164,lpcd361dbae6r165,lpcd361dbae6r166,lpcd361dbae6r159,lpcd361dbae6r160],[12,360000000000,7401347880,31200,195164953956,4342701180,6397135200,74468681552,19985705812,180000000000,52765641224,107248657764,34792285311,360000000120,7660125336]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r158,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r163,lpcd361dbae6r138,lpcd361dbae6r165,lpcd361dbae6r169,lpcd361dbae6r170,lpcd361dbae6r154],[4,120000000000,2467115960,10400,65054984652,120000000040,1447567060,7234346776,2132378400,24250449012,59999989600,35749552588,9044053325,2553375112,59999998400]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r164,lpcd361dbae6r165,lpcd361dbae6r169,lpcd361dbae6r170,lpcd361dbae6r172,lpcd361dbae6r173,lpcd361dbae6r174],[4,120000000000,2467115960,59999989600,65054984652,120000000040,1447567060,2132378400,24250449012,35749552588,9044053325,2553375112,11499100376,35749552588,60000000000]⟩]
private theorem lpcd361dbae6k9:FQ.allOk 14 lpcd361dbae6c9=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c10:List FQ.C:=[⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r175,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177],[1,30000000000,3000,16263746163,30000000010,361891765,533094600,-9465184216,616778990,638343778,6062612253,29999997000,6062612253,8937388147,15000000000,21062612653]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r178,lpcd361dbae6r179],[5,150000000000,75256124562,6062606253,150000000050,1809458825,2665473000,32561694229,24250440012,38624317482,12125242506,19362811703,3083894950,3191718890,24250459012,12125229506]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r178,lpcd361dbae6r179],[2,60000000000,6062606253,32527492326,60000000020,723783530,1066189200,5749550188,6062612253,11812163241,12125224506,5320082180,1233557980,1276687556,12125226106,6062613053]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r178,lpcd361dbae6r179,lpcd361dbae6r180],[2,60000000000,8016848503,28097947810,4429544516,60000000020,8937388147,22116114917,6074426258,46662586726,1233557980,1276687556,7871198947,59084312220,15066485510,361891765]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r136,lpcd361dbae6r137,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r141,lpcd361dbae6r142,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r178,lpcd361dbae6r179,lpcd361dbae6r181],[2,60000000000,1566025202,24980892884,7546599442,60000000020,22811942,8937388147,28247571030,55625948490,1233557980,1276687556,7871198947,61357325292,18411659856,350485794]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r182,lpcd361dbae6r183,lpcd361dbae6r184,lpcd361dbae6r185,lpcd361dbae6r186,lpcd361dbae6r187],[4,120000000000,2467115960,13187480824,41621241732,65054984652,120000000040,6979051154,14294830834,31488282712,7237835300,65140519300,-17878242563,1447567060,2553375112,3657889840]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r188,lpcd361dbae6r149,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r182,lpcd361dbae6r183,lpcd361dbae6r184,lpcd361dbae6r186,lpcd361dbae6r189],[4,120000000000,2467115960,61807491930,65054984652,120000000040,1447567060,17112020574,24688328662,15742397894,1009685810,1447567060,37716433802,-6297706083,2553375112,2132378400]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r188,lpcd361dbae6r149,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r182,lpcd361dbae6r183,lpcd361dbae6r184,lpcd361dbae6r185,lpcd361dbae6r159,lpcd361dbae6r160],[4,120000000000,2467115960,51945241830,65054984652,914472460,13380358374,18024646162,15209303294,9805746710,3579945460,50244156902,-10562462883,533094600,120000000040,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r182,lpcd361dbae6r183,lpcd361dbae6r184,lpcd361dbae6r190,lpcd361dbae6r185,lpcd361dbae6r186],[12,360000000000,7401347880,146691000890,195164953956,360000000120,18193736082,85166002126,45627909882,18443570610,21713505900,161706140226,-35345278489,914472460,1599283800,7660125336]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r149,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r182,lpcd361dbae6r183,lpcd361dbae6r184,lpcd361dbae6r190,lpcd361dbae6r185,lpcd361dbae6r159,lpcd361dbae6r160],[12,360000000000,7401347880,146691000890,195164953956,18193736082,85166002126,45627909882,18443570610,21713505900,161706140226,-35345278489,914472460,1599283800,360000000120,7660125336]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r184,lpcd361dbae6r190,lpcd361dbae6r175,lpcd361dbae6r186],[3,90000000000,1850336970,10039723311,40893761645,48791238489,90000000030,34472966184,1599283800,5098658541,27235129684,15955411491,-16146182287,361891765,39901342659,1915031334]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r184,lpcd361dbae6r190,lpcd361dbae6r175,lpcd361dbae6r159,lpcd361dbae6r160],[3,90000000000,1850336970,10039723311,40893761645,48791238489,34472966184,1599283800,5098658541,27235129684,15955411491,-16146182287,361891765,39901342659,90000000030,1915031334]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r192,lpcd361dbae6r186,lpcd361dbae6r193],[4,120000000000,2467115960,11296378462,70004278896,69125015872,21273881988,65054984652,120000000040,17874776294,67677460812,-10640407263,15742397894,723783530,2553375112,7237835300]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r194],[4,120000000000,2467115960,43866637312,77242114196,76362851172,6798211388,65054984652,120000000040,7237835300,17874776294,67677460812,-10640407263,15742397894,2553375112,723783530]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r183,lpcd361dbae6r184,lpcd361dbae6r186,lpcd361dbae6r195],[4,120000000000,2467115960,32935851372,76362851172,65054984652,120000000040,7237835300,2132378400,6798211388,21273881988,17012612112,21713507500,-10640407263,2553375112,723783530]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r179,lpcd361dbae6r186,lpcd361dbae6r196],[4,120000000000,2467115960,22153131412,48290772996,76362851172,10417129038,65054984652,120000000040,17874776294,45963954912,-10640407263,15742397894,10856752950,2553375112,723783530]⟩]
private theorem lpcd361dbae6k10:FQ.allOk 15 lpcd361dbae6c10=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c11:List FQ.C:=[⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r197],[12,360000000000,7401347880,8556711836,101445307188,229088553516,63821645964,195164953956,360000000120,14475670600,53624328882,116178358836,-31921221789,47227193682,7660125336,361891765]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r198],[24,720000000000,14802695760,46064764872,260793296776,458177107032,127643291928,390329907912,720000000240,14475670600,107248657764,261308058872,-63842443578,94454387364,15320250672,361891765]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r192,lpcd361dbae6r159,lpcd361dbae6r160],[4,120000000000,2467115960,11296378462,77242114196,76362851172,6798211388,65054984652,7237835300,17874776294,67677460812,-10640407263,15742397894,723783530,120000000040,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r199,lpcd361dbae6r186,lpcd361dbae6r193],[4,120000000000,2467115960,32935851372,40173674672,32570260450,65054984652,120000000040,2132378400,57463055288,46606303938,9774778412,-10640407263,723783530,2553375112,21713505900]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r194],[4,120000000000,2467115960,120229488484,77242114196,6798211388,65054984652,120000000040,7237835300,17874776294,76362851172,67677460812,-10640407263,15742397894,2553375112,723783530]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r195],[4,120000000000,2467115960,439625512,33815102396,76362851172,21273881988,65054984652,120000000040,7237835300,17874776294,38726119612,-10640407263,15742397894,2553375112,723783530]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r199,lpcd361dbae6r186,lpcd361dbae6r196],[4,120000000000,2467115960,26577267096,67755182559,28511717288,65054984652,120000000040,17874776294,1369833313,38726119612,-10640407263,15742397894,361891765,2553375112,361891765]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r198],[24,720000000000,14802695760,504241871904,260793296776,127643291928,390329907912,720000000240,14475670600,107248657764,458177107032,261308058872,-63842443578,94454387364,15320250672,361891765]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r199,lpcd361dbae6r159,lpcd361dbae6r160],[4,120000000000,2467115960,32935854572,51030429222,65054984652,21713505900,2132378400,35749552588,10856751350,35749552588,9774778412,-10640407263,723783530,120000000040,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r179,lpcd361dbae6r200,lpcd361dbae6r186],[4,120000000000,2467115960,48290772996,65945723734,10417129038,65054984652,120000000040,17874776294,10417127438,45963954912,-10640407263,15742397894,10856752950,723783530,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r179,lpcd361dbae6r200,lpcd361dbae6r159,lpcd361dbae6r160],[4,120000000000,2467115960,48290772996,65945723734,10417129038,65054984652,17874776294,10417127438,45963954912,-10640407263,15742397894,10856752950,723783530,120000000040,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r154,lpcd361dbae6r186,lpcd361dbae6r201,lpcd361dbae6r193],[40,1200000000000,24671159600,863273337635,650549846520,1200000000400,251831626405,178747762940,240067086640,-106404072630,157423978940,5639788401,991893731340,25533751120,1598046899,467163541070]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r186,lpcd361dbae6r196],[44,1320000000000,27138275560,124260163082,466057985256,818277856992,234012701868,715604831172,1320000000440,196622539234,483889998132,-117044479893,173166376834,2171350590,28087126232,5790268240]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r154,lpcd361dbae6r186,lpcd361dbae6r202,lpcd361dbae6r193],[80,2400000000000,49342319200,1670615033805,1301099693040,2400000000800,399790204375,357495525880,607977925200,-212808145260,314847957880,9681529903,1792021834800,51067502240,4794140697,822463799210]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r186,lpcd361dbae6r203],[44,1320000000000,27138275560,124260163082,466057985256,818277856992,234012701868,715604831172,1320000000440,196622539234,483889998132,-117044479893,173166376834,2171350590,28087126232,5790268240]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r154,lpcd361dbae6r186,lpcd361dbae6r204,lpcd361dbae6r193],[160,4800000000000,98684638400,3341230067610,2602199386080,4800000001600,735658532790,714991051760,1247916788380,-425616290520,629695915760,19363059806,3552082731620,102135004480,1598046899,1612966660440]⟩]
private theorem lpcd361dbae6k11:FQ.allOk 15 lpcd361dbae6c11=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c12:List FQ.C:=[⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r154,lpcd361dbae6r186,lpcd361dbae6r205,lpcd361dbae6r193],[1040,31200000000000,641450149600,21694024735980,16914296009520,31200000010400,5125360546420,4647441836440,7903713027600,-2766505888380,4093023452440,130654029436,23296283852400,663877529120,4794140697,10644087982760]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r184,lpcd361dbae6r190,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r154,lpcd361dbae6r159,lpcd361dbae6r160],[100,3000000000000,61677899000,454432324465,531847049700,1626374616300,1016094397270,446869407350,1417517293245,-250029712585,3196093798,393559947350,13300447553,1128050082290,3000000001000,63834377800]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r184,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r186,lpcd361dbae6r201],[40,1200000000000,24671159600,240067086640,650549846520,1200000000400,21323784000,-106404072630,5639788401,991893731340,467163541070,357495525880,491898713045,1115104964040,25533751120,1598046899]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r184,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r186,lpcd361dbae6r202],[80,2400000000000,49342319200,607977925200,1301099693040,2400000000800,42647568000,-212808145260,9681529903,1792021834800,822463799210,714991051760,1007768129575,2070405238180,51067502240,4794140697]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r184,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r186,lpcd361dbae6r203],[40,1200000000000,24671159600,303988962600,650549846520,1200000000400,21323784000,-106404072630,5639788401,896010917400,403241665110,357495525880,491898713045,1019222150100,25533751120,1598046899]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r184,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r186,lpcd361dbae6r204],[160,4800000000000,98684638400,1247916788380,2602199386080,4800000001600,85295136000,-425616290520,19363059806,3552082731620,1612966660440,1429982103520,1983575321170,4076888600400,102135004480,1598046899]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r184,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r186,lpcd361dbae6r205],[1040,31200000000000,641450149600,7903713027600,16914296009520,31200000010400,554418384000,-2766505888380,130654029436,23296283852400,10644087982760,9294883672880,13029073574020,26819385282400,663877529120,4794140697]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r157,lpcd361dbae6r184,lpcd361dbae6r190,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r159,lpcd361dbae6r160],[100,3000000000000,61677899000,855855220440,1626374616300,53309460000,-250029712585,3196093798,13300447553,2144144479560,1016094397270,893738814700,1417517293245,2564035844240,3000000001000,63834377800]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r184,lpcd361dbae6r181,lpcd361dbae6r186,lpcd361dbae6r201,lpcd361dbae6r193],[100,3000000000000,61677899000,511591801145,1745287839960,1626374616300,3000000001000,53309460000,1416801861620,712963484620,1155270338160,-266010181575,16919365203,63834377800,1175223047,1196107794680]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r183,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r194],[4,120000000000,2467115960,81608431386,65054984652,120000000040,7237835300,11076564906,76362851172,6798211388,22258192326,45419268486,-10640407263,8944186506,2553375112,723783530]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r186,lpcd361dbae6r206],[4,120000000000,2467115960,18460180772,61887180572,7237836900,65054984652,120000000040,21713505900,2132378400,21273878788,28511715688,9774778412,-10640407263,2553375112,723783530]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r181,lpcd361dbae6r186,lpcd361dbae6r196],[4,120000000000,2467115960,88744904929,48290772996,21273881988,65054984652,120000000040,17874776294,76362851172,45963954912,-10640407263,15742397894,217135059,2553375112,506648471]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r186,lpcd361dbae6r197],[12,360000000000,7401347880,237645265352,101445307188,63821645964,195164953956,360000000120,14475670600,53624328882,229088553516,116178358836,-31921221789,47227193682,7660125336,361891765]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r184,lpcd361dbae6r181,lpcd361dbae6r186,lpcd361dbae6r202,lpcd361dbae6r193],[60,1800000000000,37006739400,311655972875,1026018689130,975824769780,1800000000600,31985676000,807773087280,144327471025,672008188050,-159606108945,9681529903,38300626680,1175223047,689459323680]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r181,lpcd361dbae6r186,lpcd361dbae6r196],[4,120000000000,2467115960,12382053757,48290772996,76362851172,21273881988,65054984652,120000000040,17874776294,45963954912,-10640407263,15742397894,217135059,2553375112,506648471]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r184,lpcd361dbae6r156,lpcd361dbae6r181,lpcd361dbae6r186,lpcd361dbae6r203],[4,120000000000,2467115960,12382053757,48290772996,76362851172,21273881988,65054984652,120000000040,17874776294,45963954912,-10640407263,15742397894,217135059,2553375112,506648471]⟩]
private theorem lpcd361dbae6k12:FQ.allOk 15 lpcd361dbae6c12=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c13:List FQ.C:=[⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r184,lpcd361dbae6r181,lpcd361dbae6r186,lpcd361dbae6r204,lpcd361dbae6r193],[360,10800000000000,222040436400,1905192528660,6120855443370,5854948618680,10800000003600,191914056000,4823134062740,854212595680,4020296897830,-957636653670,58089179418,229803760080,1175223047,4113251481140]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r184,lpcd361dbae6r181,lpcd361dbae6r186,lpcd361dbae6r205,lpcd361dbae6r193],[800,24000000000000,493423192000,4163247791980,13680249188400,13010996930400,24000000008000,426475680000,10770307830400,1916531460020,8960109174000,-2128081452600,130654029436,510675022400,1175223047,9192790982400]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r184,lpcd361dbae6r190,lpcd361dbae6r181,lpcd361dbae6r159,lpcd361dbae6r160],[240,7200000000000,148026957600,5151011700,2539976316185,3903299079120,2757837294720,127942704000,407892683280,2112308136955,1276432919280,-626672205310,2350446094,39901342659,7200000002400,153202506720]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r188,lpcd361dbae6r149,lpcd361dbae6r207,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r183,lpcd361dbae6r208,lpcd361dbae6r185,lpcd361dbae6r209],[4,120000000000,2467115960,48365296370,65054984652,120000000040,914472460,11590385644,3579945460,21604591622,9839385104,13385692170,53824102362,-10562462883,533094600,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r207,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r183,lpcd361dbae6r208,lpcd361dbae6r190,lpcd361dbae6r185,lpcd361dbae6r209],[12,360000000000,7401347880,124977494990,195164953956,360000000120,7336983132,21713505900,106879508026,13057651032,40157076510,183419646126,-35345278489,914472460,1599283800,7660125336]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r208,lpcd361dbae6r190,lpcd361dbae6r175,lpcd361dbae6r209],[3,90000000000,1850336970,10039723311,40893761645,48791238489,90000000030,34472966184,1599283800,5098658541,27235129684,15955411491,-16146182287,361891765,39901342659,1915031334]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r208,lpcd361dbae6r156,lpcd361dbae6r192,lpcd361dbae6r209],[4,120000000000,2467115960,11296378462,77242114196,76362851172,6798211388,65054984652,120000000040,7237835300,17874776294,67677460812,-10640407263,15742397894,723783530,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r208,lpcd361dbae6r199,lpcd361dbae6r209],[4,120000000000,2467115960,32935854572,51030429222,65054984652,120000000040,21713505900,2132378400,35749552588,10856751350,35749552588,9774778412,-10640407263,723783530,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r208,lpcd361dbae6r156,lpcd361dbae6r179,lpcd361dbae6r200,lpcd361dbae6r209],[4,120000000000,2467115960,48290772996,65945723734,10417129038,65054984652,120000000040,17874776294,10417127438,45963954912,-10640407263,15742397894,10856752950,723783530,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r208,lpcd361dbae6r190,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r154,lpcd361dbae6r209],[100,3000000000000,61677899000,454432324465,531847049700,1626374616300,3000000001000,1016094397270,446869407350,1417517293245,-250029712585,3196093798,393559947350,13300447553,1128050082290,63834377800]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r208,lpcd361dbae6r190,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r209],[100,3000000000000,61677899000,855855220440,1626374616300,3000000001000,53309460000,-250029712585,3196093798,13300447553,2144144479560,1016094397270,893738814700,1417517293245,2564035844240,63834377800]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r208,lpcd361dbae6r190,lpcd361dbae6r181,lpcd361dbae6r209],[240,7200000000000,148026957600,5151011700,2539976316185,3903299079120,7200000002400,2757837294720,127942704000,407892683280,2112308136955,1276432919280,-626672205310,2350446094,39901342659,153202506720]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r188,lpcd361dbae6r149,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r182,lpcd361dbae6r183,lpcd361dbae6r210,lpcd361dbae6r185,lpcd361dbae6r209],[4,120000000000,2467115960,36049292324,69969887992,65054984652,120000000040,914472460,13380358374,15209303294,27830392872,3579945460,32219510740,10562462883,533094600,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r149,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r182,lpcd361dbae6r183,lpcd361dbae6r210,lpcd361dbae6r190,lpcd361dbae6r185,lpcd361dbae6r209],[12,360000000000,7401347880,170332004252,231857003016,195164953956,360000000120,18193736082,45627909882,103609572736,21713505900,76540138100,35345278489,914472460,1599283800,7660125336]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r210,lpcd361dbae6r190,lpcd361dbae6r175,lpcd361dbae6r209],[3,90000000000,1850336970,10039723311,40893761645,48791238489,90000000030,34472966184,1599283800,5098658541,27235129684,15955411491,16146182287,361891765,39901342659,1915031334]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r140,lpcd361dbae6r210,lpcd361dbae6r156,lpcd361dbae6r192,lpcd361dbae6r209],[4,120000000000,2467115960,11296378462,77242114196,76362851172,6798211388,65054984652,120000000040,7237835300,17874776294,67677460812,10640407263,15742397894,723783530,2553375112]⟩]
private theorem lpcd361dbae6k13:FQ.allOk 15 lpcd361dbae6c13=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c14:List FQ.C:=[⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r140,lpcd361dbae6r210,lpcd361dbae6r199,lpcd361dbae6r209],[4,120000000000,2467115960,32935854572,51030429222,65054984652,120000000040,21713505900,2132378400,35749552588,10856751350,35749552588,9774778412,10640407263,723783530,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r140,lpcd361dbae6r210,lpcd361dbae6r156,lpcd361dbae6r179,lpcd361dbae6r200,lpcd361dbae6r209],[4,120000000000,2467115960,48290772996,65945723734,10417129038,65054984652,120000000040,17874776294,10417127438,45963954912,10640407263,15742397894,10856752950,723783530,2553375112]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r80,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r155,lpcd361dbae6r138,lpcd361dbae6r210,lpcd361dbae6r190,lpcd361dbae6r156,lpcd361dbae6r180,lpcd361dbae6r154,lpcd361dbae6r209],[100,3000000000000,61677899000,454432324465,531847049700,1626374616300,3000000001000,1016094397270,446869407350,1417517293245,250029712585,3196093798,393559947350,13300447553,1128050082290,63834377800]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r157,lpcd361dbae6r210,lpcd361dbae6r190,lpcd361dbae6r180,lpcd361dbae6r172,lpcd361dbae6r176,lpcd361dbae6r173,lpcd361dbae6r174,lpcd361dbae6r177,lpcd361dbae6r209],[100,3000000000000,61677899000,855855220440,1626374616300,3000000001000,53309460000,250029712585,3196093798,13300447553,2144144479560,1016094397270,893738814700,1417517293245,2564035844240,63834377800]⟩,⟨[lpcd361dbae6r132,lpcd361dbae6r133,lpcd361dbae6r161,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r136,lpcd361dbae6r191,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r138,lpcd361dbae6r139,lpcd361dbae6r210,lpcd361dbae6r190,lpcd361dbae6r181,lpcd361dbae6r209],[240,7200000000000,148026957600,5151011700,2539976316185,3903299079120,7200000002400,2757837294720,127942704000,407892683280,2112308136955,1276432919280,626672205310,2350446094,39901342659,153202506720]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r158,lpcd361dbae6r11,lpcd361dbae6r213,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r162,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r216,lpcd361dbae6r217],[1,616778990,5635948021,5635950741,5742616719,16157080985,106665178,30000000010,361891765,533094600,8937388147,30000000000,41790928221,20635948141,9044053325,638343778]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r216,lpcd361dbae6r218],[4,2467115960,10880,56971501648,8083483004,120000000040,1447567060,3818740284,2132378400,27666055504,120000000000,182477357468,60000000480,639169539,43833035592,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r216,lpcd361dbae6r219,lpcd361dbae6r220,lpcd361dbae6r218],[4,2467115960,10880,56971501648,8083483004,120000000040,1447567060,3818740284,2132378400,27666055504,60000000480,639169539,43833035592,182477357468,-120000000000,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r216,lpcd361dbae6r221,lpcd361dbae6r222,lpcd361dbae6r218],[4,2467115960,10880,56971501648,8083483004,120000000040,1447567060,3818740284,2132378400,27666055504,60000000480,639169539,43833035592,-142477357468,40000000000,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r216,lpcd361dbae6r223,lpcd361dbae6r224,lpcd361dbae6r218],[4,2467115960,10880,56971501648,8083483004,120000000040,1447567060,3818740284,2132378400,27666055504,60000000480,639169539,43833035592,62477357468,120000000000,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r225,lpcd361dbae6r226,lpcd361dbae6r208,lpcd361dbae6r143,lpcd361dbae6r218],[4,71499101976,56971501648,8083483004,120000000040,1447567060,31484795788,2132378400,120000000000,110978266372,87666055984,16166980088,27666055504,639169539,2467115960,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r150,lpcd361dbae6r227,lpcd361dbae6r215,lpcd361dbae6r228,lpcd361dbae6r229,lpcd361dbae6r230,lpcd361dbae6r231],[2,60000000000,8083490044,13193863653,29124920363,3402571963,60000000020,723783530,1066189200,4041741502,21916517796,43833027992,639169539,12594356858,1233557980,1276687556]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r37,lpcd361dbae6r42,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r215,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r173,lpcd361dbae6r234,lpcd361dbae6r102],[4,120000000000,2467115960,377760939368,15347290208,80402274860,120000000040,1447567060,2132378400,176151827928,25188713716,-17440528425,2553375112,35749552588,116151827448,216956375568]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r234,lpcd361dbae6r235],[2,60000000000,1233557980,47874776534,6000,32527492326,60000000020,723783530,1066189200,12594356858,1330020145,1276687556,59999994000,17874776294,17874776294,12125224506]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r215,lpcd361dbae6r229,lpcd361dbae6r236,lpcd361dbae6r237,lpcd361dbae6r238,lpcd361dbae6r173,lpcd361dbae6r147],[4,120000000000,2467115960,16166980088,71499101976,56971501648,8083483004,120000000040,1447567060,87666055984,25188713716,639169539,2553375112,43833035592,31484795788,2132378400]⟩]
private theorem lpcd361dbae6k14:FQ.allOk 15 lpcd361dbae6c14=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c15:List FQ.C:=[⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r241,lpcd361dbae6r242,lpcd361dbae6r217],[60,37006739400,289753357484,104744126044,215749557388,723073417944,252751351836,1800000000600,21713505900,31985676000,178747762940,1800000000000,2211163934916,610246649716,37036469793,394497320328,38300626680]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r242,lpcd361dbae6r218],[60,37006739400,289753357484,104744126044,215749557388,723073417944,252751351836,1800000000600,21713505900,31985676000,178747762940,1800000000000,2211163934916,610246649716,75337096473,394497320328,38300626680]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r242,lpcd361dbae6r219,lpcd361dbae6r220,lpcd361dbae6r218],[60,37006739400,289753357484,104744126044,215749557388,723073417944,252751351836,1800000000600,21713505900,31985676000,178747762940,610246649716,75337096473,394497320328,2211163934916,-1800000000000,38300626680]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r242,lpcd361dbae6r221,lpcd361dbae6r222,lpcd361dbae6r218],[60,37006739400,289753357484,104744126044,215749557388,723073417944,252751351836,1800000000600,21713505900,31985676000,178747762940,610246649716,75337096473,394497320328,-1611163934916,600000000000,38300626680]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r184,lpcd361dbae6r242,lpcd361dbae6r223,lpcd361dbae6r224,lpcd361dbae6r218],[60,37006739400,289753357484,104744126044,215749557388,723073417944,252751351836,1800000000600,21713505900,31985676000,178747762940,610246649716,75337096473,394497320328,411163934916,1800000000000,38300626680]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r157,lpcd361dbae6r243,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r240,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r226,lpcd361dbae6r244,lpcd361dbae6r210,lpcd361dbae6r218],[4,2467115960,46532285028,65054984652,120000000040,1737222,1447567060,2130641178,27145569052,1447567060,120000000000,94811286284,91406851888,29959284348,41621253732,6297706083,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r157,lpcd361dbae6r243,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r240,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r226,lpcd361dbae6r244,lpcd361dbae6r245,lpcd361dbae6r218],[4,2467115960,46532285028,65054984652,120000000040,1737222,1447567060,2130641178,27145569052,1447567060,120000000000,94811286284,91406851888,29959284348,41621253732,6297706083,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r157,lpcd361dbae6r243,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r240,lpcd361dbae6r214,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r226,lpcd361dbae6r244,lpcd361dbae6r246,lpcd361dbae6r218],[4,2467115960,46532285028,65054984652,120000000040,1737222,1447567060,2130641178,27145569052,1447567060,120000000000,94811286284,91406851888,29959284348,41621253732,6297706083,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r247,lpcd361dbae6r228,lpcd361dbae6r143,lpcd361dbae6r248,lpcd361dbae6r249,lpcd361dbae6r233],[1,30000000000,14242878132,2020868031,30000000010,361891765,954685071,533094600,6916513876,15619339367,15000000120,639164099,2720,616778990,5479129449,5479129449,638343778]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r247,lpcd361dbae6r228,lpcd361dbae6r250,lpcd361dbae6r248,lpcd361dbae6r251,lpcd361dbae6r237],[1,30000000000,14242878132,2020868031,30000000010,361891765,954685071,533094600,6916513876,15619339367,15000000120,639164099,2720,616778990,5479129449,5479129449,638343778]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r215,lpcd361dbae6r247,lpcd361dbae6r228,lpcd361dbae6r229,lpcd361dbae6r250,lpcd361dbae6r248,lpcd361dbae6r252,lpcd361dbae6r237],[1,30000000000,14242878132,2020868031,30000000010,361891765,954685071,533094600,6916513876,15000000120,639164099,2720,6297178429,616778990,5479129449,5479129449,638343778]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r155,lpcd361dbae6r162,lpcd361dbae6r253,lpcd361dbae6r227,lpcd361dbae6r214,lpcd361dbae6r215,lpcd361dbae6r228,lpcd361dbae6r254,lpcd361dbae6r219,lpcd361dbae6r255,lpcd361dbae6r248],[2,12748802442,29124920363,3402571963,60000000020,723783530,1066189200,445061211,954685071,13387966541,60000000000,43387966781,639169539,1233557980,62553375510,1276687556,3786933092]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r256,lpcd361dbae6r257,lpcd361dbae6r258,lpcd361dbae6r208,lpcd361dbae6r143,lpcd361dbae6r218],[12,360000000000,426079535380,10292318036,54945040308,360000000120,4342701180,6397135200,35749552588,156737513748,250109958264,70109956824,186261816912,-116151827448,52319782677,7401347880,7660125336]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r259,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r260,lpcd361dbae6r261],[4,120000000000,2467115960,12000,65054984652,120000000040,1447567060,2132378400,24250449012,73689611740,-3402571963,2553375112,144250451092,119999988000,35749552588,60000000480,24250449012]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r158,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r159,lpcd361dbae6r258,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r173,lpcd361dbae6r260,lpcd361dbae6r262],[4,120000000000,2467115960,181024472168,270329907912,130109957304,65054984652,120000000040,1447567060,2132378400,316640296172,-170914504944,29124920363,2553375112,35749552588,241024472648,170914504944]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r168,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r102,lpcd361dbae6r263,lpcd361dbae6r264,lpcd361dbae6r265,lpcd361dbae6r234],[4,120000000000,2467115960,18966473760,30313369212,34741615440,120000000040,21273881988,7237835300,39664384316,-596987095,2553375112,358209008,123253333208,1447567060,3657889840,56015497428]⟩]
private theorem lpcd361dbae6k15:FQ.allOk 16 lpcd361dbae6c15=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c16:List FQ.C:=[⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r154,lpcd361dbae6r263,lpcd361dbae6r264,lpcd361dbae6r234],[4,120000000000,2467115960,10125215208,47198100648,17856884004,120000000040,914472460,30418606588,2665473000,30519659716,194924039,2553375112,38447236776,110940964072,533094600,48275490592]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r154,lpcd361dbae6r235,lpcd361dbae6r264,lpcd361dbae6r266],[1,30000000000,616778990,15666368370,6397138200,16263746163,30000000010,228618115,7604651647,666368250,7629914929,1164786260,638343778,29999997000,13392663003,133273650,7604651647]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r157,lpcd361dbae6r243,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r172,lpcd361dbae6r267,lpcd361dbae6r173,lpcd361dbae6r234],[4,120000000000,2467115960,129774792492,65054984652,120000000040,2132378400,1447567060,174649359352,41621253732,108431221180,-6297706083,2553375112,-54649371352,40173686672,35749552588,113201791812]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r268,lpcd361dbae6r143,lpcd361dbae6r269],[60,1800000000000,289753357484,104744126044,215749557388,723073417944,252751351836,1800000000600,21713505900,31985676000,178747762940,411163934916,610246649716,-394497320328,75337096473,37006739400,38300626680]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r256,lpcd361dbae6r258,lpcd361dbae6r236,lpcd361dbae6r237,lpcd361dbae6r270],[6,180000000000,3700673940,54250470932,17874781734,25457245432,180000000060,2171350590,3198567600,17874776294,105841277028,72125213546,36062615773,-71812173801,12927449942,3830062668,53937402947]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r236,lpcd361dbae6r237,lpcd361dbae6r238,lpcd361dbae6r173,lpcd361dbae6r261],[4,120000000000,2467115960,24250463092,120000000000,65054984652,120000000040,1447567060,2132378400,119999988000,24250449012,73689611740,-3402571963,2553375112,84250450612,35749552588,24250449012]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r236,lpcd361dbae6r237,lpcd361dbae6r173,lpcd361dbae6r262],[20,600000000000,12335579800,37001864848,94497296328,241024472648,84250450612,600000000200,7237835300,10661892000,137054644972,262998137552,-131499106776,25112365491,12766875560,178747762940,131499106776]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r158,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r42,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r157,lpcd361dbae6r243,lpcd361dbae6r159,lpcd361dbae6r258,lpcd361dbae6r236,lpcd361dbae6r237,lpcd361dbae6r173,lpcd361dbae6r271],[4,120000000000,2467115960,216026316612,184786433236,19993268880,40827538956,105882523608,120000000040,2132378400,1447567060,249390036316,-137289375016,46643555721,2553375112,35749552588,138736942076]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r168,lpcd361dbae6r162,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r236,lpcd361dbae6r237,lpcd361dbae6r144,lpcd361dbae6r272],[20,600000000000,12335579800,131499161176,241024472648,84250450612,600000000200,7237835300,84250466612,94497296328,137054644972,168500841224,-131499106776,25112365491,12766875560,10661892000,131499106776]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r276,lpcd361dbae6r277,lpcd361dbae6r126,lpcd361dbae6r154,lpcd361dbae6r173],[12,360000000000,103150219296,195164953956,360000000120,103866637312,333313417836,326726427572,-53634727689,7401347880,4342701180,7660125336,305580144652,10973669520,369401790616,256849744704,85768985004]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r276,lpcd361dbae6r126,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r278,lpcd361dbae6r279],[316,9480000000000,5139343787508,9480000003160,69483230880,293856065180,2577620513924,430535231795,194902160840,44874566860,201716633848,5033856103100,7270358627192,9479999052000,2375468985852,11040373840,5148202188928]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r276,lpcd361dbae6r126,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r279],[4,120000000000,2760093460,65054984652,120000000040,914472460,3579945460,32348604636,5344999385,2467115960,533094600,2553375112,63579945940,92169607608,117239894540,30418606588,63629849072]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r276,lpcd361dbae6r280,lpcd361dbae6r126,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r279],[1,30000000000,16263746163,30000000010,2132379400,7063506450,11894673729,-434498290,616778990,133273650,638343778,17798747770,228618115,25403399417,29999997000,7604651647,6995524803]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r281,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r282,lpcd361dbae6r173,lpcd361dbae6r283],[8,240000000000,212567781660,130109969304,240000000080,1828944920,452567757660,7159890920,89409514148,422335265864,-101071893915,4934231920,1066189200,5106750224,146588837484,60837213176,319787872596]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r282,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r284,lpcd361dbae6r285],[128,3840000000000,2081759508864,3840000001280,118672632868,2860017929308,203967768868,1213974376648,238097115931,78947710720,17059027200,81708003584,736050145080,979981686692,973395410816,89409514148,3019659825932]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r281,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r282,lpcd361dbae6r173,lpcd361dbae6r286,lpcd361dbae6r283],[8,240000000000,302186082740,130109969304,240000000080,542186058740,5330946000,118672632868,535729850904,-139022501005,4934231920,1066189200,5106750224,179509846044,60837213176,1828944920,486221860316]⟩]
private theorem lpcd361dbae6k16:FQ.allOk 16 lpcd361dbae6c16=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c17:List FQ.C:=[⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r282,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r285],[4,120000000000,89409514148,65054984652,120000000040,914472460,2760093460,3579945460,32348604636,5344999385,2467115960,533094600,2553375112,28589661668,117239894540,30418606588,63629849072]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r168,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r281,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r154,lpcd361dbae6r283,lpcd361dbae6r287],[4,120000000000,65054984652,120000000040,914472460,30418606588,104126514260,3579945460,20273284160,113441741276,-19996605815,2467115960,533094600,2553375112,15873473740,37736571728,48862945828]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r168,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r264,lpcd361dbae6r275,lpcd361dbae6r154,lpcd361dbae6r272,lpcd361dbae6r285],[8,240000000000,121639704960,130109969304,240000000080,1828944920,60837213176,5520186920,-21429770748,7517885936,17837414187,4934231920,1066189200,5106750224,234479789080,28589661668,155849359812]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r288,lpcd361dbae6r289,lpcd361dbae6r275,lpcd361dbae6r126,lpcd361dbae6r154,lpcd361dbae6r276,lpcd361dbae6r290],[4,120000000000,65054984652,120000000040,17874776294,12125224506,49439162728,-3402571963,2467115960,15742397894,12125218506,6000,2553375112,95749571068,119999982000,47874793974,1447567060]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r288,lpcd361dbae6r291,lpcd361dbae6r275,lpcd361dbae6r154,lpcd361dbae6r282],[4,120000000000,50874986208,65054984652,120000000040,17874776294,81273882468,30219812756,85628339228,-10640407263,2467115960,15742397894,22981977456,723783530,2553375112,38726105532,44255859444]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r171,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r157,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r291,lpcd361dbae6r275,lpcd361dbae6r172,lpcd361dbae6r267,lpcd361dbae6r173],[4,120000000000,8132826384,65054984652,120000000040,2132378400,60000000480,15467859608,37733930604,56124432932,-10640407263,2467115960,723783530,2553375112,-99068561280,8230024308,35749552588]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r158,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r293,lpcd361dbae6r294,lpcd361dbae6r275,lpcd361dbae6r154],[4,120000000000,62489475417,3399105694,65054984652,120000000040,17874776294,26104800602,67677460812,56124432932,-10640407263,2467115960,15742397894,39880978433,723783530,2553375112,174356637033]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r274,lpcd361dbae6r143,lpcd361dbae6r156,lpcd361dbae6r295,lpcd361dbae6r296,lpcd361dbae6r275],[12,360000000000,33504203248,170439928644,195164953956,360000000120,53624328882,530439892644,146414401288,397135063800,284178663596,-53634727689,7401347880,47227193682,63821645964,4342701180,7660125336]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r229,lpcd361dbae6r246,lpcd361dbae6r264,lpcd361dbae6r218],[12,360000000000,7401347880,26344361712,265835916,195164953956,360000000120,2743417380,30418606588,229854270100,65458793992,176697611768,24931771828,167126188716,31687388649,1599283800,7660125336]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r229,lpcd361dbae6r246,lpcd361dbae6r156,lpcd361dbae6r288,lpcd361dbae6r289,lpcd361dbae6r291,lpcd361dbae6r218],[4,120000000000,2467115960,82316918892,65054984652,120000000040,17874776294,76168455324,15467859608,29503906296,56124432932,10640407263,15742397894,97197924,8132826384,723783530,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r158,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r281,lpcd361dbae6r229,lpcd361dbae6r246,lpcd361dbae6r156,lpcd361dbae6r294,lpcd361dbae6r218],[4,120000000000,2467115960,22608496984,65054984652,120000000040,17874776294,76362851172,7245713970,14499306610,14528201857,7729990469,56124432932,10640407263,15742397894,723783530,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r246,lpcd361dbae6r156,lpcd361dbae6r295,lpcd361dbae6r296,lpcd361dbae6r218],[12,360000000000,7401347880,33504203248,170439928644,195164953956,360000000120,53624328882,530439892644,146414401288,397135063800,284178663596,53634727689,47227193682,63821645964,4342701180,7660125336]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r243,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r229,lpcd361dbae6r297,lpcd361dbae6r264,lpcd361dbae6r218],[12,360000000000,7401347880,26344361712,265835916,195164953956,360000000120,2743417380,30418606588,229854270100,65458793992,176697611768,24931771828,167126188716,31687388649,1599283800,7660125336]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r229,lpcd361dbae6r297,lpcd361dbae6r156,lpcd361dbae6r288,lpcd361dbae6r289,lpcd361dbae6r291,lpcd361dbae6r218],[4,120000000000,2467115960,82316918892,65054984652,120000000040,17874776294,76168455324,15467859608,29503906296,56124432932,10640407263,15742397894,97197924,8132826384,723783530,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r158,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r281,lpcd361dbae6r229,lpcd361dbae6r297,lpcd361dbae6r156,lpcd361dbae6r294,lpcd361dbae6r218],[4,120000000000,2467115960,22608496984,65054984652,120000000040,17874776294,76362851172,7245713970,14499306610,14528201857,7729990469,56124432932,10640407263,15742397894,723783530,2553375112]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r155,lpcd361dbae6r215,lpcd361dbae6r273,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r297,lpcd361dbae6r156,lpcd361dbae6r295,lpcd361dbae6r296,lpcd361dbae6r218],[12,360000000000,7401347880,33504203248,170439928644,195164953956,360000000120,53624328882,530439892644,146414401288,397135063800,284178663596,53634727689,47227193682,63821645964,4342701180,7660125336]⟩]
private theorem lpcd361dbae6k17:FQ.allOk 16 lpcd361dbae6c17=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c18:List FQ.C:=[⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r298,lpcd361dbae6r220,lpcd361dbae6r269],[6,3700673940,44472221451,24682899083,1485063346,87374761089,10207715889,180000000060,2171350590,3198567600,17874776294,45527779269,-19359839640,25112365491,-180936608706,-180000000000,3830062668]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r221,lpcd361dbae6r222,lpcd361dbae6r269],[6,3700673940,44472221451,24682899083,1485063346,87374761089,10207715889,180000000060,2171350590,3198567600,17874776294,45527779269,-19359839640,25112365491,-120936608706,60000000000,3830062668]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r212,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r215,lpcd361dbae6r258,lpcd361dbae6r292,lpcd361dbae6r223,lpcd361dbae6r224,lpcd361dbae6r269],[6,3700673940,44472221451,24682899083,1485063346,87374761089,10207715889,180000000060,2171350590,3198567600,17874776294,45527779269,-19359839640,25112365491,936608706,180000000000,3830062668]⟩]
private theorem lpcd361dbae6k18:FQ.allOk 16 lpcd361dbae6c18=true:=by decide +kernel
@[reducible] private noncomputable def lpcd361dbae6c19:List FQ.C:=[⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r228,lpcd361dbae6r143,lpcd361dbae6r299,lpcd361dbae6r300,lpcd361dbae6r233],[30,900000000000,121911645291,22965033451,107874778694,436873805445,51038579445,900000000300,10856752950,15992838000,89373881470,205581967458,328088358309,75337096473,18503369700,49312165041,49312165041,19150313340]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r228,lpcd361dbae6r250,lpcd361dbae6r299,lpcd361dbae6r301,lpcd361dbae6r237],[30,900000000000,121911645291,22965033451,107874778694,436873805445,51038579445,900000000300,10856752950,15992838000,89373881470,205581967458,328088358309,75337096473,18503369700,49312165041,49312165041,19150313340]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r159,lpcd361dbae6r215,lpcd361dbae6r228,lpcd361dbae6r250,lpcd361dbae6r299,lpcd361dbae6r302,lpcd361dbae6r237],[30,900000000000,121911645291,22965033451,107874778694,436873805445,51038579445,900000000300,10856752950,15992838000,89373881470,205581967458,328088358309,75337096473,18503369700,49312165041,49312165041,19150313340]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r146,lpcd361dbae6r11,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r227,lpcd361dbae6r215,lpcd361dbae6r228,lpcd361dbae6r303,lpcd361dbae6r229,lpcd361dbae6r299,lpcd361dbae6r231],[18,540000000000,70494649730,76593446263,31862152186,262124283267,30623147667,540000000180,6514051770,9595702800,12545935094,123235181364,322740533794,20555221611,11102021820,24533037162,11102021820,11490188004]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r146,lpcd361dbae6r37,lpcd361dbae6r239,lpcd361dbae6r134,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r157,lpcd361dbae6r240,lpcd361dbae6r214,lpcd361dbae6r215,lpcd361dbae6r228,lpcd361dbae6r143,lpcd361dbae6r303,lpcd361dbae6r219,lpcd361dbae6r304,lpcd361dbae6r299],[30,121911645291,22965033451,107874778694,436873805445,51038579445,900000000300,10856752950,15992838000,89373881470,900000000000,328088358309,75337096473,7491831339,11011538361,1105581967458,19150313340,49312165041]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r11,lpcd361dbae6r134,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r305,lpcd361dbae6r258,lpcd361dbae6r229,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r259,lpcd361dbae6r154,lpcd361dbae6r173,lpcd361dbae6r260,lpcd361dbae6r147,lpcd361dbae6r306],[4,120000000000,2467115960,12000,65054984652,120000000040,1447567060,24250449012,24250449012,73689611740,-3402571963,2553375112,144250451092,119999988000,31484795788,60000000480,2132378400,24250449012]⟩,⟨[lpcd361dbae6r211,lpcd361dbae6r133,lpcd361dbae6r212,lpcd361dbae6r158,lpcd361dbae6r37,lpcd361dbae6r171,lpcd361dbae6r135,lpcd361dbae6r142,lpcd361dbae6r137,lpcd361dbae6r307,lpcd361dbae6r159,lpcd361dbae6r258,lpcd361dbae6r232,lpcd361dbae6r233,lpcd361dbae6r173,lpcd361dbae6r260,lpcd361dbae6r147,lpcd361dbae6r308],[4,120000000000,2467115960,181024472168,270329907912,130109957304,65054984652,120000000040,1447567060,170914504944,316640296172,-170914504944,29124920363,2553375112,31484795788,241024472648,2132378400,170914504944]⟩]
private theorem lpcd361dbae6k19:FQ.allOk 17 lpcd361dbae6c19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x141hh0u0r1:MixRules62 .psi 256 ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos ez ezr erz z0x0 z0x1 d0x3 d1x0 d2x0
     ·rcases step53 r (0) with d3x0|d3x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pos ez ezr z0x1 d0x0 d0x3 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re un ezr z0x0 z0x1 d0x3 d2x0 d3x0 d4x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 3 ζ h.q.hc h.bi h.so h.cz h.pay.pos ez ezr erz z0x0 z0x1 d0x3 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (FQ.f1 lpcd361dbae6k0 0 d1x0 d4x4)
    ·rcases step53 r (0) with d2x0|d2x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pos ut ez z0x1 d0x0 d0x3 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re un ezr z0x0 z0x1 d0x3 d2x0 d3x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 6 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 d0x3 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x3 d1x1 d3x0 d3x1 d3x5 ve vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 1 ζ h.q.hc h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 2 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 1 ζ h.q.hc h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz ut ez erz z0x0 z0x1 d0x3 d1x0 d1x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 4 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos ut ez z0x0 z0x1 d0x3 d1x0 d1x1 d1x2 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcd361dbae6k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz re ezr erz az hz.hw z0x0 d1x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 6 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.floor re ez ezr erz az hz.hw z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 7 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.pay.floor re ez ezr erz az hz.hw z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 8 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz re ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 9 ζ h.q.hc h.q.hL h.q.hv.2 h.bi re ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 11 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ez z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 13 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ez z0x0 d1x0 d1x3 d2x0 d3x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 15 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ez z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 0 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ez z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 1 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 2 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 3 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 4 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 5 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 6 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 7 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 13 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 0 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcd361dbae6k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcd361dbae6k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 1 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcd361dbae6k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 3 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.floor re av ez ezr erz hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 4 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz re av ez ezr erz hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 9 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 10 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcd361dbae6k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor re ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz re ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 2 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 3 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 10 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos um ut uk ez kwz d0x0 d0x1 d1x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f14 lpcd361dbae6k9 11 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 kz kwz d0x0 d0x1 d1x0 d1x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 6 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcd361dbae6k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 7 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 8 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 9 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcd361dbae6k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpcd361dbae6k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 10 ζ h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpcd361dbae6k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpcd361dbae6k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 5 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut uv av cm hg ie her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 6 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut uv av cm hg ie her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 7 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut uv av cm hg ie her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcd361dbae6k19 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs hL d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 8 ζ h.q.hc h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hs hL d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpcd361dbae6k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcd361dbae6k19 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 9 ζ h.q.hc h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hs wax1 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpcd361dbae6k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcd361dbae6k19 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 10 ζ h.q.hc h.bi h.so h.cz h.pay.pos um ut uv ie hk hs g0x0 wax1 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpcd361dbae6k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcd361dbae6k19 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ie hs g0x0 wax0 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcd361dbae6k19 4 ζ h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs hL lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 11 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uv ur ue cm ie hs lmu2 g0x0 y2 d0x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lpcd361dbae6k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpcd361dbae6k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 12 ζ h.q.hc h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpcd361dbae6k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lpcd361dbae6k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·exact False.elim (FQ.f2 lpcd361dbae6k1 3 d3x0 d5x0 d6x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcd361dbae6k19 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ay high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcd361dbae6k19 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ya hg high.eq wax0 d0x1 d3x0 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 d0x1 d3x0 d4x0 d5x1
         ·exact False.elim (FQ.f9 lpcd361dbae6k7 2 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d4x0 d5x2)
        ·rcases step53 k (141) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 12 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 d0x1 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d2x0 d3x0 d4x0 d5x0
       ·rcases step53 k (141) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpcd361dbae6k7 3 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d3x2 d4x0 d5x0)
         ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
          ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d3x1 d6x0)
          ·rcases step53 T (2) with d7x0|d7x0
           ·rcases splitGap53 h.q.hp (by decide) (115) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lpcd361dbae6k7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d3x2 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k15 15 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz um high.eq g0x0 wax0 d0x1 d4x0 d5x0 d6x1 d7x0 d8x0
           ·rcases splitGap53 h.q.hp (by decide) (115) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lpcd361dbae6k7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d3x2 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 0 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz h.pay.pos um high.eq g0x0 wax0 d0x1 d2x0 d5x0 d6x1 d8x0
        ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d3x1 d5x0)
         ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
          ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d3x1 d6x0)
          ·rcases step53 r (232) with d7x0|d7x0
           ·exact False.elim (FQ.f5 lpcd361dbae6k3 0 hg high.eq wax0 d3x2 d4x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um high.eq g0x0 wax0 d0x1 d2x0 d4x0 d6x1 d7x0
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpcd361dbae6k4 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 d0x1 d2x0 d2x1 d2x5 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 d0x2 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lpcd361dbae6k1 3 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcd361dbae6k14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ie g0x0 wax0 d0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 d0x2 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 d0x2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 8 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos um uv hg ie high.eq wax0 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpcd361dbae6k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 9 ζ h.q.hc h.q.hv.2 h.bi h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0
           ·exact False.elim (FQ.f6 lpcd361dbae6k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d6x4)
        ·rcases step53 p (283) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lpcd361dbae6k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 T (355) with d9x0|d9x0
             ·rcases step53 p (271) with d10x0|d10x0
              ·exact False.elim (FQ.f11 lpcd361dbae6k8 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d6x0 d9x0 d10x0)
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpcd361dbae6k6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 10 ζ h.q.hc h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d6x0 d7x0 d8x0 d9x0 d11x0
             ·rcases step53 k (212) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpcd361dbae6k6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 11 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d6x0 d7x0 d8x0 d10x0
            ·exact False.elim (FQ.f6 lpcd361dbae6k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
           ·exact False.elim (FQ.f2 lpcd361dbae6k1 4 un d4x0 d7x4)
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lpcd361dbae6k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 k (212) with d9x0|d9x0
             ·exact False.elim (FQ.f8 lpcd361dbae6k6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 12 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0
            ·exact False.elim (FQ.f6 lpcd361dbae6k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
           ·exact False.elim (FQ.f2 lpcd361dbae6k1 4 un d4x0 d7x4)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 p (304) with d6x0|d6x0
          ·rcases step53 T (340) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f11 lpcd361dbae6k8 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d8x0)
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0,d8x0]
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 13 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 14 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k16 15 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 0 ζ h.q.hc h.q.he.1 h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lpcd361dbae6k7 5 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d6x0 d7x0)
           ·rcases step53 r (172) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lpcd361dbae6k5 0 h.q.hv.1 ya hg ie lm d3x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 1 ζ h.q.hc h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d4x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 2 ζ h.q.hc h.q.he.1 h.bi h.cz h.pay.floor um ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x2 d6x0
        ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d4x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lpcd361dbae6k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f5 lpcd361dbae6k3 1 h.q.ha hg high.eq d0x1 d2x0 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·rcases step53 p (798) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lpcd361dbae6k7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 3 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d1x2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 4 ζ h.q.hc h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 5 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x2 d4x0 d4x1 d4x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 6 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lpcd361dbae6k4 4 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 9 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 10 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcd361dbae6k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 13 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 14 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k17 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k18 0 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k18 1 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpcd361dbae6k18 2 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x141hh0u0r1

section ProofsLocalPay71PriceProofG25663x225
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp1d7296caffr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp1d7296caffr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp1d7296caffr2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp1d7296caffr3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp1d7296caffr4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lp1d7296caffr5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp1d7296caffr6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lp1d7296caffr7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lp1d7296caffr8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lp1d7296caffr9:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 1)
private noncomputable def lp1d7296caffr10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 85))
private noncomputable def lp1d7296caffr11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp1d7296caffr12:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lp1d7296caffr13:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp1d7296caffr14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp1d7296caffr15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp1d7296caffr16:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp1d7296caffr17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lp1d7296caffr18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lp1d7296caffr19:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp1d7296caffr20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp1d7296caffr21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp1d7296caffr22:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp1d7296caffr23:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp1d7296caffr24:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp1d7296caffr25:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp1d7296caffr26:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp1d7296caffr27:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp1d7296caffr28:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp1d7296caffr29:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp1d7296caffr30:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp1d7296caffr31:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lp1d7296caffr32:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lp1d7296caffr33:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp1d7296caffr34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp1d7296caffr35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp1d7296caffr36:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp1d7296caffr37:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp1d7296caffr38:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp1d7296caffr39:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def lp1d7296caffr40:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp1d7296caffr41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp1d7296caffr42:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp1d7296caffr43:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lp1d7296caffr44:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp1d7296caffr45:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp1d7296caffr46:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp1d7296caffr47:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp1d7296caffr48:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp1d7296caffr49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp1d7296caffr50:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp1d7296caffr51:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp1d7296caffr52:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp1d7296caffr53:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 3))
private noncomputable def lp1d7296caffr54:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 4))
private noncomputable def lp1d7296caffr55:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 6)
private noncomputable def lp1d7296caffr56:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp1d7296caffr57:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lp1d7296caffr58:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp1d7296caffr59:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 1))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp1d7296caffr60:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lp1d7296caffr61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lp1d7296caffr62:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def lp1d7296caffr63:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp1d7296caffr64:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lp1d7296caffr65:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1d7296caffr66:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp1d7296caffr67:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp1d7296caffr68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lp1d7296caffr69:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp1d7296caffr70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lp1d7296caffr71:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp1d7296caffr72:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp1d7296caffr73:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp1d7296caffr74:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1d7296caffr75:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp1d7296caffr76:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp1d7296caffr77:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp1d7296caffr78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp1d7296caffr79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp1d7296caffr80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp1d7296caffr81:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lp1d7296caffr82:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp1d7296caffr83:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp1d7296caffr84:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp1d7296caffr85:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp1d7296caffr86:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lp1d7296caffr87:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lp1d7296caffr88:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp1d7296caffr89:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp1d7296caffr90:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp1d7296caffr91:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lp1d7296caffr92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lp1d7296caffr93:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lp1d7296caffr94:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp1d7296caffr95:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lp1d7296caffr96:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp1d7296caffr97:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp1d7296caffr98:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp1d7296caffr99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lp1d7296caffr100:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp1d7296caffr101:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp1d7296caffr102:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 5)) (.v 6)
private noncomputable def lp1d7296caffr103:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def lp1d7296caffr104:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 7)) (.v 4)) (.v 8))
private noncomputable def lp1d7296caffr105:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 7)) (.mul (4) (.v 8))) (.mul (2) (.v 5))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp1d7296caffr106:FQ.R:=.eq (.v 7) (.k 256)
private noncomputable def lp1d7296caffr107:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 8)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def lp1d7296caffr108:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 8)
private noncomputable def lp1d7296caffr109:FQ.R:=.le (.v 6) (.k 279)
private noncomputable def lp1d7296caffr110:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp1d7296caffr111:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (30000003000) (.v 2))) (.mul (4697176312) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-25302831688) (.v 6))) (.mul (4697168312) (.sub (.v 7) (.v 5)))) (.mul (7901960887) (.v 8))) (.mul (1734858916) (.v 9))) (.mul (2555585897) (.v 10))) (.mul (4569934949) (.v 11))) (.mul (1979813909) (.v 12))) (.mul (1709652289) (.v 13))) (.mul (254636856) (.v 14))) (.mul (761655808) (.v 15))) (.k 0)
private noncomputable def lp1d7296caffr112:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp1d7296caffr113:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp1d7296caffr114:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp1d7296caffr115:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp1d7296caffr116:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp1d7296caffr117:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp1d7296caffr118:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp1d7296caffr119:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp1d7296caffr120:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp1d7296caffr121:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp1d7296caffr122:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp1d7296caffr123:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp1d7296caffr124:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp1d7296caffr125:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp1d7296caffr126:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp1d7296caffr127:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr128:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp1d7296caffr129:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp1d7296caffr130:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp1d7296caffr131:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp1d7296caffr132:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp1d7296caffr133:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp1d7296caffr134:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr135:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp1d7296caffr136:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1d7296caffr137:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp1d7296caffr138:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lp1d7296caffr139:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp1d7296caffr140:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp1d7296caffr141:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp1d7296caffr142:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lp1d7296caffr143:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp1d7296caffr144:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp1d7296caffr145:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp1d7296caffr146:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp1d7296caffr147:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp1d7296caffr148:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lp1d7296caffr149:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lp1d7296caffr150:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1d7296caffr151:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lp1d7296caffr152:FQ.R:=.le (.v 3) (.k 63)
private noncomputable def lp1d7296caffr153:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp1d7296caffr154:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp1d7296caffr155:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def lp1d7296caffr156:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp1d7296caffr157:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1d7296caffr158:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp1d7296caffr159:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp1d7296caffr160:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp1d7296caffr161:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr162:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp1d7296caffr163:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp1d7296caffr164:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp1d7296caffr165:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp1d7296caffr166:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp1d7296caffr167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp1d7296caffr168:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp1d7296caffr169:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp1d7296caffr170:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp1d7296caffr171:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr172:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp1d7296caffr173:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp1d7296caffr174:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp1d7296caffr175:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp1d7296caffr176:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp1d7296caffr177:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp1d7296caffr178:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp1d7296caffr179:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr180:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr181:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp1d7296caffr183:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def lp1d7296caffr184:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1d7296caffr185:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lp1d7296caffr186:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp1d7296caffr187:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp1d7296caffr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (30000003000) (.v 2))) (.mul (4697176312) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-25302831688) (.v 6))) (.mul (4697168312) (.sub (.v 7) (.v 5)))) (.mul (7901960887) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1734858916) (.v 9))) (.mul (2555585897) (.v 10))) (.mul (-26764775334) (.v 11))) (.mul (4569934949) (.v 12))) (.mul (1979813909) (.v 13))) (.mul (1709652289) (.v 14))) (.mul (254636856) (.v 15))) (.mul (761655808) (.v 16))) (.k 0)
private noncomputable def lp1d7296caffr189:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp1d7296caffr190:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp1d7296caffr191:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp1d7296caffr192:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr193:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp1d7296caffr194:FQ.R:=.le (.mul (-6) (.k 256)) (.v 16)
private noncomputable def lp1d7296caffr195:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp1d7296caffr196:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp1d7296caffr197:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp1d7296caffr198:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp1d7296caffr199:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp1d7296caffr200:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp1d7296caffr201:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp1d7296caffr202:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1d7296caffr203:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def lp1d7296caffr204:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp1d7296caffr205:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp1d7296caffr206:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp1d7296caffr207:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp1d7296caffr208:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lp1d7296caffr209:FQ.R:=.le (.mul (9) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr210:FQ.R:=.le (.mul (15) (.k 256)) (.v 16)
private noncomputable def lp1d7296caffr211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp1d7296caffr212:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr213:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def lp1d7296caffr214:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1d7296caffr215:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp1d7296caffr216:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp1d7296caffr217:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp1d7296caffr218:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp1d7296caffr219:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lp1d7296caffr220:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp1d7296caffr221:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp1d7296caffr222:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp1d7296caffr223:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp1d7296caffr224:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp1d7296caffr225:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lp1d7296caffr226:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp1d7296caffr227:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1d7296caffr228:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1d7296caffr229:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lp1d7296caffr230:FQ.R:=.le (.mul (-5) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr231:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp1d7296caffr232:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp1d7296caffr233:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp1d7296caffr234:FQ.R:=.le (.mul (2) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr235:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp1d7296caffr236:FQ.R:=.le (.mul (0) (.k 256)) (.v 16)
private noncomputable def lp1d7296caffr237:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lp1d7296caffr238:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp1d7296caffr239:FQ.R:=.le (.mul (3) (.k 256)) (.v 16)
private noncomputable def lp1d7296caffr240:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp1d7296caffr241:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp1d7296caffr242:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp1d7296caffr243:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr244:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp1d7296caffr245:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp1d7296caffr246:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr247:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp1d7296caffr248:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp1d7296caffr249:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp1d7296caffr250:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp1d7296caffr251:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1d7296caffr252:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lp1d7296caffr253:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def lp1d7296caffr254:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp1d7296caffr255:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1d7296caffr256:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def lp1d7296caffr257:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp1d7296caffr258:FQ.R:=.le (.mul (4) (.add (.k 85) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1d7296caffr259:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp1d7296caffr260:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp1d7296caffr261:FQ.R:=.le (.v 9) (.k 279)
private noncomputable def lp1d7296caffr262:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 88))
private noncomputable def lp1d7296caffr263:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp1d7296caffr264:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 10)
private noncomputable def lp1d7296caffr265:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lp1d7296caffr266:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1d7296caffr267:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lp1d7296caffr268:FQ.R:=.le (.add (.k 279) (.k 1)) (.v 9)
private noncomputable def lp1d7296caffr269:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1d7296caffr270:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp1d7296caffr271:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr272:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lp1d7296caffr273:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp1d7296caffr274:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr275:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def lp1d7296caffr276:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp1d7296caffr277:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def lp1d7296caffr278:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp1d7296caffr279:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr280:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp1d7296caffr281:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1d7296caffr282:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp1d7296caffr283:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp1d7296caffr284:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp1d7296caffr285:FQ.R:=.le (.mul (-8) (.k 256)) (.v 15)
private noncomputable def lp1d7296caffr286:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1d7296caffr287:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp1d7296caffr288:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def lp1d7296caffr289:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp1d7296caffr290:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp1d7296caffr291:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def lp1d7296caffr292:FQ.R:=.le (.v 18) (.mul (2) (.k 256))
private noncomputable def lp1d7296caffr293:FQ.R:=.le (.v 18) (.mul (3) (.k 256))
private noncomputable def lp1d7296caffr294:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def lp1d7296caffr295:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp1d7296caffr296:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp1d7296caffr297:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp1d7296caffr298:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lp1d7296caffr299:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp1d7296caffr300:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp1d7296caffr301:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp1d7296caffr302:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp1d7296caffr303:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lp1d7296caffr304:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def lp1d7296caffr305:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lp1d7296caffr306:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lp1d7296caffr307:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp1d7296caffr308:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lp1d7296caffr309:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lp1d7296caffr310:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp1d7296caffr311:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def lp1d7296caffc0:List FQ.C:=[⟨[lp1d7296caffr0,lp1d7296caffr1],[1,1]⟩,⟨[lp1d7296caffr1,lp1d7296caffr0],[1,1]⟩,⟨[lp1d7296caffr2,lp1d7296caffr3],[1,1]⟩]
private theorem lp1d7296caffk0:FQ.allOk 1 lp1d7296caffc0=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc1:List FQ.C:=[⟨[lp1d7296caffr4,lp1d7296caffr5,lp1d7296caffr6],[4,1,1]⟩,⟨[lp1d7296caffr4,lp1d7296caffr5,lp1d7296caffr7],[4,1,1]⟩,⟨[lp1d7296caffr4,lp1d7296caffr5,lp1d7296caffr8],[4,1,1]⟩,⟨[lp1d7296caffr1,lp1d7296caffr9,lp1d7296caffr10],[2,1,1]⟩,⟨[lp1d7296caffr11,lp1d7296caffr12,lp1d7296caffr13],[2,1,1]⟩]
private theorem lp1d7296caffk1:FQ.allOk 2 lp1d7296caffc1=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc2:List FQ.C:=[⟨[lp1d7296caffr14,lp1d7296caffr15],[1,1]⟩,⟨[lp1d7296caffr16,lp1d7296caffr17],[1,1]⟩,⟨[lp1d7296caffr18,lp1d7296caffr19],[1,1]⟩,⟨[lp1d7296caffr19,lp1d7296caffr18],[1,1]⟩,⟨[lp1d7296caffr20,lp1d7296caffr21,lp1d7296caffr22,lp1d7296caffr23],[3,1,1,2]⟩]
private theorem lp1d7296caffk2:FQ.allOk 3 lp1d7296caffc2=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc3:List FQ.C:=[⟨[lp1d7296caffr11,lp1d7296caffr24,lp1d7296caffr25,lp1d7296caffr26,lp1d7296caffr27,lp1d7296caffr28],[2,2,-1,1,1,4]⟩]
private theorem lp1d7296caffk3:FQ.allOk 5 lp1d7296caffc3=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc4:List FQ.C:=[⟨[lp1d7296caffr11,lp1d7296caffr29,lp1d7296caffr30,lp1d7296caffr31,lp1d7296caffr32],[4,4,4,1,4]⟩,⟨[lp1d7296caffr20,lp1d7296caffr33,lp1d7296caffr34,lp1d7296caffr35,lp1d7296caffr36,lp1d7296caffr37,lp1d7296caffr38],[5,3,3,3,4,1,6]⟩,⟨[lp1d7296caffr11,lp1d7296caffr33,lp1d7296caffr39,lp1d7296caffr40,lp1d7296caffr41,lp1d7296caffr42,lp1d7296caffr43],[3,3,4,3,1,2,8]⟩,⟨[lp1d7296caffr20,lp1d7296caffr33,lp1d7296caffr34,lp1d7296caffr44,lp1d7296caffr45,lp1d7296caffr46,lp1d7296caffr47],[5,3,3,4,1,3,6]⟩,⟨[lp1d7296caffr20,lp1d7296caffr33,lp1d7296caffr48,lp1d7296caffr49,lp1d7296caffr50,lp1d7296caffr51],[2,1,1,1,-3,1]⟩]
private theorem lp1d7296caffk4:FQ.allOk 6 lp1d7296caffc4=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc5:List FQ.C:=[⟨[lp1d7296caffr11,lp1d7296caffr33,lp1d7296caffr52,lp1d7296caffr53,lp1d7296caffr54,lp1d7296caffr55,lp1d7296caffr56,lp1d7296caffr57],[3,1,3,1,2,2,6,4]⟩,⟨[lp1d7296caffr11,lp1d7296caffr58,lp1d7296caffr59,lp1d7296caffr60,lp1d7296caffr61,lp1d7296caffr62,lp1d7296caffr63,lp1d7296caffr64],[26,2,12,40,-15,6,66,60]⟩]
private theorem lp1d7296caffk5:FQ.allOk 7 lp1d7296caffc5=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc6:List FQ.C:=[⟨[lp1d7296caffr11,lp1d7296caffr33,lp1d7296caffr34,lp1d7296caffr35,lp1d7296caffr65,lp1d7296caffr66,lp1d7296caffr67,lp1d7296caffr68,lp1d7296caffr69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp1d7296caffr11,lp1d7296caffr33,lp1d7296caffr34,lp1d7296caffr35,lp1d7296caffr65,lp1d7296caffr66,lp1d7296caffr67,lp1d7296caffr70,lp1d7296caffr69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp1d7296caffr11,lp1d7296caffr33,lp1d7296caffr34,lp1d7296caffr35,lp1d7296caffr65,lp1d7296caffr66,lp1d7296caffr67,lp1d7296caffr71,lp1d7296caffr69],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp1d7296caffr11,lp1d7296caffr72,lp1d7296caffr73,lp1d7296caffr35,lp1d7296caffr74,lp1d7296caffr75,lp1d7296caffr76,lp1d7296caffr77,lp1d7296caffr78],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1d7296caffr11,lp1d7296caffr72,lp1d7296caffr73,lp1d7296caffr35,lp1d7296caffr74,lp1d7296caffr75,lp1d7296caffr76,lp1d7296caffr77,lp1d7296caffr79],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1d7296caffr11,lp1d7296caffr72,lp1d7296caffr73,lp1d7296caffr35,lp1d7296caffr74,lp1d7296caffr75,lp1d7296caffr77,lp1d7296caffr80,lp1d7296caffr81],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lp1d7296caffr11,lp1d7296caffr72,lp1d7296caffr82,lp1d7296caffr83,lp1d7296caffr84,lp1d7296caffr85,lp1d7296caffr86,lp1d7296caffr87],[12,8,4,4,12,8,-3,12]⟩,⟨[lp1d7296caffr88,lp1d7296caffr89,lp1d7296caffr90,lp1d7296caffr91,lp1d7296caffr92,lp1d7296caffr93,lp1d7296caffr94,lp1d7296caffr95,lp1d7296caffr96],[5,5,11,54,-10,1,27,5,210]⟩]
private theorem lp1d7296caffk6:FQ.allOk 8 lp1d7296caffc6=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc7:List FQ.C:=[⟨[lp1d7296caffr20,lp1d7296caffr33,lp1d7296caffr73,lp1d7296caffr35,lp1d7296caffr36,lp1d7296caffr97,lp1d7296caffr98,lp1d7296caffr99,lp1d7296caffr100,lp1d7296caffr101],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp1d7296caffr11,lp1d7296caffr102,lp1d7296caffr103,lp1d7296caffr104,lp1d7296caffr105,lp1d7296caffr106,lp1d7296caffr107,lp1d7296caffr108,lp1d7296caffr109,lp1d7296caffr110],[210,5,210,5,11,54,-10,1,5,183]⟩]
private theorem lp1d7296caffk7:FQ.allOk 9 lp1d7296caffc7=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc8:List FQ.C:=[⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr117,lp1d7296caffr118,lp1d7296caffr119,lp1d7296caffr120,lp1d7296caffr121,lp1d7296caffr122,lp1d7296caffr123,lp1d7296caffr124,lp1d7296caffr125],[3,23705882661,108788702248,4697197312,13709804847,5204576748,7666757691,24000,9394331624,66514148440,9394346624,14091504936,5939441727,5128956867,763910568,2284967424]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr117,lp1d7296caffr118,lp1d7296caffr119,lp1d7296caffr120,lp1d7296caffr121,lp1d7296caffr122,lp1d7296caffr123,lp1d7296caffr124,lp1d7296caffr126,lp1d7296caffr127],[3,23705882661,108788702248,4697197312,5204576748,7666757691,24000,9394331624,66514148440,9394346624,14091504936,5939441727,5128956867,763910568,13709804847,2284967424]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr129,lp1d7296caffr114,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr121,lp1d7296caffr131,lp1d7296caffr132,lp1d7296caffr133,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr136],[1,7901960887,1979813909,20605650376,30000003000,8000,4569934949,1734858916,17348588156,9394344624,410383510,254636856,1709652289,761655808,14793002259,25302831688]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr129,lp1d7296caffr114,lp1d7296caffr115,lp1d7296caffr121,lp1d7296caffr131,lp1d7296caffr132,lp1d7296caffr133,lp1d7296caffr134,lp1d7296caffr137,lp1d7296caffr110,lp1d7296caffr136],[1,7901960887,1979813909,20605650376,30000003000,8000,4569934949,1734858916,9394344624,410383510,254636856,1709652289,761655808,2555585897,34697176312,25302831688]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr139,lp1d7296caffr73,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr117,lp1d7296caffr141,lp1d7296caffr121,lp1d7296caffr131,lp1d7296caffr132,lp1d7296caffr126,lp1d7296caffr127],[1,7901960887,1979813909,1709652289,20605650376,34697184312,1734858916,29585996518,2555585897,8000,4697181312,34697176312,6736091432,254636856,4569934949,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr139,lp1d7296caffr73,lp1d7296caffr114,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr117,lp1d7296caffr141,lp1d7296caffr121,lp1d7296caffr132,lp1d7296caffr142,lp1d7296caffr143],[1,7901960887,1979813909,1709652289,20605650376,34697184312,4569934949,1734858916,29585996518,2555585897,8000,4697181312,34697176312,254636856,6736091432,761655808]⟩]
private theorem lp1d7296caffk8:FQ.allOk 16 lp1d7296caffc8=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc9:List FQ.C:=[⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr145,lp1d7296caffr114,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr147,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr150,lp1d7296caffr134,lp1d7296caffr151,lp1d7296caffr152],[2,15803921774,3959627818,3419304578,193289383704,513092921840,4290443809,9139869898,26116286686,200430171234,13058145351,-41636610480,509273712,3469717832,1523311616,8767699534,18363376016]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr145,lp1d7296caffr114,lp1d7296caffr153,lp1d7296caffr154,lp1d7296caffr119,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr149,lp1d7296caffr150,lp1d7296caffr134,lp1d7296caffr155],[4,31607843548,7919255636,6838609156,35950484500,256132718401,7208439813,18279739796,4383849767,9953339439,56910348519,13231239721,49858443760,1018547424,2555585897,3046623232,156082939264]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr145,lp1d7296caffr114,lp1d7296caffr153,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr134,lp1d7296caffr157],[1,7901960887,1979813909,1709652289,12043344479,145821575890,44598938388,12964738389,1734858916,4569934949,1734858916,14793002259,20818314992,-4644011910,254636856,761655808,2555585897]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr145,lp1d7296caffr153,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr150,lp1d7296caffr126,lp1d7296caffr127],[4,31607843548,7919255636,6838609156,178508258663,744288215071,99172590745,13525165101,17161779252,4383849767,56616423139,205941383024,-39020734816,1018547424,2555585897,18279739796,3046623232]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr154,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr147,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr150,lp1d7296caffr134],[12,94823530644,23757766908,20515827468,479655576418,2285470794225,402730166643,54839219388,76667552814,54847940196,668188579188,27423982146,-134597603516,3055642272,4383849767,7666757691,9139869696]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr154,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr147,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr150,lp1d7296caffr126,lp1d7296caffr127],[12,94823530644,23757766908,20515827468,479655576418,2285470794225,402730166643,76667552814,54847940196,668188579188,27423982146,-134597603516,3055642272,4383849767,7666757691,54839219388,9139869696]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr160,lp1d7296caffr134],[3,23705882661,5939441727,5128956867,239410554408,82176344924,52045761456,13709804847,78068675220,52045764468,67234200484,-46894361134,763910568,1734858916,44379006777,104091558960,2284967424]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr160,lp1d7296caffr126,lp1d7296caffr127],[3,23705882661,5939441727,5128956867,239410554408,82176344924,52045761456,78068675220,52045764468,67234200484,-46894361134,763910568,1734858916,44379006777,104091558960,13709804847,2284967424]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr161,lp1d7296caffr134,lp1d7296caffr162],[1,7901960887,1979813909,1709652289,31080091082,140523596196,23780631396,17348587152,4569934949,17348588156,52045775480,-9848588658,254636856,14793002259,867429458,761655808,8674294580]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr153,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr163],[9,71117647983,17818325181,15386870601,631029708060,1342780996904,292094339808,41129414541,78068645196,1004,156137293404,468411961248,-88637294910,2291731704,133137020331,6854902272,7806864620]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr164,lp1d7296caffr165],[1,7901960887,1979813909,1709652289,720052052,53780630396,23780627396,26022885732,4569934949,17348593160,17348588156,-9848588658,254636856,14793002259,761655808,433714929,433714529]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr166,lp1d7296caffr134,lp1d7296caffr167],[1,7901960887,1979813909,1709652289,44091532952,114500712456,32454925976,4337145282,4569934949,17348588156,26022891740,-9848588658,254636856,14793002259,13011441870,761655808,867429458]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr168],[3,23705882661,5939441727,5128956867,62880242216,291456369888,97364777928,52045761456,13709804847,17348589160,52045764468,52045791480,-29545765974,763910568,44379006777,2284967424,433714729]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr169],[6,47411765322,11878883454,10257913734,160457662752,652307096416,194729555856,104091522912,27419609694,17348589160,104091528936,138788761280,-59091531948,1527821136,88758013554,4569934848,433714729]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr161,lp1d7296caffr126,lp1d7296caffr127],[15,118529413305,29697208635,25644784335,466201333600,2237968361640,486823919760,130114388580,260228822340,780686602080,-147728824850,3819552840,1004,221895033885,13011440364,68549024235,11424837120]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr170,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr172,lp1d7296caffr162],[10,79019608870,19798139090,17096522890,335107549140,607097935235,45699349490,42000564205,173485881560,44845126880,-98485886580,2546368560,147930022590,5945157849,7616558080,2729136731,205646102780]⟩]
private theorem lp1d7296caffk9:FQ.allOk 17 lp1d7296caffc9=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc10:List FQ.C:=[⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr163],[5,39509804435,9899069545,8548261445,350572052085,745989413720,162274624860,22849674745,43371477920,86742940780,260228857320,-49242943290,1273184280,73965011295,251,3808279040,4337147039]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr167],[1,7901960887,1979813909,1709652289,15900075567,88477828716,23780631396,26022881732,4569934949,17348588156,17348597160,-9848588658,254636856,14793002259,433714729,761655808,433714729]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr173,lp1d7296caffr174,lp1d7296caffr162],[25,197549022175,49495347725,42741307225,910800930900,1518001801300,114248373725,433714703900,160800855900,-246214716450,6365921400,369825056475,7152086288,19041395200,3690786937,10842863225,433714829000]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr173,lp1d7296caffr163],[5,39509804435,9899069545,8548261445,350572058360,745989413720,162274624860,22849674745,43371477920,86742940780,260228857320,-49242943290,1273184280,73965011295,3808279040,251,4337147039]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr165],[1,7901960887,1979813909,1709652289,18068649212,97152123296,32454925976,17348587152,4569934949,8674294580,17348588156,17348597160,-9848588658,254636856,14793002259,761655808,867429458]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr175],[1,7901960887,1979813909,1709652289,15900075567,88477828716,23780631396,26022881732,4569934949,17348588156,17348597160,-9848588658,254636856,14793002259,433714729,761655808,433714729]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr170,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr176,lp1d7296caffr162],[6,47411765322,11878883454,10257913734,227266513996,342175710690,27419609694,4796140462,104091528936,47266495996,-59091531948,1527821136,88758013554,2602289574,4569934848,433714529,95417268380]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr177,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr163],[5,39509804435,9899069545,8548261445,90343194765,225531699080,162274624860,22849674745,43371477920,86742940780,260228857320,-49242943290,1273184280,73965011295,251,3808279040,4337147039]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr170,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr134,lp1d7296caffr178,lp1d7296caffr162],[14,110627452418,27717394726,23935132046,510048521304,776724265160,63979089286,56008162408,242880234184,90048479304,-137880241212,3564915984,207102031626,6939438064,10663181312,433714529,225531723080]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr178,lp1d7296caffr163],[30,237058826610,59394417270,51289568670,2103432350160,4475936582720,973647779280,137098048470,260228817320,520457644680,1561373164000,-295457659740,7639105680,443790067770,22849674240,251,26022880728]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr126,lp1d7296caffr127],[9,71117647983,17818325181,15386870601,510048545304,47020213432,260228843328,130114466700,156137293404,193028304872,-79963007342,2291731704,1734858116,133137020331,5204577948,41129414541,6854902272]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr166,lp1d7296caffr179,lp1d7296caffr134],[1,7901960887,1979813909,1709652289,5057207342,114500712456,32454925976,4337145282,4569934949,17348588156,26022891740,-9848588658,254636856,14793002259,13011441870,867429458,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr166,lp1d7296caffr179,lp1d7296caffr126,lp1d7296caffr127],[1,7901960887,1979813909,1709652289,5057207342,114500712456,32454925976,4337145282,17348588156,26022891740,-9848588658,254636856,14793002259,13011441870,867429458,4569934949,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr134,lp1d7296caffr172,lp1d7296caffr162],[20,158039217740,39596278180,34193045780,421337288755,1026924569220,1298196998880,91398698980,346971763120,327496567720,-196971773160,5092737120,295860045180,5945157849,15233116160,11403431311,589646941030]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr134,lp1d7296caffr163],[5,39509804435,9899069545,8548261445,350572000630,745989338420,162274624860,22849674745,43371508040,86742940780,260228817160,-49242943290,1273184280,73965011295,502,3808279040,4337146788]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr134,lp1d7296caffr167],[11,86921569757,21777952999,18806175179,341881001902,1181439185796,330981301996,190834458672,50269284439,190834469716,260228925400,-108334475238,2801005416,162723024849,2602288374,8378213888,6939435664]⟩]
private theorem lp1d7296caffk10:FQ.allOk 17 lp1d7296caffc10=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc11:List FQ.C:=[⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr173,lp1d7296caffr174,lp1d7296caffr162],[1,7901960887,1979813909,1709652289,720052052,36432037236,6432034236,60720072052,4569934949,17348588156,-9848588658,254636856,14793002259,761655808,433714929,433714529,17348593160]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr177,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr168],[3,23705882661,5939441727,5128956867,10834450736,187364786928,97364777928,52045761456,13709804847,17348589160,52045764468,52045791480,-29545765974,763910568,44379006777,2284967424,433714729]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr134,lp1d7296caffr175],[11,86921569757,21777952999,18806175179,341881001902,1181439185796,330981301996,190834458672,50269284439,190834469716,260228925400,-108334475238,2801005416,162723024849,2602288374,8378213888,6939435664]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr134,lp1d7296caffr176,lp1d7296caffr162],[12,94823530644,23757766908,20515827468,463207326572,72813555586,728640896624,54839219388,208183057872,30393734986,-118183063896,3055642272,177516027108,2602289574,9139869696,1301143987,260228925400]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr134,lp1d7296caffr176,lp1d7296caffr163],[15,118529413305,29697208635,25644784335,1051716165040,2237968271280,486823889640,68549024235,130114413680,260228822340,780686571960,-147728829870,3819552840,221895033885,11424837120,251,13011440364]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr134,lp1d7296caffr178,lp1d7296caffr162],[2,15803921774,3959627818,3419304578,72864074472,4962619336,128112682704,9139869898,34697176312,7901449136,-19697177316,509273712,29586004518,533802928,1523311616,100087999,46707754200]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr126,lp1d7296caffr127],[15,118529413305,29697208635,25644784335,1040915433600,263418682760,260228807280,338297596620,260228822340,327496705840,-121705950130,3819552840,5204575948,221895033885,5204577948,68549024235,11424837120]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr134,lp1d7296caffr172,lp1d7296caffr162],[5,39509804435,9899069545,8548261445,63222787425,227005353060,364183635380,22849674745,86742940780,62056949100,-49242943290,1273184280,73965011295,1981719283,3808279040,2355428007,162274629880]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr134,lp1d7296caffr163],[5,39509804435,9899069545,8548261445,350572010670,745989363520,162274629880,22849674745,43371503020,86742940780,260228827200,-49242943290,1273184280,73965011295,502,3808279040,4337146788]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr134,lp1d7296caffr167],[5,39509804435,9899069545,8548261445,161906176345,572503562280,162274629880,86742935760,22849674745,86742940780,130114458700,-49242943290,1273184280,73965011295,1301144187,3808279040,3036003103]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr170,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr134,lp1d7296caffr174,lp1d7296caffr162],[1,7901960887,1979813909,1709652289,36432037236,69317874770,4569934949,76495862,17348588156,6432034236,-9848588658,254636856,14793002259,289143286,761655808,578286172,26022891740]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr134,lp1d7296caffr175],[5,39509804435,9899069545,8548261445,161906176345,572503562280,162274629880,86742935760,22849674745,86742940780,130114458700,-49242943290,1273184280,73965011295,1301144187,3808279040,3036003103]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr134,lp1d7296caffr176,lp1d7296caffr162],[3,23705882661,5939441727,5128956867,115078973428,11336235854,196617388456,13709804847,52045764468,13742728574,-29545765974,763910568,44379006777,867429858,2284967424,289143086,72285813500]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr134,lp1d7296caffr178,lp1d7296caffr162],[10,79019608870,19798139090,17096522890,364320372360,2126472240,693943706320,45699349490,173485881560,62193870120,-98485886580,2546368560,147930022590,3469719032,7616558080,433714629,260228917400]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr148,lp1d7296caffr149,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr126,lp1d7296caffr127],[1,7901960887,1979813909,1709652289,71129221556,19440676443,17348587152,26022891740,17348588156,21688542113,-8402873228,254636856,289143086,14793002259,433714829,4569934949,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr153,lp1d7296caffr154,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr150,lp1d7296caffr127],[4,31607843548,7919255636,6838609156,152765589785,709964656567,99172590745,39267833979,18279739796,4383849767,17161779252,30873754261,205941383024,-39020734816,1018547424,2555585897,3046623232]⟩]
private theorem lp1d7296caffk11:FQ.allOk 17 lp1d7296caffc11=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc12:List FQ.C:=[⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr154,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr147,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr158,lp1d7296caffr150,lp1d7296caffr127],[12,94823530644,23757766908,20515827468,479655576418,2285470794225,402730166643,54839219388,76667552814,54847940196,668188579188,27423982146,-134597603516,3055642272,4383849767,7666757691,9139869696]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr160,lp1d7296caffr127],[3,23705882661,5939441727,5128956867,239410554408,82176344924,52045761456,13709804847,78068675220,52045764468,67234200484,-46894361134,763910568,1734858916,44379006777,104091558960,2284967424]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr161,lp1d7296caffr127],[15,118529413305,29697208635,25644784335,466201333600,2237968361640,486823919760,68549024235,130114388580,260228822340,780686602080,-147728824850,3819552840,1004,221895033885,13011440364,11424837120]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr127],[9,71117647983,17818325181,15386870601,510048545304,47020213432,260228843328,41129414541,130114466700,156137293404,193028304872,-79963007342,2291731704,1734858116,133137020331,5204577948,6854902272]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr135,lp1d7296caffr166,lp1d7296caffr179,lp1d7296caffr127],[1,7901960887,1979813909,1709652289,5057207342,114500712456,32454925976,4337145282,4569934949,17348588156,26022891740,-9848588658,254636856,14793002259,13011441870,867429458,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr127],[15,118529413305,29697208635,25644784335,1040915433600,263418682760,260228807280,68549024235,338297596620,260228822340,327496705840,-121705950130,3819552840,5204575948,221895033885,5204577948,11424837120]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr182,lp1d7296caffr183,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr127],[1,7901960887,1979813909,1709652289,71129221556,19440676443,17348587152,4569934949,26022891740,17348588156,21688542113,-8402873228,254636856,289143086,14793002259,433714829,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr153,lp1d7296caffr154,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr150,lp1d7296caffr127],[4,31607843548,7919255636,6838609156,152765589785,709964656567,99172590745,39267833979,18279739796,4383849767,17161779252,30873754261,205941383024,39020734816,1018547424,2555585897,3046623232]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr154,lp1d7296caffr120,lp1d7296caffr146,lp1d7296caffr147,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr158,lp1d7296caffr150,lp1d7296caffr127],[12,94823530644,23757766908,20515827468,479655576418,2285470794225,402730166643,54839219388,76667552814,54847940196,668188579188,27423982146,134597603516,3055642272,4383849767,7666757691,9139869696]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr160,lp1d7296caffr127],[3,23705882661,5939441727,5128956867,239410554408,82176344924,52045761456,13709804847,78068675220,52045764468,67234200484,46894361134,763910568,1734858916,44379006777,104091558960,2284967424]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr161,lp1d7296caffr127],[15,118529413305,29697208635,25644784335,466201333600,2237968361640,486823919760,68549024235,130114388580,260228822340,780686602080,147728824850,3819552840,1004,221895033885,13011440364,11424837120]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr171,lp1d7296caffr127],[9,71117647983,17818325181,15386870601,510048545304,47020213432,260228843328,41129414541,130114466700,156137293404,193028304872,79963007342,2291731704,1734858116,133137020331,5204577948,6854902272]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr130,lp1d7296caffr146,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr135,lp1d7296caffr166,lp1d7296caffr179,lp1d7296caffr127],[1,7901960887,1979813909,1709652289,5057207342,114500712456,32454925976,4337145282,4569934949,17348588156,26022891740,9848588658,254636856,14793002259,13011441870,867429458,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr180,lp1d7296caffr127],[15,118529413305,29697208635,25644784335,1040915433600,263418682760,260228807280,68549024235,338297596620,260228822340,327496705840,121705950130,3819552840,5204575948,221895033885,5204577948,11424837120]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr138,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr113,lp1d7296caffr114,lp1d7296caffr159,lp1d7296caffr130,lp1d7296caffr141,lp1d7296caffr184,lp1d7296caffr185,lp1d7296caffr158,lp1d7296caffr135,lp1d7296caffr181,lp1d7296caffr127],[1,7901960887,1979813909,1709652289,71129221556,19440676443,17348587152,4569934949,26022891740,17348588156,21688542113,8402873228,254636856,289143086,14793002259,433714829,761655808]⟩,⟨[lp1d7296caffr111,lp1d7296caffr112,lp1d7296caffr128,lp1d7296caffr139,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr114,lp1d7296caffr115,lp1d7296caffr117,lp1d7296caffr131,lp1d7296caffr132,lp1d7296caffr133,lp1d7296caffr134,lp1d7296caffr150,lp1d7296caffr186,lp1d7296caffr187,lp1d7296caffr136],[4,31607843548,7919255636,756409959,89332949236,120000012000,18279739796,4383849767,153335185820,5025118901,1018547424,6838609156,3046623232,2555585897,40102339542,12777929485,87676987308]⟩]
private theorem lp1d7296caffk12:FQ.allOk 17 lp1d7296caffc12=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc13:List FQ.C:=[⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr190,lp1d7296caffr126,lp1d7296caffr191,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr193,lp1d7296caffr124,lp1d7296caffr194],[3,5939441727,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,23705882661,151594630531,14091519936,-3522878234,763910568,104091536936,5128956867,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr193,lp1d7296caffr196,lp1d7296caffr197,lp1d7296caffr194],[3,5939441727,5128956867,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,14091519936,-3522878234,763910568,104091536936,151594630531,-23705882661,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr193,lp1d7296caffr198,lp1d7296caffr199,lp1d7296caffr194],[3,5939441727,5128956867,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,14091519936,-3522878234,763910568,104091536936,-143692669644,7901960887,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr193,lp1d7296caffr200,lp1d7296caffr201,lp1d7296caffr194],[3,5939441727,5128956867,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,14091519936,-3522878234,763910568,104091536936,127888747870,23705882661,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr190,lp1d7296caffr126,lp1d7296caffr191,lp1d7296caffr202,lp1d7296caffr203,lp1d7296caffr123,lp1d7296caffr194,lp1d7296caffr193],[3,5128956867,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,23705882661,151594630531,14091519936,5814609938,763910568,5939441727,2284967424,104091536936]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr204,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr118,lp1d7296caffr205,lp1d7296caffr206,lp1d7296caffr207,lp1d7296caffr208,lp1d7296caffr209,lp1d7296caffr210],[3,23705882661,14091519936,37954220532,90000009000,52045768468,4000,13709804847,5204576748,7666757691,52045764468,-14091512936,80294326002,5939441727,5128956867,763910568,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr206,lp1d7296caffr211,lp1d7296caffr124,lp1d7296caffr212,lp1d7296caffr213,lp1d7296caffr214,lp1d7296caffr110],[3,23705882661,5939441727,118183056872,89999985000,90000041000,8000,8000,13709804847,5204576748,7666757691,80294326002,-3522878234,5128956867,763910568,2284967424,104091536936,104091528936]⟩]
private theorem lp1d7296caffk13:FQ.allOk 17 lp1d7296caffc13=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc14:List FQ.C:=[⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr117,lp1d7296caffr190,lp1d7296caffr126,lp1d7296caffr191,lp1d7296caffr217,lp1d7296caffr218,lp1d7296caffr193,lp1d7296caffr219],[1,1979813909,1709652289,107650056227,70093193273,4569934949,1429843321,8138346703,115461137,1429843321,23258439752,7901960887,26892167809,6127016633,101671865,254636856,22877491128,761655808]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr126,lp1d7296caffr221,lp1d7296caffr218,lp1d7296caffr222,lp1d7296caffr219],[5,9899069545,8548261445,23485866560,45908438064,338098791778,54781529406,34697192312,34697192312,22849674745,8674294580,12777929485,49310007530,39509804435,113869001637,7657572926,1273184280,104091536936,3808279040]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr126,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr222,lp1d7296caffr124,lp1d7296caffr194],[5,9899069545,23485866560,45908438064,338098791778,54781529406,34697192312,34697192312,22849674745,8674294580,12777929485,49310007530,39509804435,113869001637,11477125766,1273184280,104091536936,8548261445,3808279040]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr222,lp1d7296caffr196,lp1d7296caffr197,lp1d7296caffr194],[5,9899069545,8548261445,23485866560,45908438064,338098791778,54781529406,34697192312,34697192312,22849674745,8674294580,12777929485,49310007530,11477125766,1273184280,104091536936,113869001637,-39509804435,3808279040]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr222,lp1d7296caffr198,lp1d7296caffr199,lp1d7296caffr194],[15,29697208635,25644784335,70457599680,137725314192,1014296375334,164344588218,104091576936,104091576936,68549024235,26022883740,38333788455,147930022590,34431377298,3819552840,312274610808,-302097200476,39509804435,11424837120]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr148,lp1d7296caffr192,lp1d7296caffr222,lp1d7296caffr200,lp1d7296caffr201,lp1d7296caffr194],[5,9899069545,8548261445,23485866560,45908438064,338098791778,54781529406,34697192312,34697192312,22849674745,8674294580,12777929485,49310007530,11477125766,1273184280,104091536936,74359197202,39509804435,3808279040]⟩,⟨[lp1d7296caffr188,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr33,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr126,lp1d7296caffr223,lp1d7296caffr224,lp1d7296caffr202,lp1d7296caffr203,lp1d7296caffr123,lp1d7296caffr194,lp1d7296caffr222],[4,6838609156,28650702754,80551973976,198896056048,9862009506,18279739796,6939435664,10222343588,39448006024,31607843548,73199456966,9862009506,69754702706,2821813831,1018547424,7919255636,3046623232,39448006024]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr191,lp1d7296caffr224,lp1d7296caffr225,lp1d7296caffr226,lp1d7296caffr203,lp1d7296caffr184,lp1d7296caffr194],[1,1979813909,1709652289,55515485312,8453664967,4569934949,1734858916,24381427770,2555585897,1734858916,7901960887,15326958429,18862814447,8894926201,20818314992,254636856,5407922478,761655808]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr191,lp1d7296caffr224,lp1d7296caffr225,lp1d7296caffr226,lp1d7296caffr227,lp1d7296caffr134,lp1d7296caffr194],[1,1979813909,1709652289,55515485312,8453664967,4569934949,1734858916,24381427770,2555585897,1734858916,7901960887,15326958429,18862814447,8894926201,20818314992,4644011910,254636856,761655808]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr191,lp1d7296caffr224,lp1d7296caffr225,lp1d7296caffr226,lp1d7296caffr228,lp1d7296caffr192,lp1d7296caffr194],[1,1979813909,1709652289,55515485312,8453664967,4569934949,1734858916,24381427770,2555585897,1734858916,7901960887,15326958429,18862814447,8894926201,20818314992,4644011910,254636856,761655808]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr126,lp1d7296caffr191,lp1d7296caffr205,lp1d7296caffr123,lp1d7296caffr229,lp1d7296caffr230,lp1d7296caffr231,lp1d7296caffr232,lp1d7296caffr213],[3,23705882661,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,127888747870,14091519936,-14091512936,5939441727,5128956867,763910568,52045768468,52045768468,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr126,lp1d7296caffr191,lp1d7296caffr205,lp1d7296caffr233,lp1d7296caffr124,lp1d7296caffr234,lp1d7296caffr231,lp1d7296caffr235,lp1d7296caffr236],[3,23705882661,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,127888747870,14091519936,-14091512936,5939441727,5128956867,763910568,52045768468,52045768468,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr205,lp1d7296caffr206,lp1d7296caffr233,lp1d7296caffr237,lp1d7296caffr209,lp1d7296caffr231,lp1d7296caffr238,lp1d7296caffr239],[3,23705882661,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,14091519936,-14091512936,80294326002,5939441727,5128956867,763910568,52045768468,52045768468,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr33,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr191,lp1d7296caffr240,lp1d7296caffr241,lp1d7296caffr242,lp1d7296caffr182,lp1d7296caffr123,lp1d7296caffr243,lp1d7296caffr194],[3,23705882661,5128956867,312274586808,69394352624,13709804847,5204576748,7666757691,34697176312,58494379246,48788696248,34697176312,34697152312,-69394352624,13825705922,5939441727,763910568,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr240,lp1d7296caffr242,lp1d7296caffr244,lp1d7296caffr127,lp1d7296caffr236],[15,118529413305,29697208635,25644784335,174549176616,33633737256,1039852234304,34697152312,208183153872,68549024235,26022883740,38333788455,173485881560,223077591606,104091576936,-312274610808,34431377298,3819552840,11424837120]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr240,lp1d7296caffr242,lp1d7296caffr245,lp1d7296caffr123,lp1d7296caffr229,lp1d7296caffr246,lp1d7296caffr239],[15,118529413305,174549176616,33633737256,1039852234304,34697152312,208183153872,68549024235,26022883740,38333788455,173485881560,223077591606,104091576936,-312274610808,34431377298,29697208635,25644784335,3819552840,11424837120]⟩]
private theorem lp1d7296caffk14:FQ.allOk 18 lp1d7296caffc14=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc15:List FQ.C:=[⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr191,lp1d7296caffr242,lp1d7296caffr124,lp1d7296caffr212,lp1d7296caffr211,lp1d7296caffr213,lp1d7296caffr247,lp1d7296caffr248],[1,7901960887,1979813909,44559177818,7486586650,4569934949,1734858916,2555585897,9862001506,7932400978,4697173312,-17348588156,1709652289,254636856,3162854961,761655808,17348596156,34697176312]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr126,lp1d7296caffr242,lp1d7296caffr211,lp1d7296caffr124,lp1d7296caffr212,lp1d7296caffr213,lp1d7296caffr137,lp1d7296caffr249],[5,39509804435,9899069545,23485866560,45908438064,288788784248,34697192312,34697192312,22849674745,8674294580,173485881560,74359197202,-104091536936,11477125766,8548261445,1273184280,3808279040,12777929485,104091536936]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr122,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr242,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr252,lp1d7296caffr253],[3,23705882661,5128956867,40114403676,339819692904,116116295686,312181219910,13709804847,26116286686,544254919710,-312274622856,-55568649714,5939441727,763910568,5204576748,2284967424,13151549301,624549251736]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr110,lp1d7296caffr255],[12,94823530644,20515827468,363994027025,606032470479,54839219388,13151549301,246032434479,188779603772,617824149072,801707187064,-117062204448,23757766908,3055642272,7666757691,9139869696,339698538834,313395440232]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr194,lp1d7296caffr256,lp1d7296caffr110,lp1d7296caffr257,lp1d7296caffr258],[1,7901960887,1709652289,104091540952,4569934949,1734858916,74091537952,16770304852,52045773472,63775102870,-4644011910,1979813909,254636856,761655808,31227458480,29586004518,50889200872,2555585897]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr252,lp1d7296caffr256,lp1d7296caffr110,lp1d7296caffr259],[43,339784318141,73515048427,1290000129000,196507202807,507395436,1610221564060,5201629777376,5113258637874,-792424815746,85131998087,10949384808,74091537952,32751199744,186475958237,750048411024,1124015118370,2183165101672]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr140,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr249,lp1d7296caffr260],[4,31607843548,6838609156,35950472500,106768792279,120000012000,18279739796,4383849767,113232846278,-35070794120,36917513096,21232309470,7919255636,1018547424,2555585897,3046623232,52232573372,241012177144]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr140,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr252,lp1d7296caffr249,lp1d7296caffr248],[1,7901960887,1709652289,78068651544,4569934949,26116286686,48068648544,34697180652,104091542960,96159138646,-18522883238,1979813909,254636856,1734858916,761655808,4383849767,8674293576,57250337556]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr110,lp1d7296caffr261,lp1d7296caffr259,lp1d7296caffr262],[203,1604098060061,347059414667,6090000609000,927696794647,28559857908,12913132992116,42261162372016,38303042168370,-7281908489170,401902223527,51691281768,698640707552,154616129024,4608677502050,375024205512,17388422570120,2275778893117]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr110,lp1d7296caffr263,lp1d7296caffr259,lp1d7296caffr264,lp1d7296caffr265],[79,624254910073,135062530831,2370000237000,361024860971,113273230968,232176347948,2578769947282,81363186799,156405298811,20116311624,23780623396,60170808832,2503270694688,2276724232752,603253039596,106768792279,2553940459428]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr194,lp1d7296caffr266,lp1d7296caffr110,lp1d7296caffr263,lp1d7296caffr257],[3,23705882661,5128956867,218592247416,13709804847,5204576748,128592238416,19083456076,62454944976,128870391650,-13932035730,5939441727,763910568,2284967424,7666757691,88758013554,93682375440,90212685656]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr251,lp1d7296caffr194,lp1d7296caffr110,lp1d7296caffr263,lp1d7296caffr259,lp1d7296caffr262,lp1d7296caffr248],[1,7901960887,1709652289,30000003000,4569934949,31805749460,104091542960,107724863414,-18522883238,1979813909,254636856,1734858916,761655808,26116286686,17348587152,45177217352,4383849767,17855982588]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr194,lp1d7296caffr266,lp1d7296caffr110,lp1d7296caffr263,lp1d7296caffr259,lp1d7296caffr1],[3,23705882661,5128956867,90000009000,13709804847,5204576748,19083456076,62454944976,128870391650,-13932035730,5939441727,763910568,2284967424,7666757691,88758013554,93682375440,38379552760,128592238416]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr194,lp1d7296caffr266,lp1d7296caffr110,lp1d7296caffr263,lp1d7296caffr259,lp1d7296caffr267,lp1d7296caffr248],[3,23705882661,5128956867,90000009000,13709804847,8000,24000,80294342002,-3522882234,5939441727,763910568,2284967424,7666757691,88758013554,104091528936,14091527936,5204576748,89999985000]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr194,lp1d7296caffr110,lp1d7296caffr263,lp1d7296caffr268,lp1d7296caffr259,lp1d7296caffr269],[63,497823535881,107708094207,1890000189000,287905901787,44999992500,165000140500,540000414000,2106181112042,-163980511914,124728276267,16042121928,47984315904,1863918284634,2095922122656,64296119208,505922051656,161001911511]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr140,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr194,lp1d7296caffr266,lp1d7296caffr249,lp1d7296caffr255],[1,7901960887,1709652289,73297793695,4569934949,1734858916,29586004518,43297790695,6505722433,20818314992,42378515586,-4644011910,1979813909,254636856,761655808,2555585897,433711223,30360036034]⟩]
private theorem lp1d7296caffk15:FQ.allOk 18 lp1d7296caffc15=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc16:List FQ.C:=[⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr139,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr270,lp1d7296caffr271,lp1d7296caffr194,lp1d7296caffr272],[5,39509804435,8548261445,496971858120,1457281573104,1307281558104,22849674745,86742940780,867429527800,1868682932270,-352843273510,9899069545,1273184280,73965011295,520457724680,34697180312,3808279040,60720066044]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr270,lp1d7296caffr271,lp1d7296caffr194,lp1d7296caffr263,lp1d7296caffr1],[5,39509804435,8548261445,150000015000,22849674745,86742940780,16628545116,133371519924,334052736054,-49242943290,9899069545,1273184280,73965011295,40114411676,4337147290,3808279040,126857347436,82045806528]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr270,lp1d7296caffr194,lp1d7296caffr263,lp1d7296caffr273,lp1d7296caffr248],[1,7901960887,1709652289,34697172312,4569934949,17348588156,4697169312,4000,26764783334,-1174294078,1979813909,254636856,14793002259,4000,761655808,34697180312,1734858916,34697172312]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr139,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr274,lp1d7296caffr194,lp1d7296caffr275,lp1d7296caffr1],[3,23705882661,5128956867,29279945968,37954241520,13709804847,52045764468,60720069056,156137326440,149688702658,-29545765974,5939441727,763910568,44379006777,2602288374,2284967424,3012,97364774916]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr139,lp1d7296caffr73,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr276,lp1d7296caffr194,lp1d7296caffr277,lp1d7296caffr278,lp1d7296caffr279],[3,23705882661,5128956867,84247004758,80351957646,13709804847,52045764468,34697188328,149688702658,-29545765974,5939441727,763910568,44379006777,79042421986,2284967424,60720066044,69394370632,2602288374]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr139,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr280,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr276,lp1d7296caffr194,lp1d7296caffr96,lp1d7296caffr281],[3,23705882661,5128956867,175327109848,13709804847,52045764468,60720060020,156137296320,6024,149688702658,-29545765974,5939441727,763910568,44379006777,48682388964,2284967424,10728147444,2602288374]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr250,lp1d7296caffr123,lp1d7296caffr134,lp1d7296caffr135,lp1d7296caffr282,lp1d7296caffr283,lp1d7296caffr194],[1,7901960887,1709652289,166546459920,1734865588,4569934949,17348588156,134811591332,43371474228,121440130112,96159138646,-18522883238,1979813909,254636856,14793002259,17348587152,1734858916,761655808]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr216,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr284,lp1d7296caffr206,lp1d7296caffr228,lp1d7296caffr285,lp1d7296caffr251,lp1d7296caffr194],[12,94823530644,23757766908,20515827468,1180217153739,53866559951,54839219388,13151549301,113232846278,305398720806,197547303306,530894401396,86929747676,592776893576,117062204448,3055642272,7666757691,9139869696]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr242,lp1d7296caffr284,lp1d7296caffr206,lp1d7296caffr228,lp1d7296caffr285,lp1d7296caffr135,lp1d7296caffr270,lp1d7296caffr271,lp1d7296caffr194],[3,23705882661,5939441727,5128956867,412896441928,74598953404,13709804847,52045764468,5417215348,34697188328,60720066044,149688702658,29545765974,763910568,44379006777,8674304588,2602288374,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr139,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr280,lp1d7296caffr206,lp1d7296caffr228,lp1d7296caffr285,lp1d7296caffr135,lp1d7296caffr276,lp1d7296caffr274,lp1d7296caffr194],[3,23705882661,5939441727,5128956867,171751060700,13709804847,52045764468,7152098296,60720060020,156137296320,6024,149688702658,29545765974,763910568,44379006777,45106339816,2602288374,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr228,lp1d7296caffr285,lp1d7296caffr135,lp1d7296caffr282,lp1d7296caffr283,lp1d7296caffr194],[1,7901960887,1979813909,1709652289,166546459920,1734865588,4569934949,17348588156,134811591332,43371474228,121440130112,96159138646,18522883238,254636856,14793002259,17348587152,1734858916,761655808]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr215,lp1d7296caffr216,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr284,lp1d7296caffr206,lp1d7296caffr192,lp1d7296caffr286,lp1d7296caffr251,lp1d7296caffr194],[12,94823530644,23757766908,20515827468,1180217153739,53866559951,54839219388,13151549301,113232846278,305398720806,197547303306,530894401396,86929747676,592776893576,3055642272,117062204448,7666757691,9139869696]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr242,lp1d7296caffr284,lp1d7296caffr206,lp1d7296caffr192,lp1d7296caffr286,lp1d7296caffr135,lp1d7296caffr270,lp1d7296caffr271,lp1d7296caffr194],[3,23705882661,5939441727,5128956867,412896441928,74598953404,13709804847,52045764468,5417215348,34697188328,60720066044,149688702658,763910568,29545765974,44379006777,8674304588,2602288374,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr139,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr280,lp1d7296caffr206,lp1d7296caffr192,lp1d7296caffr286,lp1d7296caffr135,lp1d7296caffr276,lp1d7296caffr274,lp1d7296caffr194],[3,23705882661,5939441727,5128956867,171751060700,13709804847,52045764468,7152098296,60720060020,156137296320,6024,149688702658,763910568,29545765974,44379006777,45106339816,2602288374,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr122,lp1d7296caffr130,lp1d7296caffr191,lp1d7296caffr254,lp1d7296caffr242,lp1d7296caffr206,lp1d7296caffr192,lp1d7296caffr286,lp1d7296caffr135,lp1d7296caffr282,lp1d7296caffr283,lp1d7296caffr194],[1,7901960887,1979813909,1709652289,166546459920,1734865588,4569934949,17348588156,134811591332,43371474228,121440130112,96159138646,254636856,18522883238,14793002259,17348587152,1734858916,761655808]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr242,lp1d7296caffr284,lp1d7296caffr287,lp1d7296caffr197,lp1d7296caffr246,lp1d7296caffr288],[3,5939441727,5128956867,14091519936,45908464064,244697249312,9394344624,7045764468,7045764468,13709804847,5204576748,7666757691,34697176312,-44091520936,22954251532,-31594598531,-23705882661,763910568,2284967424]⟩]
private theorem lp1d7296caffk16:FQ.allOk 18 lp1d7296caffc16=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc17:List FQ.C:=[⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr242,lp1d7296caffr284,lp1d7296caffr198,lp1d7296caffr199,lp1d7296caffr246,lp1d7296caffr288],[3,5939441727,5128956867,14091519936,45908464064,244697249312,9394344624,7045764468,7045764468,13709804847,5204576748,7666757691,34697176312,-44091520936,22954251532,-23692637644,7901960887,763910568,2284967424]⟩,⟨[lp1d7296caffr188,lp1d7296caffr133,lp1d7296caffr195,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr240,lp1d7296caffr242,lp1d7296caffr284,lp1d7296caffr200,lp1d7296caffr201,lp1d7296caffr246,lp1d7296caffr288],[3,5939441727,5128956867,21137284404,38862699596,244697249312,2348580156,14091528936,13709804847,5204576748,7666757691,34697176312,7045764468,-44091520936,22954251532,7888715870,23705882661,763910568,2284967424]⟩]
private theorem lp1d7296caffk17:FQ.allOk 18 lp1d7296caffc17=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc18:List FQ.C:=[⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr289,lp1d7296caffr123,lp1d7296caffr229,lp1d7296caffr230,lp1d7296caffr290,lp1d7296caffr291,lp1d7296caffr213],[15,118529413305,70457599680,137725314192,1039852234304,138788729248,35228822340,35228822340,68549024235,26022883740,38333788455,173485881560,223077591606,68862754596,29697208635,25644784335,3819552840,78068652702,78068652702,11424837120]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr289,lp1d7296caffr233,lp1d7296caffr124,lp1d7296caffr234,lp1d7296caffr290,lp1d7296caffr292,lp1d7296caffr236],[15,118529413305,70457599680,137725314192,1039852234304,138788729248,35228822340,35228822340,68549024235,26022883740,38333788455,173485881560,223077591606,68862754596,29697208635,25644784335,3819552840,78068652702,78068652702,11424837120]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr216,lp1d7296caffr126,lp1d7296caffr289,lp1d7296caffr233,lp1d7296caffr237,lp1d7296caffr209,lp1d7296caffr290,lp1d7296caffr293,lp1d7296caffr239],[15,118529413305,70457599680,137725314192,1039852234304,138788729248,35228822340,35228822340,68549024235,26022883740,38333788455,173485881560,223077591606,68862754596,29697208635,25644784335,3819552840,78068652702,78068652702,11424837120]⟩,⟨[lp1d7296caffr188,lp1d7296caffr112,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr204,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr118,lp1d7296caffr126,lp1d7296caffr205,lp1d7296caffr294,lp1d7296caffr295,lp1d7296caffr209,lp1d7296caffr290,lp1d7296caffr210],[9,71117647983,42274559808,68409342132,312911487394,89909322734,22136809188,41129414541,15613730244,23000273073,42911460394,68769829740,24758588250,46272649944,17818325181,15386870601,2291731704,33205195782,6854902272]⟩,⟨[lp1d7296caffr188,lp1d7296caffr73,lp1d7296caffr156,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr140,lp1d7296caffr130,lp1d7296caffr190,lp1d7296caffr191,lp1d7296caffr205,lp1d7296caffr296,lp1d7296caffr297,lp1d7296caffr196,lp1d7296caffr298,lp1d7296caffr299,lp1d7296caffr231,lp1d7296caffr238,lp1d7296caffr300],[3,104091592936,32000,8000,8000,13709804847,5204576748,88758013554,7666757691,23705882661,14091519936,-14091512936,5939441727,5128956867,15131817243,2284967424,763910568,49754036764,34115703322,2291731704]⟩,⟨[lp1d7296caffr188,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr204,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr118,lp1d7296caffr205,lp1d7296caffr297,lp1d7296caffr196,lp1d7296caffr298,lp1d7296caffr299,lp1d7296caffr301,lp1d7296caffr302,lp1d7296caffr300,lp1d7296caffr197],[3,14091519936,33370757124,90000009000,47462305060,4000,13709804847,5204576748,7666757691,52045764468,-14091512936,5128956867,15131817243,2284967424,763910568,5939441727,9698891715,2291731704,-23705882661]⟩,⟨[lp1d7296caffr188,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr204,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr118,lp1d7296caffr205,lp1d7296caffr297,lp1d7296caffr298,lp1d7296caffr299,lp1d7296caffr301,lp1d7296caffr302,lp1d7296caffr300,lp1d7296caffr198,lp1d7296caffr199],[3,14091519936,33370757124,90000009000,47462305060,4000,13709804847,5204576748,7666757691,52045764468,-14091512936,5128956867,2284967424,763910568,5939441727,9698891715,2291731704,-7229856356,7901960887]⟩,⟨[lp1d7296caffr188,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr113,lp1d7296caffr204,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr116,lp1d7296caffr118,lp1d7296caffr190,lp1d7296caffr205,lp1d7296caffr297,lp1d7296caffr303,lp1d7296caffr304,lp1d7296caffr300,lp1d7296caffr301,lp1d7296caffr231,lp1d7296caffr201],[3,14091519936,13972973694,90000009000,28064521630,4000,13709804847,5204576748,7666757691,52045764468,8574065418,-14091512936,5128956867,2284967424,763910568,4569934848,5939441727,7420688571,15131817243]⟩]
private theorem lp1d7296caffk18:FQ.allOk 19 lp1d7296caffc18=true:=by decide +kernel
@[reducible] private noncomputable def lp1d7296caffc19:List FQ.C:=[⟨[lp1d7296caffr188,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr289,lp1d7296caffr229,lp1d7296caffr294,lp1d7296caffr295,lp1d7296caffr196,lp1d7296caffr303,lp1d7296caffr305,lp1d7296caffr290,lp1d7296caffr306],[5,23485866560,45908438064,338098791778,54781529406,11742940780,11742940780,22849674745,8674294580,12777929485,49310007530,39509804435,22954251532,3860557676,9899069545,4687703769,113869001637,3808279040,1273184280,22203331394,3819552840]⟩,⟨[lp1d7296caffr188,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr205,lp1d7296caffr294,lp1d7296caffr295,lp1d7296caffr307,lp1d7296caffr196,lp1d7296caffr303,lp1d7296caffr305,lp1d7296caffr290,lp1d7296caffr308],[7,32880213184,58094921008,460984523926,67428802746,45487623096,45487623096,31989544643,12144012412,17889101279,69034010542,55313726209,58095012008,13858697363,9593824647,2373741376,171770386855,5331590656,1782457992,34115703322,7721115352]⟩,⟨[lp1d7296caffr188,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr33,lp1d7296caffr189,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr205,lp1d7296caffr294,lp1d7296caffr295,lp1d7296caffr196,lp1d7296caffr309,lp1d7296caffr299,lp1d7296caffr308,lp1d7296caffr310,lp1d7296caffr290],[3,14091519936,21535462192,190840073774,23854516674,17813515064,17813515064,13709804847,5204576748,7666757691,29586004518,23705882661,21535501192,5939441727,5128956867,68572338435,2284967424,763910568,7512000808,2942065960,13360130298]⟩,⟨[lp1d7296caffr188,lp1d7296caffr144,lp1d7296caffr11,lp1d7296caffr73,lp1d7296caffr220,lp1d7296caffr204,lp1d7296caffr122,lp1d7296caffr115,lp1d7296caffr130,lp1d7296caffr216,lp1d7296caffr190,lp1d7296caffr205,lp1d7296caffr294,lp1d7296caffr295,lp1d7296caffr196,lp1d7296caffr309,lp1d7296caffr299,lp1d7296caffr308,lp1d7296caffr311,lp1d7296caffr290],[3,14091519936,30442219724,119586013518,23854516674,8906757532,13709804847,5204576748,7666757691,29586004518,23705882661,21535501192,5939441727,5128956867,68572338435,2284967424,763910568,3058622042,1511312806,13360130298]⟩]
private theorem lp1d7296caffk19:FQ.allOk 20 lp1d7296caffc19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x225:MixRules62 .aux 256 ⟨30000003000,30000003000,30000003000,4697176312,30000008000,-25302831688,4697168312,0,7901960887,30000005000,1734858916,2555585897,-26764775334,4569934949,1979813909,1709652289,254636856⟩ 761655808:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1d7296caffk8 0 ζ h.q.hc h.q.hv.1 h.q.hr h.cz h.pay.pos h.pay.pole.1 uk ur ue ezr kwz z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1d7296caffk8 1 ζ h.q.hc h.q.hv.1 h.q.hr h.pay.pos h.pay.pole.1 uk ur ue ezr kwz z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp1d7296caffk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·rcases step53 k (63) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.cz ezr erz az z0x0 z0x1 d1x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.cz h.pay.floor av ue ezr erz z0x1 d1x1 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor ezr erz z0x0 z0x1 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.floor ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut z0x0 z0x1 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp1d7296caffk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp1d7296caffk6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp1d7296caffk6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp1d7296caffk4 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1d7296caffk8 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hK h.cz h.pay.pos ut kwz z0x0 z0x1 d0x1 d0x2 d1x0 d2x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp1d7296caffk4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1d7296caffk8 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hK h.cz h.pay.pos kwz z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp1d7296caffk4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d2x1 d3x0 d3x2 d4x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1d7296caffk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.pay.pos um ut uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1d7296caffk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.pay.pos um ut uk ez kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 0 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um ut av uk cm hg ie lf z0x1 d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk13 0 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1d7296caffk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk13 1 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk13 2 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk13 3 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1d7296caffk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp1d7296caffk2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk13 4 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 6 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av cm hg ef gr z0x0 z0x2 d0x1 d1x2 d2x0
    ·exact False.elim (FQ.f3 lp1d7296caffk2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp1d7296caffk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 7 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um ut av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 8 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um ut av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 9 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um ut av cm ie gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp1d7296caffk1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp1d7296caffk1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 12 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp1d7296caffk1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.q.hs h.cz h.pay.pos ut av ur hg hk lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk13 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur hk g0x0 wax0 wax1 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp1d7296caffk19 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp1d7296caffk19 1 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp1d7296caffk19 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 4 ζ h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp1d7296caffk19 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.q.hs h.cz h.pay.pos ut av cm hk lmu xmu g0x0 y2 y d0x0 d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp1d7296caffk0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 5 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur hk xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp1d7296caffk18 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur cm hk xmu y2 y d0x0 d1x0 d2x0 d3x1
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lp1d7296caffk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp1d7296caffk6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 13 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk14 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp1d7296caffk6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp1d7296caffk7 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz h.pay.pos ut av hg ie high.eq wax1 wax2 d0x0 d0x2 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1d7296caffk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp1d7296caffk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0)
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 w (341) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av hg high.eq wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 e (0) with d7x0|d7x0
           ·rcases step53 T (341) with d8x0|d8x0
            ·rcases splitGap53 h.q.hp (by decide) (85) with d9x0|d9x0
             ·exact False.elim (FQ.f7 lp1d7296caffk5 0 h.q.hv.1 h.q.ha ie lm high.eq d5x0 d7x0 d9x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d6x0 d9x0
            ·rcases splitGap53 h.modT (by decide) (85) with d9x0|d9x0
             ·exact False.elim (FQ.f2 lp1d7296caffk1 3 d6x0 d8x0 d9x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 4 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d5x0 d6x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 5 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lp1d7296caffk5 1 h.q.he.1 lm high.w5 g0x0 wax0 d6x2 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.floor um high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d6x2 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 7 ζ h.q.hc h.q.hX h.q.hv.1 h.cz um ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x2 d7x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp1d7296caffk4 2 h.q.hv.1 h.q.ha hg ie lm d3x0 d6x0)
          ·rcases step53 p (279) with d7x0|d7x0
           ·rcases step53 e (0) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lp1d7296caffk7 1 h.q.hv.1 h.pay.floor ie high.eq high.w5 g0x0 wax0 d6x0 d7x0 d8x0)
            ·rcases step53 T (355) with d9x0|d9x0
             ·rcases splitGap53 h.modT (by decide) (88) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 8 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d7x0 d8x0 d10x0
              ·exact False.elim (FQ.f2 lp1d7296caffk1 4 un d9x0 d10x0)
             ·rcases step53 k (212) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lp1d7296caffk6 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 9 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d6x0 d8x0 d9x0 d10x0
           ·rcases step53 e (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 10 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0 d6x0 d8x0
            ·rcases splitGap53 h.modT (by decide) (88) with d9x0|d9x0
             ·rcases step53 p (286) with d10x0|d10x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp1d7296caffk6 7 h.pay.floor high.eq high.w5 g0x0 wax0 d6x0 d8x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 11 ζ h.q.hc h.q.hX h.q.hv.1 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d6x0 d8x0 d9x0 d11x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 12 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0 d6x0 d8x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 13 ζ h.q.hc h.q.hX h.q.hv.1 h.cz lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0 d6x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 14 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x2 d5x0 d6x0 d7x0 d8x0 d9x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp1d7296caffk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d5x2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk15 15 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor um ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x2 d6x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp1d7296caffk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f5 lp1d7296caffk3 0 h.q.ha hg high.eq d0x1 d2x0 d3x0)
       ·rcases step53 p (798) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 1 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 2 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d3x0 d4x0 d5x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 lp1d7296caffk0 1 d0x0 d3x0)
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d3x0 d4x0
        ·exact False.elim (FQ.f3 lp1d7296caffk2 4 h.q.he.2 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d3x1 d3x2 d3x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 5 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x3
      ·exact False.elim (FQ.f6 lp1d7296caffk4 4 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp1d7296caffk0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk16 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk17 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp1d7296caffk17 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x225

section ProofsLocalPay72PriceProofG25663x259
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp231d65f454r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp231d65f454r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp231d65f454r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp231d65f454r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp231d65f454r4:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lp231d65f454r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp231d65f454r6:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def lp231d65f454r7:FQ.R:=.le (.v 1) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r8:FQ.R:=.le (.v 1) (.mul (3) (.k 512))
private noncomputable def lp231d65f454r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp231d65f454r10:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lp231d65f454r11:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp231d65f454r12:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp231d65f454r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp231d65f454r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp231d65f454r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp231d65f454r16:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp231d65f454r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def lp231d65f454r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r19:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp231d65f454r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp231d65f454r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp231d65f454r22:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp231d65f454r23:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 3))
private noncomputable def lp231d65f454r24:FQ.R:=.eq (.v 2) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r25:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 1)) (.v 4)) (.v 0))
private noncomputable def lp231d65f454r26:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp231d65f454r27:FQ.R:=.le (.v 3) (.k 682)
private noncomputable def lp231d65f454r28:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp231d65f454r29:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp231d65f454r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp231d65f454r31:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp231d65f454r32:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp231d65f454r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp231d65f454r34:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp231d65f454r35:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp231d65f454r36:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp231d65f454r37:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp231d65f454r38:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp231d65f454r39:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp231d65f454r40:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp231d65f454r41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp231d65f454r42:FQ.R:=.eq (.v 5) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lp231d65f454r44:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp231d65f454r45:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 3))
private noncomputable def lp231d65f454r46:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 3))
private noncomputable def lp231d65f454r47:FQ.R:=.le (.v 4) (.k 682)
private noncomputable def lp231d65f454r48:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp231d65f454r49:FQ.R:=.eq (.v 4) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r50:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp231d65f454r51:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp231d65f454r52:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp231d65f454r53:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp231d65f454r54:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp231d65f454r55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lp231d65f454r56:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp231d65f454r57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r58:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp231d65f454r59:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp231d65f454r60:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp231d65f454r61:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp231d65f454r62:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp231d65f454r63:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp231d65f454r64:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp231d65f454r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp231d65f454r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp231d65f454r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 512))
private noncomputable def lp231d65f454r68:FQ.R:=.le (.v 7) (.k 460)
private noncomputable def lp231d65f454r69:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp231d65f454r70:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp231d65f454r71:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp231d65f454r72:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def lp231d65f454r73:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp231d65f454r74:FQ.R:=.le (.v 7) (.k 725)
private noncomputable def lp231d65f454r75:FQ.R:=.le (.v 7) (.k 724)
private noncomputable def lp231d65f454r76:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp231d65f454r77:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp231d65f454r78:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp231d65f454r79:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp231d65f454r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp231d65f454r81:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp231d65f454r82:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp231d65f454r83:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp231d65f454r84:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp231d65f454r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp231d65f454r86:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp231d65f454r87:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp231d65f454r88:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 5)) (.v 6)
private noncomputable def lp231d65f454r89:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def lp231d65f454r90:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 7)) (.v 4)) (.v 8))
private noncomputable def lp231d65f454r91:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 7)) (.mul (4) (.v 8))) (.mul (2) (.v 5))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp231d65f454r92:FQ.R:=.eq (.v 7) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r93:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 1) (.v 8)) (.v 2)))
private noncomputable def lp231d65f454r94:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 8)
private noncomputable def lp231d65f454r95:FQ.R:=.le (.v 6) (.k 279)
private noncomputable def lp231d65f454r96:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp231d65f454r97:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27170998771) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (2875954654) (.v 3))) (.mul (27124061346) (.sub (.v 4) (.v 5)))) (.mul (-30000000000) (.v 6))) (.mul (-3277350602) (.sub (.v 7) (.v 5)))) (.mul (1186085496) (.v 8))) (.mul (1192335637) (.v 9))) (.mul (1774882019) (.v 10))) (.mul (100) (.v 11))) (.mul (1592261319) (.v 12))) (.mul (1249553792) (.v 13))) (.mul (819337984) (.v 14))) (.k 0)
private noncomputable def lp231d65f454r98:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp231d65f454r99:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp231d65f454r100:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp231d65f454r101:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp231d65f454r102:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp231d65f454r103:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp231d65f454r104:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp231d65f454r105:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp231d65f454r106:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp231d65f454r107:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp231d65f454r108:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp231d65f454r109:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp231d65f454r110:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp231d65f454r111:FQ.R:=.le (.mul (0) (.k 512)) (.v 14)
private noncomputable def lp231d65f454r112:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp231d65f454r113:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp231d65f454r114:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp231d65f454r115:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp231d65f454r116:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp231d65f454r117:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp231d65f454r118:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp231d65f454r119:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp231d65f454r120:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp231d65f454r121:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp231d65f454r122:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp231d65f454r123:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lp231d65f454r124:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp231d65f454r125:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp231d65f454r126:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp231d65f454r127:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp231d65f454r128:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lp231d65f454r129:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp231d65f454r130:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def lp231d65f454r131:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 258))
private noncomputable def lp231d65f454r132:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp231d65f454r133:FQ.R:=.le (.mul (4) (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp231d65f454r134:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp231d65f454r135:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp231d65f454r136:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp231d65f454r137:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp231d65f454r138:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp231d65f454r139:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp231d65f454r140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r141:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp231d65f454r142:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp231d65f454r143:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp231d65f454r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp231d65f454r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp231d65f454r146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp231d65f454r147:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp231d65f454r148:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp231d65f454r149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r150:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp231d65f454r151:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp231d65f454r152:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp231d65f454r153:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp231d65f454r154:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp231d65f454r155:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp231d65f454r156:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp231d65f454r157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r158:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r159:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r160:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r161:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def lp231d65f454r162:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp231d65f454r163:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27170998771) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (2875954654) (.v 3))) (.mul (27124061346) (.sub (.v 4) (.v 5)))) (.mul (-30000000000) (.v 6))) (.mul (-3277350602) (.sub (.v 7) (.v 5)))) (.mul (1186085496) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1192335637) (.v 9))) (.mul (1774882019) (.v 10))) (.mul (-15033728553) (.v 11))) (.mul (100) (.v 12))) (.mul (1592261319) (.v 13))) (.mul (1249553792) (.v 14))) (.mul (819337984) (.v 15))) (.k 0)
private noncomputable def lp231d65f454r164:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp231d65f454r165:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp231d65f454r166:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp231d65f454r167:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp231d65f454r168:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp231d65f454r169:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp231d65f454r170:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp231d65f454r171:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp231d65f454r172:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp231d65f454r173:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp231d65f454r174:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp231d65f454r175:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp231d65f454r176:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp231d65f454r177:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp231d65f454r178:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp231d65f454r179:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp231d65f454r180:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp231d65f454r181:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp231d65f454r182:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp231d65f454r183:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp231d65f454r184:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lp231d65f454r185:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp231d65f454r186:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp231d65f454r187:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp231d65f454r188:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp231d65f454r189:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp231d65f454r190:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp231d65f454r191:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp231d65f454r192:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp231d65f454r193:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp231d65f454r194:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp231d65f454r195:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp231d65f454r196:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp231d65f454r197:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp231d65f454r198:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp231d65f454r199:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp231d65f454r200:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp231d65f454r201:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def lp231d65f454r202:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp231d65f454r203:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r204:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp231d65f454r205:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp231d65f454r206:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp231d65f454r207:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp231d65f454r208:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp231d65f454r209:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp231d65f454r210:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp231d65f454r211:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp231d65f454r212:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp231d65f454r213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp231d65f454r214:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 230))
private noncomputable def lp231d65f454r215:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 4)
private noncomputable def lp231d65f454r216:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp231d65f454r217:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp231d65f454r218:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp231d65f454r219:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp231d65f454r220:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp231d65f454r221:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp231d65f454r222:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp231d65f454r223:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp231d65f454r224:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp231d65f454r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp231d65f454r226:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp231d65f454r227:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp231d65f454r228:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp231d65f454r229:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 174))
private noncomputable def lp231d65f454r230:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp231d65f454r231:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp231d65f454r232:FQ.R:=.le (.mul (4) (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp231d65f454r233:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp231d65f454r234:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r235:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp231d65f454r236:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp231d65f454r237:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp231d65f454r238:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lp231d65f454r239:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lp231d65f454r240:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp231d65f454r241:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp231d65f454r242:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r243:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp231d65f454r244:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp231d65f454r245:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp231d65f454r246:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r247:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 512))
private noncomputable def lp231d65f454r248:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 512))
private noncomputable def lp231d65f454r249:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp231d65f454r250:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lp231d65f454r251:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def lp231d65f454r252:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 341))
private noncomputable def lp231d65f454r253:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp231d65f454r254:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 3)
private noncomputable def lp231d65f454r255:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 10)
private noncomputable def lp231d65f454r256:FQ.R:=.le (.add (.k 724) (.k 1)) (.v 3)
private noncomputable def lp231d65f454r257:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp231d65f454r258:FQ.R:=.le (.add (.k 279) (.k 1)) (.v 9)
private noncomputable def lp231d65f454r259:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp231d65f454r260:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lp231d65f454r261:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp231d65f454r262:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp231d65f454r263:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp231d65f454r264:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r265:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp231d65f454r266:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 512))
private noncomputable def lp231d65f454r267:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 512))
private noncomputable def lp231d65f454r268:FQ.R:=.le (.mul (17) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp231d65f454r269:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp231d65f454r270:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp231d65f454r271:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp231d65f454r272:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp231d65f454r273:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp231d65f454r274:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp231d65f454r275:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp231d65f454c0:List FQ.C:=[⟨[lp231d65f454r0,lp231d65f454r1],[1,1]⟩,⟨[lp231d65f454r1,lp231d65f454r0],[1,1]⟩,⟨[lp231d65f454r2,lp231d65f454r3],[1,1]⟩]
private theorem lp231d65f454k0:FQ.allOk 1 lp231d65f454c0=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c1:List FQ.C:=[⟨[lp231d65f454r4,lp231d65f454r5,lp231d65f454r6],[4,1,1]⟩,⟨[lp231d65f454r4,lp231d65f454r5,lp231d65f454r7],[4,1,1]⟩,⟨[lp231d65f454r4,lp231d65f454r5,lp231d65f454r8],[4,1,1]⟩,⟨[lp231d65f454r9,lp231d65f454r10,lp231d65f454r11],[2,1,1]⟩,⟨[lp231d65f454r9,lp231d65f454r12,lp231d65f454r13],[2,1,1]⟩]
private theorem lp231d65f454k1:FQ.allOk 2 lp231d65f454c1=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c2:List FQ.C:=[⟨[lp231d65f454r14,lp231d65f454r15],[1,1]⟩,⟨[lp231d65f454r16,lp231d65f454r17],[1,1]⟩,⟨[lp231d65f454r18,lp231d65f454r19],[1,1]⟩,⟨[lp231d65f454r19,lp231d65f454r18],[1,1]⟩,⟨[lp231d65f454r20,lp231d65f454r21,lp231d65f454r13,lp231d65f454r22],[3,1,1,2]⟩]
private theorem lp231d65f454k2:FQ.allOk 3 lp231d65f454c2=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c3:List FQ.C:=[⟨[lp231d65f454r9,lp231d65f454r23,lp231d65f454r24,lp231d65f454r25,lp231d65f454r26,lp231d65f454r27],[2,-1,-2,1,1,4]⟩]
private theorem lp231d65f454k3:FQ.allOk 5 lp231d65f454c3=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c4:List FQ.C:=[⟨[lp231d65f454r20,lp231d65f454r28,lp231d65f454r29,lp231d65f454r30,lp231d65f454r31,lp231d65f454r32,lp231d65f454r33],[10,12,-6,1,-6,2,10]⟩,⟨[lp231d65f454r20,lp231d65f454r34,lp231d65f454r35,lp231d65f454r36,lp231d65f454r37,lp231d65f454r38],[2,1,1,1,-3,1]⟩,⟨[lp231d65f454r20,lp231d65f454r34,lp231d65f454r39,lp231d65f454r40,lp231d65f454r41,lp231d65f454r42,lp231d65f454r43],[5,3,3,3,1,-4,6]⟩,⟨[lp231d65f454r9,lp231d65f454r34,lp231d65f454r44,lp231d65f454r45,lp231d65f454r42,lp231d65f454r46,lp231d65f454r47],[3,3,3,1,-4,2,8]⟩,⟨[lp231d65f454r20,lp231d65f454r34,lp231d65f454r39,lp231d65f454r48,lp231d65f454r49,lp231d65f454r50,lp231d65f454r51],[5,3,3,1,-4,3,6]⟩]
private theorem lp231d65f454k4:FQ.allOk 6 lp231d65f454c4=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c5:List FQ.C:=[⟨[lp231d65f454r9,lp231d65f454r34,lp231d65f454r39,lp231d65f454r40,lp231d65f454r52,lp231d65f454r53,lp231d65f454r54,lp231d65f454r55,lp231d65f454r56],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp231d65f454r9,lp231d65f454r34,lp231d65f454r39,lp231d65f454r40,lp231d65f454r52,lp231d65f454r53,lp231d65f454r54,lp231d65f454r57,lp231d65f454r56],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp231d65f454r9,lp231d65f454r34,lp231d65f454r39,lp231d65f454r40,lp231d65f454r52,lp231d65f454r53,lp231d65f454r54,lp231d65f454r58,lp231d65f454r56],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp231d65f454r9,lp231d65f454r59,lp231d65f454r60,lp231d65f454r40,lp231d65f454r61,lp231d65f454r62,lp231d65f454r63,lp231d65f454r64,lp231d65f454r65],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp231d65f454r9,lp231d65f454r59,lp231d65f454r60,lp231d65f454r40,lp231d65f454r61,lp231d65f454r62,lp231d65f454r63,lp231d65f454r64,lp231d65f454r66],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp231d65f454r9,lp231d65f454r59,lp231d65f454r60,lp231d65f454r40,lp231d65f454r61,lp231d65f454r62,lp231d65f454r64,lp231d65f454r67,lp231d65f454r68],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp231d65f454r9,lp231d65f454r69,lp231d65f454r70,lp231d65f454r71,lp231d65f454r49,lp231d65f454r72,lp231d65f454r73,lp231d65f454r74],[12,12,4,12,8,3,8,12]⟩,⟨[lp231d65f454r9,lp231d65f454r59,lp231d65f454r69,lp231d65f454r70,lp231d65f454r71,lp231d65f454r49,lp231d65f454r72,lp231d65f454r75],[12,8,4,4,12,8,3,12]⟩]
private theorem lp231d65f454k5:FQ.allOk 8 lp231d65f454c5=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c6:List FQ.C:=[⟨[lp231d65f454r20,lp231d65f454r34,lp231d65f454r39,lp231d65f454r40,lp231d65f454r76,lp231d65f454r77,lp231d65f454r78,lp231d65f454r79,lp231d65f454r80,lp231d65f454r81],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp231d65f454r9,lp231d65f454r34,lp231d65f454r60,lp231d65f454r82,lp231d65f454r62,lp231d65f454r83,lp231d65f454r84,lp231d65f454r85,lp231d65f454r86,lp231d65f454r87],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp231d65f454r9,lp231d65f454r88,lp231d65f454r89,lp231d65f454r90,lp231d65f454r91,lp231d65f454r92,lp231d65f454r93,lp231d65f454r94,lp231d65f454r95,lp231d65f454r96],[210,5,210,5,11,54,10,1,5,183]⟩]
private theorem lp231d65f454k6:FQ.allOk 9 lp231d65f454c6=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c7:List FQ.C:=[⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r9,lp231d65f454r60,lp231d65f454r34,lp231d65f454r99,lp231d65f454r100,lp231d65f454r101,lp231d65f454r102,lp231d65f454r103,lp231d65f454r104,lp231d65f454r105,lp231d65f454r106,lp231d65f454r107,lp231d65f454r108,lp231d65f454r109],[1,1186085496,21017677515,6153324256,2829004229,100,1192335637,1774882019,11923339372,11923355372,6153305256,16000,-2875938654,1592261319,1249553792,819337984]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r9,lp231d65f454r60,lp231d65f454r34,lp231d65f454r100,lp231d65f454r101,lp231d65f454r102,lp231d65f454r103,lp231d65f454r104,lp231d65f454r105,lp231d65f454r106,lp231d65f454r107,lp231d65f454r108,lp231d65f454r110,lp231d65f454r111],[1,1186085496,21017677515,6153324256,2829004229,1192335637,1774882019,11923339372,11923355372,6153305256,16000,-2875938654,1592261319,1249553792,100,819337984]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r113,lp231d65f454r9,lp231d65f454r34,lp231d65f454r99,lp231d65f454r100,lp231d65f454r114,lp231d65f454r115,lp231d65f454r116,lp231d65f454r117,lp231d65f454r105,lp231d65f454r118,lp231d65f454r119,lp231d65f454r120],[2,2372170992,3184522638,28287288900,26054676642,5658008458,200,2384671274,3549764038,28287282900,12306610512,31712711100,47693421488,13562030673,2499107584,1638675968]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r113,lp231d65f454r9,lp231d65f454r34,lp231d65f454r100,lp231d65f454r114,lp231d65f454r115,lp231d65f454r116,lp231d65f454r117,lp231d65f454r105,lp231d65f454r118,lp231d65f454r110,lp231d65f454r111],[2,2372170992,3184522638,2499107584,28287288900,26054676642,5658008458,2384671274,3549764038,28287282900,12306610512,31712711100,47693421488,13562030673,200,1638675968]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r113,lp231d65f454r9,lp231d65f454r34,lp231d65f454r99,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r116,lp231d65f454r117,lp231d65f454r105,lp231d65f454r123,lp231d65f454r124],[2,2372170992,3184522638,2499107584,6000,54341959542,5658008458,200,2384671274,28287282900,3549764038,12306610512,59999994000,47693421488,11923354705,1638675968]⟩]
private theorem lp231d65f454k7:FQ.allOk 15 lp231d65f454c7=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c8:List FQ.C:=[⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r126,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r129,lp231d65f454r130,lp231d65f454r131],[62,73537300752,98720201778,77472335104,2723592081779,6991237629056,119929394739,175398262198,6200,13419331742,315946720502,94779789381,4172865571896,-676470738141,60505477752,50798955008,131979225830]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r126,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r130,lp231d65f454r133],[2,2372170992,3184522638,2499107584,27276869,118175366216,60505477752,21434796597,5658008458,200,2384671274,2384671274,16719939795,40922665800,-6207319875,1638675968,3549764038]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r126,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r129,lp231d65f454r110,lp231d65f454r111],[4,4744341984,6369045276,4998215168,79924244593,333969243477,65989612915,26895655023,11316016916,2994460529,11868870624,21015705457,167039668512,-26613695902,1774882019,400,3277351936]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r134,lp231d65f454r128,lp231d65f454r135,lp231d65f454r129,lp231d65f454r130],[12,14233025952,19107135828,14994645504,254581567210,1109054432619,269835891441,33948050748,1200,53246436618,36587379252,536398655028,18293701602,-91818929822,2994460529,5324646057,9832055808]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r134,lp231d65f454r128,lp231d65f454r135,lp231d65f454r129,lp231d65f454r110,lp231d65f454r111],[12,14233025952,19107135828,14994645504,254581567210,1109054432619,269835891441,33948050748,53246436618,36587379252,536398655028,18293701602,-91818929822,2994460529,5324646057,1200,9832055808]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r128,lp231d65f454r135,lp231d65f454r137,lp231d65f454r130],[6,7116512976,9553567914,7497322752,166058745210,106441957336,16974025374,600,144230038866,10649286126,5988,96536517386,71540126244,-73160671715,2384671274,180000107976,4916027904]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r128,lp231d65f454r135,lp231d65f454r137,lp231d65f454r110,lp231d65f454r111],[6,7116512976,9553567914,7497322752,166058745210,106441957336,16974025374,144230038866,10649286126,5988,96536517386,71540126244,-73160671715,2384671274,180000107976,600,4916027904]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r139,lp231d65f454r140,lp231d65f454r130,lp231d65f454r141],[8,9488683968,12738090552,9996430336,92757756466,280480383135,22632033832,800,95386842976,4161991094,211991296166,-53445334788,81187786824,61697849381,4769342548,6554703872,171089124242]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r126,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r142],[18,21349538928,28660703742,22491968256,1145486712888,1148936086102,50922076122,1800,107310195354,1996,214620396696,394315021482,754620702660,-120251997285,182672520354,14748083712,10731019735]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r143,lp231d65f454r103,lp231d65f454r128,lp231d65f454r130,lp231d65f454r144,lp231d65f454r145],[20,23721709920,31845226380,24991075840,141959849880,257361172080,176934394840,56580084580,2000,300000179960,35497640380,7664402920,242299308900,-133613336970,16386759680,9038330813,2885025557]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r139,lp231d65f454r130,lp231d65f454r146],[2,2372170992,3184522638,2499107584,47693461472,79966144078,43812778834,5961674193,5658008458,200,23846710744,48076679622,-13361333697,20296946706,17885034555,1638675968,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r147],[12,14233025952,19107135828,14994645504,95387066912,336716588028,262876673004,143080252488,33948050748,1200,47693425480,143080264464,216919939512,-80168002182,121781680236,9832055808,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r148],[24,28466051904,38214271656,29989291008,286160984784,864206877976,525753346008,286160504976,67896101496,2400,47693425480,286160528928,529226729984,-160336004364,243563360472,19664111616,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r135,lp231d65f454r138,lp231d65f454r140,lp231d65f454r110,lp231d65f454r111],[30,35582564880,47767839570,37486613760,447126338885,1914893543370,657191742390,84870126870,178850285670,357700661160,1257701171100,-200419995475,1996,304454200590,17885031561,3000,24580139520]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r102,lp231d65f454r114,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r149,lp231d65f454r130,lp231d65f454r150,lp231d65f454r141],[10,11860854960,15922613190,12495537920,357173195290,28290042290,1000,11539103340,49818083970,69415469750,100339519020,-66806668485,32069263780,3986177808,8193379840,1975500377,139340338010]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r149,lp231d65f454r130,lp231d65f454r142],[10,11860854960,15922613190,12495537920,636381474725,638297767950,28290042290,1000,59616791830,119233553720,219063884190,419233703740,-66806668485,101484733530,499,8193379840,5961677686]⟩]
private theorem lp231d65f454k8:FQ.allOk 16 lp231d65f454c8=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c9:List FQ.C:=[⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r145],[2,2372170992,3184522638,2499107584,27676455527,15753101165,5658008458,200,11923356370,15753103161,43812778834,8093607583,36153323252,-13361333697,12203339123,1638675968,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r149,lp231d65f454r130,lp231d65f454r146],[4,4744341984,6369045276,4998215168,37467876499,43429558700,11316016916,400,19582849952,63778844928,28110571536,72306646504,-26722667394,12483321876,1192335637,3277351936,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r147],[12,14233025952,19107135828,14994645504,189905445902,94518606990,33948050748,1200,47693425480,94518618966,262876673004,48561645498,216919939512,-80168002182,73220034738,9832055808,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r148],[24,28466051904,38214271656,29989291008,379810891804,189037213980,67896101496,2400,47693425480,189037237932,525753346008,97123290996,529226729984,-160336004364,146440069476,19664111616,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r149,lp231d65f454r130,lp231d65f454r152,lp231d65f454r153,lp231d65f454r141],[10,11860854960,15922613190,12495537920,348957294860,28290042290,1000,17748820190,18893854680,128680481060,21319503940,-66806668485,1154013222,8193379840,2832164586,1975500377,139340338010]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r149,lp231d65f454r130,lp231d65f454r142],[10,11860854960,15922613190,12495537920,317232590750,28290042290,1000,59616791830,119233553720,219063884190,100084819765,319148883975,-66806668485,101484733530,499,8193379840,5961677686]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r145],[2,2372170992,3184522638,2499107584,11923392362,56119431338,43812778834,23846708748,5658008458,200,11923356370,23846710744,36153323252,-13361333697,20296946706,1638675968,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r149,lp231d65f454r130,lp231d65f454r146],[4,4744341984,6369045276,4998215168,17885106539,88392149936,63778844928,71540130236,11316016916,400,47693421488,72306646504,-26722667394,40593893412,1192335637,3277351936,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r149,lp231d65f454r130,lp231d65f454r154],[4,4744341984,6369045276,4998215168,17885106539,88392149936,63778844928,71540130236,11316016916,400,47693421488,72306646504,-26722667394,40593893412,1192335637,3277351936,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r149,lp231d65f454r130,lp231d65f454r155,lp231d65f454r141],[130,154191114480,206993971470,162441992960,3527093825765,367770549770,13000,230734662470,890820984795,403660141000,1751866268860,198133536140,-868486690305,53795811881,106513937920,3951000754,1771914386590]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r149,lp231d65f454r130,lp231d65f454r156,lp231d65f454r141],[140,166051969440,222916584660,174937530880,3795369504090,396060592060,14000,248483482660,1011012608870,264513965520,1801526734840,298473055160,-935293358790,59757490066,114707317760,1975500377,1871744717060]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r156,lp231d65f454r142],[60,71165129760,95535679140,74973227520,1903395579430,169740253740,6000,357700651180,715401322320,1314383365020,600508858710,1914893403650,-400840010910,608908401180,49160279040,499,35770063122]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r136,lp231d65f454r101,lp231d65f454r143,lp231d65f454r117,lp231d65f454r103,lp231d65f454r128,lp231d65f454r135,lp231d65f454r149,lp231d65f454r110,lp231d65f454r111],[90,106747694640,143303518710,112459841280,2490881178150,771628865150,254610380610,1263450043110,159739381710,1800000900120,473047175920,1973102433540,-572409760795,5770051114,45000026994,9000,73740418560]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r139,lp231d65f454r157,lp231d65f454r130],[2,2372170992,3184522638,2499107584,79966144078,37851136641,5961674193,5658008458,200,23846710744,5961642193,48076679622,-13361333697,20296946706,17885034555,1192335637,1638675968]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r139,lp231d65f454r157,lp231d65f454r110,lp231d65f454r111],[2,2372170992,3184522638,2499107584,79966144078,37851136641,5961674193,5658008458,23846710744,5961642193,48076679622,-13361333697,20296946706,17885034555,1192335637,200,1638675968]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r158,lp231d65f454r130,lp231d65f454r150,lp231d65f454r141],[10,11860854960,15922613190,12495537920,98080786380,428504965750,28290042290,1000,109610751090,9622802630,180063075180,-66806668485,91861930900,1993088904,8193379840,3968589281,199133005130]⟩]
private theorem lp231d65f454k9:FQ.allOk 16 lp231d65f454c9=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c10:List FQ.C:=[⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r158,lp231d65f454r130,lp231d65f454r142],[10,11860854960,15922613190,12495537920,636381372430,638297618250,28290042290,1000,59616851710,119233553720,219063884190,419233623900,-66806668485,101484733530,998,8193379840,5961677187]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r144,lp231d65f454r145],[20,23721709920,31845226380,24991075840,186381247140,247914319780,56580084580,2000,300000179960,67147723480,257361172080,171319383960,-133613336970,31650083100,16386759680,9038330813,2885025557]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r158,lp231d65f454r130,lp231d65f454r146],[22,26093880912,35029749018,27490183424,387904505387,155399078260,62238093038,2200,155399100216,446170498064,106914717968,493073406732,-146974670667,116351695798,3577006911,18025435648,9538685096]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r158,lp231d65f454r130,lp231d65f454r153,lp231d65f454r141],[10,11860854960,15922613190,12495537920,367842180890,28290042290,1000,17748820190,20976892050,18893854680,128680481060,21319503940,-66806668485,1993088904,8193379840,3968589281,199133005130]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r152,lp231d65f454r142],[10,11860854960,15922613190,12495537920,317232603225,28290042290,1000,59616791830,119233553720,219063884190,100084819765,319148883975,-66806668485,101484733530,8193379840,499,5961677686]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r158,lp231d65f454r130,lp231d65f454r146],[22,26093880912,35029749018,27490183424,327892696087,772317377528,446170498064,262313796228,62238093038,2200,262313818184,493073406732,-146974670667,223266413766,3577006911,18025435648,9538685096]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r158,lp231d65f454r130,lp231d65f454r154],[22,26093880912,35029749018,27490183424,327892696087,772317377528,446170498064,262313796228,62238093038,2200,262313818184,493073406732,-146974670667,223266413766,3577006911,18025435648,9538685096]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r158,lp231d65f454r130,lp231d65f454r155,lp231d65f454r141],[250,296521374000,398065329750,312388448000,9017468004605,707251057250,25000,443720504750,306149890795,1107320651960,3534499168980,215500456020,-1670166712125,53795811881,204834496000,15874357124,4938639235440]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r151,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r155,lp231d65f454r142],[30,35582564880,47767839570,37486613760,951697789715,84870126870,3000,178850335570,357700661160,657191682510,300254429355,957446681865,-200420005455,304454200590,24580139520,499,17885031561]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r158,lp231d65f454r130,lp231d65f454r156,lp231d65f454r141],[130,154191114480,206993971470,162441992960,4762105405165,367770549770,13000,230734662470,213170757435,245620110840,1672846253780,277153551220,-868486690305,29878745033,106513937920,3968589281,2549043173880]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r144,lp231d65f454r145],[40,47443419840,63690452760,49982151680,526219008660,757021653060,596168098580,113160169160,4000,357701051020,476934214880,484598617800,-267226673940,405938934120,32773519360,5961696181,17885016559]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r128,lp231d65f454r135,lp231d65f454r158,lp231d65f454r110,lp231d65f454r111],[50,59304274800,79613065950,62477689600,933822606810,462016056190,141450211450,1051916900570,88744051050,49900,779470963220,596167718700,-284672069335,9872254618,15000008998,5000,40966899200]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r159,lp231d65f454r130,lp231d65f454r150,lp231d65f454r141],[10,11860854960,15922613190,12495537920,61540823140,461723114150,28290042290,1000,89679862050,29553691670,153488556460,-66806668485,71931041860,2657451872,8193379840,3304226313,219063894170]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r159,lp231d65f454r130,lp231d65f454r142],[10,11860854960,15922613190,12495537920,417317508200,638297668150,219063894170,28290042290,1000,59616841730,119233553720,419233643860,-66806668485,101484733530,998,8193379840,5961677187]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r159,lp231d65f454r130,lp231d65f454r146],[20,23721709920,31845226380,24991075840,754097092065,799661440780,238467087480,56580084580,2000,238467107440,438127788340,480766796220,-133613336970,202969467060,3577006911,16386759680,8346349459]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r147],[12,14233025952,19107135828,14994645504,358263739916,336716588028,143080252488,33948050748,1200,47693425480,143080264464,262876673004,216919939512,-80168002182,121781680236,9832055808,1192335637]⟩]
private theorem lp231d65f454k10:FQ.allOk 16 lp231d65f454c10=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c11:List FQ.C:=[⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r148],[24,28466051904,38214271656,29989291008,811914330792,864206877976,286160504976,67896101496,2400,47693425480,286160528928,525753346008,529226729984,-160336004364,243563360472,19664111616,1192335637]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r159,lp231d65f454r130,lp231d65f454r153,lp231d65f454r141],[10,11860854960,15922613190,12495537920,391094884770,28290042290,1000,17748820190,37585966250,18893854680,128680481060,21319503940,-66806668485,2657451872,8193379840,3304226313,219063894170]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r159,lp231d65f454r130,lp231d65f454r146],[20,23721709920,31845226380,24991075840,315969303725,799661440780,438127788340,238467087480,56580084580,2000,238467107440,480766796220,-133613336970,202969467060,3577006911,16386759680,8346349459]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r159,lp231d65f454r130,lp231d65f454r154],[20,23721709920,31845226380,24991075840,315969303725,799661440780,438127788340,238467087480,56580084580,2000,238467107440,480766796220,-133613336970,202969467060,3577006911,16386759680,8346349459]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r159,lp231d65f454r130,lp231d65f454r155,lp231d65f454r141],[190,225356244240,302529650610,237415220480,7348197152805,537510803510,19000,337227583610,598485437795,755490396480,2643182718920,206816996080,-1269326701215,53795811881,155674216960,9912678939,4162213989230]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r155,lp231d65f454r142],[30,35582564880,47767839570,37486613760,1909144471580,1914893363730,84870126870,3000,178850335570,357700661160,657191682510,1257701111220,-200420005455,304454200590,24580139520,499,17885031561]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r101,lp231d65f454r102,lp231d65f454r143,lp231d65f454r103,lp231d65f454r104,lp231d65f454r128,lp231d65f454r159,lp231d65f454r130,lp231d65f454r156,lp231d65f454r141],[400,474434198400,636904527600,499821516800,15709879917060,1131601691600,40000,709952807600,1437354123740,755754187200,5147219242400,852780157600,-2672266739400,119514980132,327735193600,9912678939,8762555766800]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r128,lp231d65f454r138,lp231d65f454r130,lp231d65f454r156,lp231d65f454r142],[60,71165129760,95535679140,74973227520,3818288983080,3829786807300,169740253740,6000,357700651180,715401322320,1314383365020,2515402262360,-400840010910,608908401180,49160279040,499,35770063122]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r128,lp231d65f454r135,lp231d65f454r159,lp231d65f454r110,lp231d65f454r111],[60,71165129760,95535679140,74973227520,1210587182160,651919325915,169740253740,1442300388660,106492861260,59880,927865151365,715401262440,-356606492200,8846703742,22500013497,6000,49160279040]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r126,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r160,lp231d65f454r129,lp231d65f454r161],[4,4744341984,6369045276,4998215168,79924244593,333969243477,65989612915,26895655023,11316016916,400,2994460529,11868870624,21015705457,167039668512,-26613695902,1774882019,3277351936]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r134,lp231d65f454r160,lp231d65f454r135,lp231d65f454r129,lp231d65f454r161],[12,14233025952,19107135828,14994645504,254581567210,1109054432619,269835891441,33948050748,1200,53246436618,36587379252,536398655028,18293701602,-91818929822,2994460529,5324646057,9832055808]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r102,lp231d65f454r114,lp231d65f454r117,lp231d65f454r160,lp231d65f454r135,lp231d65f454r138,lp231d65f454r137,lp231d65f454r161],[6,7116512976,9553567914,7497322752,22978492722,106441957336,16974025374,600,144230038866,71540126244,71540132232,96536517386,-73160671715,2384671274,60890840118,180000107976,4916027904]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r160,lp231d65f454r135,lp231d65f454r138,lp231d65f454r140,lp231d65f454r161],[30,35582564880,47767839570,37486613760,447126338885,1914893543370,657191742390,84870126870,3000,178850285670,357700661160,1257701171100,-200419995475,1996,304454200590,17885031561,24580139520]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r143,lp231d65f454r117,lp231d65f454r103,lp231d65f454r160,lp231d65f454r135,lp231d65f454r149,lp231d65f454r161],[90,106747694640,143303518710,112459841280,2490881178150,771628865150,254610380610,9000,1263450043110,159739381710,1800000900120,473047175920,1973102433540,-572409760795,5770051114,45000026994,73740418560]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r160,lp231d65f454r138,lp231d65f454r139,lp231d65f454r157,lp231d65f454r161],[2,2372170992,3184522638,2499107584,79966144078,37851136641,5961674193,5658008458,200,23846710744,5961642193,48076679622,-13361333697,20296946706,17885034555,1192335637,1638675968]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r160,lp231d65f454r135,lp231d65f454r158,lp231d65f454r161],[50,59304274800,79613065950,62477689600,933822606810,462016056190,141450211450,5000,1051916900570,88744051050,49900,779470963220,596167718700,-284672069335,9872254618,15000008998,40966899200]⟩]
private theorem lp231d65f454k11:FQ.allOk 16 lp231d65f454c11=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c12:List FQ.C:=[⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r160,lp231d65f454r135,lp231d65f454r159,lp231d65f454r161],[60,71165129760,95535679140,74973227520,1210587182160,651919325915,169740253740,6000,1442300388660,106492861260,59880,927865151365,715401262440,-356606492200,8846703742,22500013497,49160279040]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r126,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r162,lp231d65f454r129,lp231d65f454r161],[4,4744341984,6369045276,4998215168,79924244593,333969243477,65989612915,26895655023,11316016916,400,2994460529,11868870624,21015705457,167039668512,26613695902,1774882019,3277351936]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r127,lp231d65f454r103,lp231d65f454r104,lp231d65f454r134,lp231d65f454r162,lp231d65f454r135,lp231d65f454r129,lp231d65f454r161],[12,14233025952,19107135828,14994645504,254581567210,1109054432619,269835891441,33948050748,1200,53246436618,36587379252,536398655028,18293701602,91818929822,2994460529,5324646057,9832055808]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r102,lp231d65f454r114,lp231d65f454r117,lp231d65f454r162,lp231d65f454r135,lp231d65f454r138,lp231d65f454r137,lp231d65f454r161],[6,7116512976,9553567914,7497322752,22978492722,106441957336,16974025374,600,144230038866,71540126244,71540132232,96536517386,73160671715,2384671274,60890840118,180000107976,4916027904]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r125,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r114,lp231d65f454r104,lp231d65f454r162,lp231d65f454r135,lp231d65f454r138,lp231d65f454r140,lp231d65f454r161],[30,35582564880,47767839570,37486613760,447126338885,1914893543370,657191742390,84870126870,3000,178850285670,357700661160,1257701171100,200419995475,1996,304454200590,17885031561,24580139520]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r143,lp231d65f454r117,lp231d65f454r103,lp231d65f454r162,lp231d65f454r135,lp231d65f454r149,lp231d65f454r161],[90,106747694640,143303518710,112459841280,2490881178150,771628865150,254610380610,9000,1263450043110,159739381710,1800000900120,473047175920,1973102433540,572409760795,5770051114,45000026994,73740418560]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r76,lp231d65f454r34,lp231d65f454r99,lp231d65f454r114,lp231d65f454r117,lp231d65f454r104,lp231d65f454r162,lp231d65f454r138,lp231d65f454r139,lp231d65f454r157,lp231d65f454r161],[2,2372170992,3184522638,2499107584,79966144078,37851136641,5961674193,5658008458,200,23846710744,5961642193,48076679622,13361333697,20296946706,17885034555,1192335637,1638675968]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r162,lp231d65f454r135,lp231d65f454r158,lp231d65f454r161],[50,59304274800,79613065950,62477689600,933822606810,462016056190,141450211450,5000,1051916900570,88744051050,49900,779470963220,596167718700,284672069335,9872254618,15000008998,40966899200]⟩,⟨[lp231d65f454r97,lp231d65f454r98,lp231d65f454r112,lp231d65f454r121,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r99,lp231d65f454r136,lp231d65f454r101,lp231d65f454r114,lp231d65f454r117,lp231d65f454r103,lp231d65f454r162,lp231d65f454r135,lp231d65f454r159,lp231d65f454r161],[60,71165129760,95535679140,74973227520,1210587182160,651919325915,169740253740,6000,1442300388660,106492861260,59880,927865151365,715401262440,356606492200,8846703742,22500013497,49160279040]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r132,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r115,lp231d65f454r165,lp231d65f454r110,lp231d65f454r166,lp231d65f454r128,lp231d65f454r167,lp231d65f454r109,lp231d65f454r168],[2,3184522638,9760227962,9760211962,4102203504,200,2384671274,6762951390,3549764038,33830942022,2372170992,75895963870,10000,613124425,51795624992,2499107584,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r115,lp231d65f454r166,lp231d65f454r128,lp231d65f454r167,lp231d65f454r169,lp231d65f454r170,lp231d65f454r168],[2,3184522638,2499107584,9760227962,9760211962,4102203504,200,2384671274,6762951390,3549764038,33830942022,10000,613124425,51795624992,75895963870,-2372170992,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r115,lp231d65f454r166,lp231d65f454r128,lp231d65f454r167,lp231d65f454r171,lp231d65f454r172,lp231d65f454r168],[2,3184522638,2499107584,9760227962,9760211962,4102203504,200,2384671274,6762951390,3549764038,33830942022,10000,613124425,51795624992,-75105240206,790723664,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r115,lp231d65f454r166,lp231d65f454r128,lp231d65f454r167,lp231d65f454r173,lp231d65f454r174,lp231d65f454r168],[2,3184522638,2499107584,9760227962,9760211962,4102203504,200,2384671274,6762951390,3549764038,33830942022,10000,613124425,51795624992,73523792878,2372170992,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r120,lp231d65f454r9,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r115,lp231d65f454r165,lp231d65f454r110,lp231d65f454r166,lp231d65f454r175,lp231d65f454r176,lp231d65f454r160,lp231d65f454r108,lp231d65f454r168],[2,2499107584,45032673602,9760211962,4102203504,200,2384671274,3549764038,40593893412,2372170992,21103062306,2997286572,48798348420,2997276572,613124425,3184522638,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r125,lp231d65f454r9,lp231d65f454r177,lp231d65f454r34,lp231d65f454r107,lp231d65f454r100,lp231d65f454r101,lp231d65f454r114,lp231d65f454r178,lp231d65f454r179,lp231d65f454r180,lp231d65f454r181,lp231d65f454r182,lp231d65f454r183,lp231d65f454r184],[2,2372170992,10000,19225238665,1437977327,5658008458,200,2384671274,2513201659,1036562379,22810148365,1226248850,27547499300,30067457106,3184522638,2499107584,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r125,lp231d65f454r9,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r101,lp231d65f454r181,lp231d65f454r185,lp231d65f454r109,lp231d65f454r186,lp231d65f454r187,lp231d65f454r73,lp231d65f454r96],[2,2372170992,3184522638,10000,42035387030,9760211962,4102203504,200,2384671274,3549764038,30067457106,613124425,2499107584,1638675968,51795624992,43591179984,47693421488]⟩]
private theorem lp231d65f454k12:FQ.allOk 16 lp231d65f454c12=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c13:List FQ.C:=[⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r9,lp231d65f454r132,lp231d65f454r188,lp231d65f454r34,lp231d65f454r107,lp231d65f454r100,lp231d65f454r101,lp231d65f454r189,lp231d65f454r115,lp231d65f454r190,lp231d65f454r165,lp231d65f454r110,lp231d65f454r166,lp231d65f454r167,lp231d65f454r191],[2,3184522638,2499107584,6648513375,12306563179,12306618516,5658008458,200,2384670607,3549764038,667,47693419487,667,2372170992,67691551526,10667,47693418820,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r165,lp231d65f454r110,lp231d65f454r193,lp231d65f454r194,lp231d65f454r191],[10,15922613190,12495537920,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,11860854960,172297319382,20770054781,155386874976,8193379840]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r165,lp231d65f454r110,lp231d65f454r128,lp231d65f454r194,lp231d65f454r109,lp231d65f454r168],[10,15922613190,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,11860854960,172297319382,28963434621,155386874976,12495537920,8193379840]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r128,lp231d65f454r194,lp231d65f454r169,lp231d65f454r170,lp231d65f454r168],[10,15922613190,12495537920,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,28963434621,155386874976,172297319382,-11860854960,8193379840]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r128,lp231d65f454r194,lp231d65f454r171,lp231d65f454r172,lp231d65f454r168],[10,15922613190,12495537920,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,28963434621,155386874976,-168343701062,3953618320,8193379840]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r128,lp231d65f454r194,lp231d65f454r173,lp231d65f454r174,lp231d65f454r168],[10,15922613190,12495537920,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,28963434621,155386874976,160436464422,11860854960,8193379840]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r143,lp231d65f454r114,lp231d65f454r115,lp231d65f454r190,lp231d65f454r165,lp231d65f454r166,lp231d65f454r175,lp231d65f454r176,lp231d65f454r195,lp231d65f454r162,lp231d65f454r168],[2,3184522638,2499107584,6738680400,5658008458,200,2384671274,4592631184,3549764038,38032510774,2384671274,2372170992,12844131552,27695286114,10459450278,40922665800,6207319875,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r143,lp231d65f454r114,lp231d65f454r115,lp231d65f454r190,lp231d65f454r165,lp231d65f454r166,lp231d65f454r175,lp231d65f454r176,lp231d65f454r195,lp231d65f454r196,lp231d65f454r168],[2,3184522638,2499107584,6738680400,5658008458,200,2384671274,4592631184,3549764038,38032510774,2384671274,2372170992,12844131552,27695286114,10459450278,40922665800,6207319875,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r143,lp231d65f454r114,lp231d65f454r115,lp231d65f454r190,lp231d65f454r165,lp231d65f454r166,lp231d65f454r175,lp231d65f454r176,lp231d65f454r195,lp231d65f454r197,lp231d65f454r168],[2,3184522638,2499107584,6738680400,5658008458,200,2384671274,4592631184,3549764038,38032510774,2384671274,2372170992,12844131552,27695286114,10459450278,40922665800,6207319875,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r132,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r115,lp231d65f454r110,lp231d65f454r166,lp231d65f454r179,lp231d65f454r108,lp231d65f454r198,lp231d65f454r199,lp231d65f454r200,lp231d65f454r201],[1,1186085496,4880113981,4266981556,1437977327,100,1192335637,3381475695,1774882019,16915471011,36761896439,5000,613124425,1592261319,1249553792,12948906248,12948906248,819337984]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r132,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r115,lp231d65f454r110,lp231d65f454r166,lp231d65f454r179,lp231d65f454r202,lp231d65f454r109,lp231d65f454r199,lp231d65f454r203,lp231d65f454r186],[1,1186085496,4880113981,4266981556,1437977327,100,1192335637,3381475695,1774882019,16915471011,36761896439,5000,613124425,1592261319,1249553792,12948906248,12948906248,819337984]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r132,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r114,lp231d65f454r115,lp231d65f454r166,lp231d65f454r179,lp231d65f454r181,lp231d65f454r202,lp231d65f454r204,lp231d65f454r199,lp231d65f454r205,lp231d65f454r186],[1,1186085496,4880113981,4266981556,1437977327,100,1192335637,3381475695,1774882019,16915471011,5000,613124425,15033728553,1592261319,1249553792,12948906248,12948906248,819337984]⟩,⟨[lp231d65f454r163,lp231d65f454r9,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r115,lp231d65f454r178,lp231d65f454r165,lp231d65f454r166,lp231d65f454r206,lp231d65f454r180,lp231d65f454r207,lp231d65f454r208,lp231d65f454r169,lp231d65f454r209,lp231d65f454r199],[2,7925921519,9760211962,4102203504,200,2384671274,3549764038,8218871022,16187511195,2372170992,10000,2452497700,17686149481,3184522638,2499107584,8148642518,1638675968,8960982158]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r110,lp231d65f454r166,lp231d65f454r210,lp231d65f454r211,lp231d65f454r160,lp231d65f454r108,lp231d65f454r168],[2,2372170992,2499107584,25987323860,19372414197,23772010972,18114002514,200,2384671274,3549764038,13531297804,35739966896,10000,9131685029,-32903712001,7619023930,3184522638,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r9,lp231d65f454r60,lp231d65f454r34,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r110,lp231d65f454r212,lp231d65f454r211,lp231d65f454r213,lp231d65f454r201,lp231d65f454r214,lp231d65f454r215],[1,1186085496,1592261319,1249553792,1333090455,2603560218,15747958387,100,1192335637,1774882019,6765648902,11416523409,6459477079,-13225125981,2510749876,819337984,6459482079,10315417940]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r166,lp231d65f454r211,lp231d65f454r181,lp231d65f454r213,lp231d65f454r201,lp231d65f454r216],[6,7116512976,9553567914,7497322752,51675960632,121566723002,42811933690,25837908316,600,7154013822,10649292114,40593893412,36054455324,-40593893412,9014584494,8605022177,4916027904,87730385956]⟩]
private theorem lp231d65f454k13:FQ.allOk 17 lp231d65f454c13=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c14:List FQ.C:=[⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r110,lp231d65f454r211,lp231d65f454r217,lp231d65f454r108,lp231d65f454r198,lp231d65f454r218],[10,11860854960,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,160436464422,-155386874976,28963434621,15922613190,12495537920,8193379840]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r125,lp231d65f454r9,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r122,lp231d65f454r110,lp231d65f454r211,lp231d65f454r185,lp231d65f454r109,lp231d65f454r186,lp231d65f454r73,lp231d65f454r219,lp231d65f454r220],[10,11860854960,15922613190,50000,54790060174,100596684802,72306642512,1000,11923356370,238467107440,160436464422,-155386874976,28963434621,12495537920,8193379840,10773399952,17748820190,155386874976]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r9,lp231d65f454r34,lp231d65f454r107,lp231d65f454r101,lp231d65f454r189,lp231d65f454r166,lp231d65f454r211,lp231d65f454r181,lp231d65f454r185,lp231d65f454r109,lp231d65f454r186,lp231d65f454r221,lp231d65f454r222,lp231d65f454r96,lp231d65f454r223],[2,2372170992,3184522638,102801937314,5658008458,200,3549764038,2384671274,122384749266,40922665800,111912788706,-6207319875,2499107584,1638675968,-62384755266,38537994526,47693421488,120000067992]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r9,lp231d65f454r192,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r190,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r226,lp231d65f454r227,lp231d65f454r228],[12,14233025952,14994645504,12526061749,29835629806,33948050748,1200,8983381587,77638022786,282361941214,190995348752,501119005536,418661358700,-79841087706,19107135828,5324646057,9832055808,55759920590]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r192,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r190,lp231d65f454r224,lp231d65f454r211,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r226,lp231d65f454r227,lp231d65f454r229,lp231d65f454r230,lp231d65f454r73],[78,92514668688,97465195776,44022771814,220662329862,7800,13419333738,474665383724,1841105054588,5415960571704,4640131752190,-878748242709,124196382882,79582845948,63908362752,179890586310,2252439008066,1865334382276]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r190,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r231,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r227,lp231d65f454r232],[2,2372170992,2499107584,88629341414,57198153342,5658008458,200,2384671274,13531297804,14453950940,12069269666,25061182468,15861483332,31912743378,-6207319875,3184522638,1638675968,3549764038]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r113,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r211,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r138,lp231d65f454r233,lp231d65f454r234,lp231d65f454r227,lp231d65f454r235],[10,11860854960,12495537920,838467377440,1689852565538,1989852535538,28290042290,1000,119233553720,1376934694880,2904206675290,-545657154075,15922613190,101484733530,838467427440,53846726744,8193379840,95770097118]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r9,lp231d65f454r192,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r166,lp231d65f454r211,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r138,lp231d65f454r233,lp231d65f454r234,lp231d65f454r227,lp231d65f454r228],[2,2372170992,2499107584,64263894788,31923365706,5658008458,200,23846710744,59999994000,20000013328,70067483762,-13361333697,3184522638,20296946706,40000022664,1192335637,1638675968,100000006664]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r231,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r138,lp231d65f454r236,lp231d65f454r227,lp231d65f454r237,lp231d65f454r230,lp231d65f454r238],[2,2372170992,2499107584,110827963790,6648576054,5658008458,200,23846710744,41044845434,30067457106,-10284680071,3184522638,20296946706,6648576054,1638675968,2384671274,13297162108,35386810976]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r190,lp231d65f454r211,lp231d65f454r231,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r138,lp231d65f454r234,lp231d65f454r227,lp231d65f454r230,lp231d65f454r239],[36,42699077856,44983936512,132611947472,101844152244,3600,264331846536,109939297904,104681116756,209362161656,750576461420,-49014664185,57321407484,200436093852,21462041466,29496167424,180000,765957369444]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r113,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r224,lp231d65f454r211,lp231d65f454r240,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r138,lp231d65f454r241,lp231d65f454r242,lp231d65f454r227,lp231d65f454r73],[2,2372170992,2499107584,81489214033,5658008458,200,23846710744,31923361714,83846728772,3992,70067483762,-13361333697,3184522638,20296946706,21906389417,1192335637,1638675968,105753096157]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r181,lp231d65f454r225,lp231d65f454r108,lp231d65f454r138,lp231d65f454r243,lp231d65f454r244,lp231d65f454r227],[6,7116512976,7497322752,380679159870,11821484668,16974025374,600,71540132232,548857657202,191156948078,537700787100,400976153206,-75854070201,9553567914,60890840118,71540126244,7154013822,4916027904]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r190,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r231,lp231d65f454r181,lp231d65f454r197,lp231d65f454r226,lp231d65f454r168],[12,14233025952,19107135828,14994645504,196323346893,43233858841,33948050748,1200,8983381587,77638022786,196766390818,161159718946,441447745924,59671259612,418661358700,79841087706,5324646057,9832055808]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r211,lp231d65f454r231,lp231d65f454r181,lp231d65f454r197,lp231d65f454r138,lp231d65f454r233,lp231d65f454r234,lp231d65f454r168],[2,2372170992,3184522638,2499107584,8076646958,95352933742,27659464918,5658008458,200,23846710744,20000013328,31923365706,70067483762,13361333697,20296946706,8076656958,1192335637,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r224,lp231d65f454r211,lp231d65f454r231,lp231d65f454r240,lp231d65f454r181,lp231d65f454r197,lp231d65f454r138,lp231d65f454r242,lp231d65f454r168],[4,4744341984,6369045276,4998215168,31540091564,87625557668,11316016916,400,47693421488,23812795522,47591673826,20016963953,20016971937,140134967524,26722667394,40593893412,2384671274,3277351936]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r181,lp231d65f454r197,lp231d65f454r138,lp231d65f454r243,lp231d65f454r244,lp231d65f454r168],[6,7116512976,9553567914,7497322752,380679159870,11821484668,16974025374,600,71540132232,548857657202,191156948078,537700787100,400976153206,75854070201,60890840118,71540126244,7154013822,4916027904]⟩]
private theorem lp231d65f454k14:FQ.allOk 17 lp231d65f454c14=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c15:List FQ.C:=[⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r190,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r231,lp231d65f454r181,lp231d65f454r245,lp231d65f454r226,lp231d65f454r168],[12,14233025952,19107135828,14994645504,196323346893,43233858841,33948050748,1200,8983381587,77638022786,196766390818,161159718946,441447745924,59671259612,418661358700,79841087706,5324646057,9832055808]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r211,lp231d65f454r231,lp231d65f454r181,lp231d65f454r245,lp231d65f454r138,lp231d65f454r233,lp231d65f454r234,lp231d65f454r168],[2,2372170992,3184522638,2499107584,8076646958,95352933742,27659464918,5658008458,200,23846710744,20000013328,31923365706,70067483762,13361333697,20296946706,8076656958,1192335637,1638675968]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r224,lp231d65f454r211,lp231d65f454r231,lp231d65f454r240,lp231d65f454r181,lp231d65f454r245,lp231d65f454r138,lp231d65f454r242,lp231d65f454r168],[4,4744341984,6369045276,4998215168,31540091564,87625557668,11316016916,400,47693421488,23812795522,47591673826,20016963953,20016971937,140134967524,26722667394,40593893412,2384671274,3277351936]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r119,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r181,lp231d65f454r245,lp231d65f454r138,lp231d65f454r243,lp231d65f454r244,lp231d65f454r168],[6,7116512976,9553567914,7497322752,380679159870,11821484668,16974025374,600,71540132232,548857657202,191156948078,537700787100,400976153206,75854070201,60890840118,71540126244,7154013822,4916027904]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r247],[10,15922613190,12495537920,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,-155386874976,-172297319382,-11860854960,8193379840,28963434621]⟩,⟨[lp231d65f454r163,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r248,lp231d65f454r108],[10,12495537920,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,-155386874976,-172297319382,-11860854960,8193379840,28963434621,15922613190]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r226,lp231d65f454r250,lp231d65f454r251,lp231d65f454r73,lp231d65f454r96,lp231d65f454r252],[30,47767839570,37486613760,84870126870,3000,10861152048,558020756206,1809468005976,1802282278838,-35582564880,24580139520,292381134621,24908917062,46389207678,1138016491168,899999910000,559090567056,693426643564]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r9,lp231d65f454r60,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r226,lp231d65f454r96,lp231d65f454r253],[4,6369045276,4998215168,81120849357,15241603648,11316016916,400,2994460529,135241591648,51723599296,167039668512,182575512068,-4744341984,3277351936,26613695902,1774882019,77638022786,71649101728]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r122,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r226,lp231d65f454r73,lp231d65f454r220,lp231d65f454r254],[12,19107135828,14994645504,120147237016,49528471359,33948050748,1200,8983381587,232914068358,84540565144,181754654712,191518765532,-14233025952,9832055808,5324646057,359999964000,107473652592,319364350824]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r122,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r226,lp231d65f454r250,lp231d65f454r73,lp231d65f454r220,lp231d65f454r230],[78,124196382882,97465195776,220662329862,7800,13419333738,1423996151172,1841105054588,5415960571704,4547617083502,-92514668688,63908362752,878748242709,79582845948,179890586310,2339999766000,518688155538,2252439008066]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r226,lp231d65f454r73,lp231d65f454r96,lp231d65f454r251,lp231d65f454r230,lp231d65f454r255,lp231d65f454r256],[201,320044525119,251160312192,568629850029,20100,189722172570,658991115239,2416381970622,4980175734745,-238403184696,164686934784,49937290467,6029999397000,4293815954874,3914371609734,1098400745144,157002123951,4093335884694]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r257,lp231d65f454r73,lp231d65f454r96,lp231d65f454r251,lp231d65f454r1],[6,9553567914,7497322752,45692038348,16974025374,600,7154013822,38537994526,122767997400,174469875038,-7116512976,4916027904,18621959625,10649292114,179999982000,121781680236,128772236820,174362419434]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r34,lp231d65f454r107,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r226,lp231d65f454r73,lp231d65f454r96,lp231d65f454r251,lp231d65f454r258,lp231d65f454r259],[12,19107135828,14994645504,33948050748,1200,148855022354,122231732069,393318426492,463881641392,-14233025952,9832055808,61874324532,5324646057,211144941646,232914068358,232914068358,8983381587,363794822135]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r122,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r257,lp231d65f454r73,lp231d65f454r220,lp231d65f454r253],[8,12738090552,9996430336,22632033832,800,9538685096,162375573648,232534153779,51400968657,163690663200,232558596228,-9488683968,6554703872,24829279500,14199056152,7465822221,50927867,171594460026]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r138,lp231d65f454r233,lp231d65f454r236,lp231d65f454r234,lp231d65f454r260],[30,47767839570,37486613760,7584959828934,7646492361494,84870126870,3000,357700661160,4130804084640,8677037460990,-35582564880,24580139520,1636971462225,304454200590,1676934904880,838467377440,161540180232,287310291354]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r138,lp231d65f454r233,lp231d65f454r234,lp231d65f454r251,lp231d65f454r73,lp231d65f454r1],[10,15922613190,12495537920,28290042290,1000,119233553720,48076659622,251923470338,450016732758,-11860854960,8193379840,66806668485,101484733530,48076709622,5961678185,167310253362,299999970000,122910474926]⟩]
private theorem lp231d65f454k15:FQ.allOk 17 lp231d65f454c15=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c16:List FQ.C:=[⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r138,lp231d65f454r233,lp231d65f454r251,lp231d65f454r73,lp231d65f454r261,lp231d65f454r259],[2,3184522638,2499107584,6153295256,5658008458,200,23846710744,6153305256,40001896626,-2372170992,1638675968,1437977327,20296946706,6153305256,53846726744,59999994000,2384671274,54341997542]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r101,lp231d65f454r166,lp231d65f454r211,lp231d65f454r231,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r234,lp231d65f454r221,lp231d65f454r222,lp231d65f454r96],[2,3184522638,2499107584,35736111876,5658008458,200,3549764038,10000,20000013328,40000022664,67695312770,-2372170992,1638675968,13361333697,1192335637,-135736218532,8076656958,47693421488]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r138,lp231d65f454r242,lp231d65f454r73,lp231d65f454r262,lp231d65f454r1],[2,3184522638,2499107584,15770047778,5658008458,200,23846710744,31923367702,83846748732,67695312770,-2372170992,1638675968,13361333697,20296946706,1192335637,83846706740,1996,43812776838]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r138,lp231d65f454r241,lp231d65f454r73,lp231d65f454r263,lp231d65f454r236,lp231d65f454r264],[2,3184522638,2499107584,33604161482,5658008458,200,23846710744,20000013328,67695312770,-2372170992,1638675968,13361333697,20296946706,37868072270,57868043606,31923365706,40000022664,1192335637]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r113,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r224,lp231d65f454r211,lp231d65f454r240,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r138,lp231d65f454r241,lp231d65f454r73,lp231d65f454r265],[2,3184522638,2499107584,81489214033,5658008458,200,23846710744,31923361714,83846728772,3992,67695312770,-2372170992,1638675968,13361333697,20296946706,21906389417,105753096157,1192335637]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r114,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r246,lp231d65f454r170,lp231d65f454r218,lp231d65f454r249,lp231d65f454r138,lp231d65f454r243,lp231d65f454r244],[6,9553567914,7497322752,380679159870,11821484668,16974025374,600,71540132232,548857657202,191156948078,537700787100,393859640230,-7116512976,4916027904,75854070201,60890840118,71540126244,7154013822]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r211,lp231d65f454r171,lp231d65f454r172,lp231d65f454r218,lp231d65f454r266],[10,15922613190,12495537920,50000,54790060174,56883089068,87730385956,100596684802,72306642512,1000,11923356370,17748820190,67656489020,-155386874976,-168343701062,3953618320,8193379840,28963434621]⟩,⟨[lp231d65f454r163,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r211,lp231d65f454r231,lp231d65f454r171,lp231d65f454r172,lp231d65f454r218,lp231d65f454r267,lp231d65f454r108,lp231d65f454r198],[4,20000,57008178452,92937544392,13919558134,2603541218,400,4769342548,7099528076,27062595608,-27062595608,43865192978,2846828340,1581447328,3277351936,-1574184045,6369045276,4998215168]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r60,lp231d65f454r132,lp231d65f454r34,lp231d65f454r107,lp231d65f454r189,lp231d65f454r114,lp231d65f454r190,lp231d65f454r166,lp231d65f454r224,lp231d65f454r211,lp231d65f454r231,lp231d65f454r171,lp231d65f454r172,lp231d65f454r218,lp231d65f454r268],[2,3184522638,2499107584,88629341414,57198153342,5658008458,200,2384671274,3549764038,13531297804,14453950940,12069269666,25061182468,15861483332,30331296050,790723664,1638675968,6207319875]⟩,⟨[lp231d65f454r163,lp231d65f454r119,lp231d65f454r120,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r211,lp231d65f454r231,lp231d65f454r173,lp231d65f454r174,lp231d65f454r218],[1,1592261319,1249553792,5000,13202588583,21135474038,1049456030,4266981556,1437977327,100,1192335637,1774882019,6765648902,-7815104932,9654478207,596481311,1186085496,819337984]⟩]
private theorem lp231d65f454k16:FQ.allOk 17 lp231d65f454c16=true:=by decide +kernel
@[reducible] private noncomputable def lp231d65f454c17:List FQ.C:=[⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r110,lp231d65f454r179,lp231d65f454r108,lp231d65f454r198,lp231d65f454r269,lp231d65f454r270,lp231d65f454r201],[5,5930427480,25000,27395030087,28441544534,43865192978,21334907780,7189886635,500,5961678185,8874410095,33828244510,80218232211,28963434621,7961306595,6247768960,19423359372,19423359372,4096689920]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r110,lp231d65f454r179,lp231d65f454r202,lp231d65f454r109,lp231d65f454r269,lp231d65f454r271,lp231d65f454r186],[5,5930427480,25000,27395030087,28441544534,43865192978,21334907780,7189886635,500,5961678185,8874410095,33828244510,80218232211,28963434621,7961306595,6247768960,19423359372,19423359372,4096689920]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r110,lp231d65f454r179,lp231d65f454r202,lp231d65f454r204,lp231d65f454r269,lp231d65f454r272,lp231d65f454r186],[5,5930427480,25000,27395030087,28441544534,43865192978,21334907780,7189886635,500,5961678185,8874410095,33828244510,80218232211,28963434621,7961306595,6247768960,19423359372,19423359372,4096689920]⟩,⟨[lp231d65f454r163,lp231d65f454r98,lp231d65f454r125,lp231d65f454r9,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r178,lp231d65f454r110,lp231d65f454r179,lp231d65f454r180,lp231d65f454r273,lp231d65f454r274,lp231d65f454r269,lp231d65f454r184],[12,14233025952,60000,52664963289,97312827546,51203778672,17255727924,1200,14308027644,21298584228,39094297782,63140233563,92409508020,52826534876,20288307509,19107135828,14994645504,34101781332,9832055808]⟩,⟨[lp231d65f454r163,lp231d65f454r125,lp231d65f454r9,lp231d65f454r60,lp231d65f454r192,lp231d65f454r34,lp231d65f454r164,lp231d65f454r107,lp231d65f454r100,lp231d65f454r114,lp231d65f454r190,lp231d65f454r165,lp231d65f454r179,lp231d65f454r198,lp231d65f454r273,lp231d65f454r274,lp231d65f454r169,lp231d65f454r275,lp231d65f454r269],[5,25000,27395030087,28441544534,43865192978,21334907780,7189886635,500,5961678185,8874410095,33828244510,5930427480,28963434621,2979096023,7961306595,3268672937,86148659691,4096689920,19423359372]⟩]
private theorem lp231d65f454k17:FQ.allOk 18 lp231d65f454c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x259:MixRules62 .psi 512 ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp231d65f454k7 0 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 re ezr erz kwz z0x0 z0x1 z0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp231d65f454k7 1 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 re ezr erz kwz z0x0 z0x1 z0x2 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp231d65f454k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp231d65f454k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.pay.floor av ezr erz z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp231d65f454k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz av ezr erz az z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 av ezr erz az z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.floor ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.limit ut erz z0x0 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ez ezr hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ez ezr hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp231d65f454k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.pole.1 re un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp231d65f454k5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp231d65f454k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp231d65f454k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz av ezr erz az z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut erz z0x0 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp231d65f454k5 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp231d65f454k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp231d65f454k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz av ezr erz az z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut erz z0x0 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp231d65f454k7 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp231d65f454k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uv uk ez kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp231d65f454k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um ut uk ez kwz d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 0 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 9 ζ h.q.hL h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp231d65f454k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 10 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 11 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 12 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp231d65f454k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp231d65f454k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 13 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp231d65f454k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp231d65f454k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 6 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor un ut uv av cm ie gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 7 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor un ut uv av cm ie gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 8 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor un ut uv av cm ie gr her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp231d65f454k17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs hL hX d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 9 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL hX d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp231d65f454k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp231d65f454k17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 10 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax2 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp231d65f454k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp231d65f454k17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 11 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uv ie hs g0x0 wax1 wax2 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp231d65f454k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp231d65f454k17 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av ur hg hs rv lmu xmu d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.cz h.pay.pos h.pay.pole.1 ut ur hs rv g0x0 wax0 wax1 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp231d65f454k17 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hs hX lmu2 xmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 12 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ur cm ie hk rv lmu2 xmu2 g0x0 y2 d0x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lp231d65f454k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp231d65f454k5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
     ·rcases step53 r (460) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp231d65f454k5 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 d0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 d0x1 d1x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg high.eq wax0 wax1 wax2 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp231d65f454k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lp231d65f454k6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp231d65f454k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x2 d2x0 d3x1 d3x2
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp231d65f454k4 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x2 d2x0 d2x1 d2x5 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp231d65f454k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 3 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 4 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0
         ·exact False.elim (FQ.f1 lp231d65f454k0 0 d0x0 d5x4)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 d2x2 d3x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 7 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d3x0
       ·rcases step53 k (426) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz ut high.w2 g0x0 wax0 wax1 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 9 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.cz ut av high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x3 d1x2 d3x0 d4x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 10 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lp231d65f454k4 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp231d65f454k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz ut lm high.eq high.w2 high.w5 g0x0 wax0 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k14 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp231d65f454k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz ut lm high.eq high.w2 high.w5 g0x0 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 5 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp231d65f454k0 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp231d65f454k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0)
      ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact False.elim (FQ.f6 lp231d65f454k4 3 h.q.hv.1 h.q.ha ie lm g0x0 d3x0 d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases splitGap53 h.q.hp (by decide) (341) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 6 ζ h.q.hL h.q.hX h.b0 h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d4x0 d5x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 7 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.pay.floor ie lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d7x0 d8x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·rcases step53 k (725) with d9x0|d9x0
            ·exact False.elim (FQ.f8 lp231d65f454k5 6 h.q.hv.1 ie lm high.eq g0x0 d0x0 d8x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor um lm high.eq g0x0 g0x1 y2 d2x1 d6x0 d7x2 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 9 ζ h.q.hL h.q.hX h.b0 h.cz h.pay.floor um lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d4x0 d6x0 d7x2 d8x0
         ·exact False.elim (FQ.f1 lp231d65f454k0 0 d1x0 d6x4)
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 r (682) with d7x0|d7x0
          ·exact False.elim (FQ.f6 lp231d65f454k4 3 h.q.hv.1 h.q.ha ie lm g0x0 d3x0 d7x0)
          ·rcases step53 p (279) with d8x0|d8x0
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact False.elim (FQ.f9 lp231d65f454k6 2 h.q.hv.1 h.pay.floor ie high.eq high.w5 g0x0 d0x0 d7x0 d8x0 d9x0)
            ·rcases step53 T (355) with d10x0|d10x0
             ·rcases splitGap53 h.modT (by decide) (88) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.hX,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,g0x1,y2,d0x0,d2x1,d5x0,d6x0,d8x0,d9x0,d11x0]
              ·exact False.elim (FQ.f2 lp231d65f454k1 3 un d10x0 d11x0)
             ·rcases step53 k (724) with d11x0|d11x0
              ·exact False.elim (FQ.f8 lp231d65f454k5 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d0x0 d11x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 10 ζ h.q.hL h.q.hX h.b0 h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d2x1 d5x0 d6x0 d7x0 d9x0 d10x0 d11x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 11 ζ h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d0x0 d4x0 d5x0 d6x0 d7x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 12 ζ h.q.hL h.q.hX h.b0 h.cz ie lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d5x0 d6x0 d7x0 d8x0 d9x0
         ·rcases splitGap53 h.q.hp (by decide) (341) with d7x0|d7x0
          ·exact False.elim (FQ.f6 lp231d65f454k4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d6x2 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 13 ζ h.q.hL h.q.hX h.b0 h.cz h.pay.floor um ie lm high.eq g0x0 g0x1 y2 d0x0 d4x0 d5x0 d6x2 d7x0
        ·exact False.elim (FQ.f2 lp231d65f454k1 4 un d4x0 d5x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp231d65f454k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0)
     ·rcases step53 r (682) with d3x0|d3x0
      ·exact False.elim (FQ.f5 lp231d65f454k3 0 h.q.ha high.eq g0x0 d1x1 d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (798) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 14 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x2 d1x3 d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k15 15 ζ h.q.hL h.q.hX h.b0 h.cz ut lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 0 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d3x0 d4x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 1 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x3 d4x0 d4x1 d4x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lp231d65f454k0 1 d1x0 d3x0)
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 2 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·exact False.elim (FQ.f3 lp231d65f454k2 4 h.q.he.2 d1x1 d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 3 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 4 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut lm high.eq high.w5 g0x0 g0x1 y2 d0x0 d1x0 d1x1 d2x0 d3x3
     ·exact False.elim (FQ.f6 lp231d65f454k4 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 5 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 5 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av high.eq high.w2 g0x0 g0x1 y2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 8 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp231d65f454k16 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x259

section ProofsLocalPay71PriceProofG25663x302
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpfa40fcf390r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpfa40fcf390r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpfa40fcf390r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lpfa40fcf390r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lpfa40fcf390r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpfa40fcf390r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpfa40fcf390r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpfa40fcf390r7:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lpfa40fcf390r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lpfa40fcf390r9:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lpfa40fcf390r10:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpfa40fcf390r11:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def lpfa40fcf390r12:FQ.R:=.le (.v 1) (.mul (2) (.k 512))
private noncomputable def lpfa40fcf390r13:FQ.R:=.le (.v 1) (.mul (3) (.k 512))
private noncomputable def lpfa40fcf390r14:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpfa40fcf390r15:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpfa40fcf390r16:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpfa40fcf390r17:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpfa40fcf390r18:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpfa40fcf390r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def lpfa40fcf390r20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def lpfa40fcf390r21:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpfa40fcf390r22:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpfa40fcf390r23:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpfa40fcf390r24:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpfa40fcf390r25:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def lpfa40fcf390r26:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def lpfa40fcf390r27:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lpfa40fcf390r28:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpfa40fcf390r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lpfa40fcf390r30:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpfa40fcf390r31:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpfa40fcf390r32:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lpfa40fcf390r33:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpfa40fcf390r34:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpfa40fcf390r35:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpfa40fcf390r36:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpfa40fcf390r37:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpfa40fcf390r38:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpfa40fcf390r39:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpfa40fcf390r40:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpfa40fcf390r41:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpfa40fcf390r42:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpfa40fcf390r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lpfa40fcf390r44:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpfa40fcf390r45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 512))
private noncomputable def lpfa40fcf390r46:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpfa40fcf390r47:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpfa40fcf390r48:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpfa40fcf390r49:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpfa40fcf390r50:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lpfa40fcf390r51:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpfa40fcf390r52:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpfa40fcf390r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lpfa40fcf390r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lpfa40fcf390r55:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpfa40fcf390r56:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpfa40fcf390r57:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lpfa40fcf390r58:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpfa40fcf390r59:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lpfa40fcf390r60:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lpfa40fcf390r61:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpfa40fcf390r62:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpfa40fcf390r63:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpfa40fcf390r64:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lpfa40fcf390r65:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lpfa40fcf390r66:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpfa40fcf390r67:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29766848874) (.v 2))) (.mul (9071073438) (.v 3))) (.mul (18263654589) (.sub (.v 4) (.v 5)))) (.mul (-27334712027) (.v 6))) (.mul (-385746893) (.sub (.v 7) (.v 5)))) (.mul (3728324814) (.v 8))) (.mul (818312003) (.v 9))) (.mul (1624133669) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (1293133774) (.v 12))) (.mul (1683118477) (.v 13))) (.mul (32145581) (.v 14))) (.mul (373305664) (.v 15))) (.k 0)
private noncomputable def lpfa40fcf390r68:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpfa40fcf390r69:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpfa40fcf390r70:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpfa40fcf390r71:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpfa40fcf390r72:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpfa40fcf390r73:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpfa40fcf390r74:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpfa40fcf390r75:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpfa40fcf390r76:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpfa40fcf390r77:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpfa40fcf390r78:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpfa40fcf390r79:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpfa40fcf390r80:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpfa40fcf390r81:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpfa40fcf390r82:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lpfa40fcf390r83:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r84:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lpfa40fcf390r85:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpfa40fcf390r86:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpfa40fcf390r87:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lpfa40fcf390r88:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpfa40fcf390r89:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lpfa40fcf390r90:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r91:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpfa40fcf390r92:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpfa40fcf390r93:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpfa40fcf390r94:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpfa40fcf390r95:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def lpfa40fcf390r96:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpfa40fcf390r97:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lpfa40fcf390r98:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpfa40fcf390r99:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpfa40fcf390r100:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpfa40fcf390r101:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpfa40fcf390r102:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpfa40fcf390r103:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpfa40fcf390r104:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpfa40fcf390r105:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpfa40fcf390r106:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpfa40fcf390r107:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpfa40fcf390r108:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpfa40fcf390r109:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpfa40fcf390r110:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpfa40fcf390r111:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpfa40fcf390r112:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpfa40fcf390r113:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpfa40fcf390r114:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpfa40fcf390r115:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lpfa40fcf390r116:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpfa40fcf390r117:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lpfa40fcf390r118:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpfa40fcf390r119:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpfa40fcf390r120:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpfa40fcf390r121:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lpfa40fcf390r122:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lpfa40fcf390r123:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def lpfa40fcf390r124:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpfa40fcf390r125:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpfa40fcf390r126:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpfa40fcf390r127:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lpfa40fcf390r128:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpfa40fcf390r129:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lpfa40fcf390r130:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpfa40fcf390r131:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpfa40fcf390r132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpfa40fcf390r133:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpfa40fcf390r134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpfa40fcf390r135:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpfa40fcf390r136:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpfa40fcf390r137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpfa40fcf390r138:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpfa40fcf390r139:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpfa40fcf390r140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpfa40fcf390r141:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpfa40fcf390r142:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpfa40fcf390r143:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpfa40fcf390r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpfa40fcf390r145:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def lpfa40fcf390r146:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpfa40fcf390r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpfa40fcf390r148:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpfa40fcf390r149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpfa40fcf390r150:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lpfa40fcf390r151:FQ.R:=.le (.mul (-8) (.k 512)) (.v 14)
private noncomputable def lpfa40fcf390r152:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpfa40fcf390r153:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def lpfa40fcf390r154:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpfa40fcf390r155:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpfa40fcf390r156:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpfa40fcf390r157:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpfa40fcf390r158:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29766848874) (.v 2))) (.mul (9071073438) (.v 3))) (.mul (18263654589) (.sub (.v 4) (.v 5)))) (.mul (-27334712027) (.v 6))) (.mul (-385746893) (.sub (.v 7) (.v 5)))) (.mul (3728324814) (.v 8))) (.mul (5000) (.v 6))) (.mul (818312003) (.v 9))) (.mul (1624133669) (.v 10))) (.mul (-16110779707) (.v 11))) (.mul (30000000100) (.v 12))) (.mul (1293133774) (.v 13))) (.mul (1683118477) (.v 14))) (.mul (32145581) (.v 15))) (.mul (373305664) (.v 16))) (.k 0)
private noncomputable def lpfa40fcf390r159:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lpfa40fcf390r160:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpfa40fcf390r161:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r162:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpfa40fcf390r163:FQ.R:=.le (.mul (-6) (.k 512)) (.v 16)
private noncomputable def lpfa40fcf390r164:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lpfa40fcf390r165:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lpfa40fcf390r166:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpfa40fcf390r167:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lpfa40fcf390r168:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpfa40fcf390r169:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lpfa40fcf390r170:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lpfa40fcf390r171:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpfa40fcf390r172:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lpfa40fcf390r173:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpfa40fcf390r174:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def lpfa40fcf390r175:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpfa40fcf390r176:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lpfa40fcf390r177:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lpfa40fcf390r178:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lpfa40fcf390r179:FQ.R:=.le (.mul (9) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r180:FQ.R:=.le (.mul (3) (.k 512)) (.v 16)
private noncomputable def lpfa40fcf390r181:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpfa40fcf390r182:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpfa40fcf390r183:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lpfa40fcf390r184:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lpfa40fcf390r185:FQ.R:=.le (.mul (15) (.k 512)) (.v 16)
private noncomputable def lpfa40fcf390r186:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpfa40fcf390r187:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpfa40fcf390r188:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpfa40fcf390r189:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lpfa40fcf390r190:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r191:FQ.R:=.le (.mul (-2) (.k 512)) (.v 16)
private noncomputable def lpfa40fcf390r192:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lpfa40fcf390r193:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lpfa40fcf390r194:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def lpfa40fcf390r195:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def lpfa40fcf390r196:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lpfa40fcf390r197:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lpfa40fcf390r198:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpfa40fcf390r199:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lpfa40fcf390r200:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpfa40fcf390r201:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lpfa40fcf390r202:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lpfa40fcf390r203:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpfa40fcf390r204:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpfa40fcf390r205:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpfa40fcf390r206:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lpfa40fcf390r207:FQ.R:=.le (.mul (-5) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r208:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lpfa40fcf390r209:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lpfa40fcf390r210:FQ.R:=.le (.mul (2) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r211:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lpfa40fcf390r212:FQ.R:=.le (.mul (0) (.k 512)) (.v 16)
private noncomputable def lpfa40fcf390r213:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lpfa40fcf390r214:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 127))
private noncomputable def lpfa40fcf390r215:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lpfa40fcf390r216:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpfa40fcf390r217:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lpfa40fcf390r218:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r219:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lpfa40fcf390r220:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lpfa40fcf390r221:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r222:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lpfa40fcf390r223:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpfa40fcf390r224:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lpfa40fcf390r225:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lpfa40fcf390r226:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpfa40fcf390r227:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lpfa40fcf390r228:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpfa40fcf390r229:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lpfa40fcf390r230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lpfa40fcf390r231:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lpfa40fcf390r232:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lpfa40fcf390r233:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lpfa40fcf390r234:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lpfa40fcf390r235:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lpfa40fcf390r236:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpfa40fcf390r237:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpfa40fcf390r238:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lpfa40fcf390r239:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpfa40fcf390r240:FQ.R:=.le (.mul (-8) (.k 512)) (.v 15)
private noncomputable def lpfa40fcf390r241:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpfa40fcf390r242:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpfa40fcf390r243:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lpfa40fcf390r244:FQ.R:=.le (.mul (-4) (.k 512)) (.v 16)
private noncomputable def lpfa40fcf390r245:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lpfa40fcf390r246:FQ.R:=.le (.v 18) (.k 512)
private noncomputable def lpfa40fcf390r247:FQ.R:=.le (.v 18) (.mul (2) (.k 512))
private noncomputable def lpfa40fcf390r248:FQ.R:=.le (.v 18) (.mul (3) (.k 512))
private noncomputable def lpfa40fcf390r249:FQ.R:=.le (.sub (.v 18) (.k 512)) (.v 13)
private noncomputable def lpfa40fcf390r250:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lpfa40fcf390r251:FQ.R:=.le (.sub (.v 17) (.v 18)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpfa40fcf390r252:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 18))
private noncomputable def lpfa40fcf390r253:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lpfa40fcf390r254:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lpfa40fcf390r255:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lpfa40fcf390r256:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lpfa40fcf390r257:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lpfa40fcf390r258:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpfa40fcf390r259:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpfa40fcf390r260:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lpfa40fcf390r261:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lpfa40fcf390r262:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lpfa40fcf390r263:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def lpfa40fcf390r264:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
private noncomputable def lpfa40fcf390r265:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lpfa40fcf390r266:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lpfa40fcf390r267:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lpfa40fcf390r268:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lpfa40fcf390r269:FQ.R:=.le (.sub (.v 19) (.k 512)) (.v 13)
private noncomputable def lpfa40fcf390r270:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lpfa40fcf390r271:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
private noncomputable def lpfa40fcf390r272:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 20))) (.v 16)
private noncomputable def lpfa40fcf390r273:FQ.R:=.le (.mul (4) (.v 11)) (.v 20)
@[reducible] private noncomputable def lpfa40fcf390c0:List FQ.C:=[⟨[lpfa40fcf390r0,lpfa40fcf390r1],[1,1]⟩,⟨[lpfa40fcf390r1,lpfa40fcf390r0],[1,1]⟩,⟨[lpfa40fcf390r2,lpfa40fcf390r3],[1,1]⟩]
private theorem lpfa40fcf390k0:FQ.allOk 1 lpfa40fcf390c0=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c1:List FQ.C:=[⟨[lpfa40fcf390r0,lpfa40fcf390r4,lpfa40fcf390r5],[1,2,1]⟩,⟨[lpfa40fcf390r6,lpfa40fcf390r7,lpfa40fcf390r8],[2,1,1]⟩,⟨[lpfa40fcf390r9,lpfa40fcf390r10,lpfa40fcf390r11],[4,1,1]⟩,⟨[lpfa40fcf390r9,lpfa40fcf390r10,lpfa40fcf390r12],[4,1,1]⟩,⟨[lpfa40fcf390r9,lpfa40fcf390r10,lpfa40fcf390r13],[4,1,1]⟩,⟨[lpfa40fcf390r6,lpfa40fcf390r14,lpfa40fcf390r15],[1,1,1]⟩]
private theorem lpfa40fcf390k1:FQ.allOk 2 lpfa40fcf390c1=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c2:List FQ.C:=[⟨[lpfa40fcf390r16,lpfa40fcf390r17],[1,1]⟩,⟨[lpfa40fcf390r18,lpfa40fcf390r19],[1,1]⟩,⟨[lpfa40fcf390r20,lpfa40fcf390r21],[1,1]⟩,⟨[lpfa40fcf390r21,lpfa40fcf390r20],[1,1]⟩]
private theorem lpfa40fcf390k2:FQ.allOk 3 lpfa40fcf390c2=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c3:List FQ.C:=[⟨[lpfa40fcf390r22,lpfa40fcf390r23,lpfa40fcf390r24,lpfa40fcf390r25,lpfa40fcf390r26],[4,4,4,1,4]⟩,⟨[lpfa40fcf390r6,lpfa40fcf390r27,lpfa40fcf390r28,lpfa40fcf390r29,lpfa40fcf390r30,lpfa40fcf390r31,lpfa40fcf390r32],[10,12,-6,1,-6,2,10]⟩,⟨[lpfa40fcf390r6,lpfa40fcf390r33,lpfa40fcf390r34,lpfa40fcf390r35,lpfa40fcf390r36,lpfa40fcf390r37],[2,1,1,1,-3,1]⟩]
private theorem lpfa40fcf390k3:FQ.allOk 6 lpfa40fcf390c3=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c4:List FQ.C:=[⟨[lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r38,lpfa40fcf390r39,lpfa40fcf390r40,lpfa40fcf390r41,lpfa40fcf390r42,lpfa40fcf390r43,lpfa40fcf390r44],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r38,lpfa40fcf390r39,lpfa40fcf390r40,lpfa40fcf390r41,lpfa40fcf390r42,lpfa40fcf390r45,lpfa40fcf390r44],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r38,lpfa40fcf390r39,lpfa40fcf390r40,lpfa40fcf390r41,lpfa40fcf390r42,lpfa40fcf390r46,lpfa40fcf390r44],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpfa40fcf390r22,lpfa40fcf390r47,lpfa40fcf390r48,lpfa40fcf390r39,lpfa40fcf390r49,lpfa40fcf390r50,lpfa40fcf390r51,lpfa40fcf390r52,lpfa40fcf390r53],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpfa40fcf390r22,lpfa40fcf390r47,lpfa40fcf390r48,lpfa40fcf390r39,lpfa40fcf390r49,lpfa40fcf390r50,lpfa40fcf390r51,lpfa40fcf390r52,lpfa40fcf390r54],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpfa40fcf390k4:FQ.allOk 8 lpfa40fcf390c4=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c5:List FQ.C:=[⟨[lpfa40fcf390r6,lpfa40fcf390r33,lpfa40fcf390r38,lpfa40fcf390r39,lpfa40fcf390r55,lpfa40fcf390r56,lpfa40fcf390r57,lpfa40fcf390r58,lpfa40fcf390r59,lpfa40fcf390r60],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r48,lpfa40fcf390r61,lpfa40fcf390r50,lpfa40fcf390r62,lpfa40fcf390r63,lpfa40fcf390r64,lpfa40fcf390r65,lpfa40fcf390r66],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem lpfa40fcf390k5:FQ.allOk 9 lpfa40fcf390c5=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c6:List FQ.C:=[⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r22,lpfa40fcf390r69,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r74,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r77,lpfa40fcf390r78,lpfa40fcf390r79,lpfa40fcf390r80,lpfa40fcf390r81],[1,3728324814,8091895079,3200,30000000100,818312003,1624133669,5426626506,12451287590,5426623306,9456801131,-9071060638,1293133774,1683118477,32145581,373305664]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r22,lpfa40fcf390r69,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r74,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r77,lpfa40fcf390r78,lpfa40fcf390r79,lpfa40fcf390r80,lpfa40fcf390r82,lpfa40fcf390r83],[1,3728324814,8091895079,3200,818312003,1624133669,5426626506,12451287590,5426623306,9456801131,-9071060638,1293133774,1683118477,32145581,30000000100,373305664]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r85,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r92,lpfa40fcf390r93,lpfa40fcf390r94,lpfa40fcf390r95],[2,7456649628,2586267548,60000006000,60000000200,1636624006,17877907696,10271591295,64291162,3366236954,746611328,14629640358,54669424054,41086365338,59533697748,59999974000]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r96,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r88,lpfa40fcf390r97,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r92,lpfa40fcf390r94,lpfa40fcf390r98],[2,7456649628,2586267548,32000,60000006000,60000000200,1636624006,17877907696,64291162,-4728410205,3366236954,746611328,14629640358,54669456054,59533697748,18913640662]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r102],[4,14913299256,5172535096,65330491946,143618784882,54669456054,54669456054,120000000400,3273248012,35755815392,44008356162,17877907617,128582324,6732473908,1493222656,29259280716,126181086838]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r93,lpfa40fcf390r103,lpfa40fcf390r104,lpfa40fcf390r105,lpfa40fcf390r106],[4,14913299256,5172535096,120000012000,120000000400,3273248012,6496534676,17877907617,128582324,6732473908,1493222656,126181086838,119067395496,54669456054,71511630784,109338848108]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r107,lpfa40fcf390r88,lpfa40fcf390r97,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r92,lpfa40fcf390r108,lpfa40fcf390r94],[2,7456649628,2586267548,59999974000,60000000200,1636624006,17877907696,32000,64291162,-4728402205,3366236954,746611328,14629640358,54669424054,18913640662,59533697748]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r109,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r110,lpfa40fcf390r103,lpfa40fcf390r105,lpfa40fcf390r106],[4,14913299256,5172535096,82172730676,120000000400,3273248012,6496534676,37827281324,17877907617,128582324,6732473908,1493222656,71511630784,-28098797936,71511630784,109338848108]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r88,lpfa40fcf390r97,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r94,lpfa40fcf390r105,lpfa40fcf390r92,lpfa40fcf390r111],[3,11184974442,3879401322,18913592662,61629548007,9456820331,9456820331,90000000300,2454936009,96436743,-2364205142,5049355431,1119916992,51473265298,43888921074,63090543419,4872401007]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r112,lpfa40fcf390r113,lpfa40fcf390r88,lpfa40fcf390r97,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r94,lpfa40fcf390r92,lpfa40fcf390r114],[4,14913299256,5172535096,37827217324,82172730676,120000000400,3273248012,20691280108,37827281324,128582324,-79,6732473908,1493222656,119067395496,71511630784,6496534676]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r22,lpfa40fcf390r71,lpfa40fcf390r112,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r113,lpfa40fcf390r101,lpfa40fcf390r107,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r82,lpfa40fcf390r83],[4,14913299256,5172535096,6732473908,119999948000,3273248012,10962732720,6496534676,9728547388,37827281324,109338848108,71511630784,17877907617,128582324,120000000400,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r112,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r113,lpfa40fcf390r101,lpfa40fcf390r107,lpfa40fcf390r88,lpfa40fcf390r117,lpfa40fcf390r118],[4,14913299256,5172535096,6732473908,119999948000,120000000400,3273248012,10962732720,6496534676,9728547388,37827281324,109338848108,71511630784,128582324,17877907617,1493222656]⟩]
private theorem lpfa40fcf390k6:FQ.allOk 16 lpfa40fcf390c6=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c7:List FQ.C:=[⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r120,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r124,lpfa40fcf390r90],[4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,120000000400,1649114343,27635147047,135525108204,9769782688,-28610638814,128582324,1624133669,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r120,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r124,lpfa40fcf390r82,lpfa40fcf390r83],[4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,1649114343,27635147047,135525108204,9769782688,-28610638814,128582324,1624133669,120000000400,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r125,lpfa40fcf390r124,lpfa40fcf390r90],[4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,120000000400,27635147047,135525108204,16366240060,-30809457938,128582324,549704781,1624133669,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r125,lpfa40fcf390r124,lpfa40fcf390r82,lpfa40fcf390r83],[4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,27635147047,135525108204,16366240060,-30809457938,128582324,549704781,1624133669,120000000400,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r125,lpfa40fcf390r127,lpfa40fcf390r90],[12,44739897768,15517605288,20197421724,80662751124,9877181356,360000001200,260778004512,19489604028,18140011632,195312852272,116337451992,-137414881607,385746972,3273248012,309876724692,4479667968]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r125,lpfa40fcf390r127,lpfa40fcf390r82,lpfa40fcf390r83],[12,44739897768,15517605288,20197421724,80662751124,9877181356,260778004512,19489604028,18140011632,195312852272,116337451992,-137414881607,385746972,3273248012,309876724692,360000001200,4479667968]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r128,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r129,lpfa40fcf390r130,lpfa40fcf390r90,lpfa40fcf390r131],[2,7456649628,2586267548,3366236954,25255790270,60000000200,3248267338,31970271816,33863043604,16714820435,41648561559,-12718656749,64291162,4824489424,818312003,746611328,17832098878]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r132],[2,7456649628,2586267548,3366236954,72090635816,77956882754,3023335272,60000000200,8183120030,17877907696,17832098878,68012360842,-12718656749,64291162,14629640358,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r90,lpfa40fcf390r133],[2,7456649628,2586267548,3366236954,379714319,9269296529,60000000200,24549360090,3248267338,17217222334,1465858818,26486518863,2547400602,-12718656749,64291162,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r129,lpfa40fcf390r90,lpfa40fcf390r134],[2,7456649628,2586267548,3366236954,29709176848,45224402634,17832098878,7114895287,60000000200,17877907696,43463000752,-12718656749,64291162,14629640358,12274680045,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r135],[12,44739897768,15517605288,20197421724,154317733876,173148975444,116337451992,360000001200,32732480120,107267446176,106992593268,211679284332,-76311940494,385746972,87777842148,4479667968,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r136],[24,89479795536,31035210576,40394843448,374100427992,477227871368,232674903984,720000002400,32732480120,214534892352,213985186536,488823528904,-152623880988,771493944,175555684296,8959335936,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r130,lpfa40fcf390r82,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,35266595681,77956882754,3023335272,8183120030,17877907696,17832098878,68012360842,-12718656749,64291162,14629640358,818312003,60000000200,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r128,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r137,lpfa40fcf390r90,lpfa40fcf390r131,lpfa40fcf390r138],[10,37283248140,12931337740,16831184770,54643995420,193437665140,300000001000,89389538480,177688620960,65883394770,-63593283745,321455810,73148201790,1206122356,3733056640,65038047270,2885437659]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r137,lpfa40fcf390r90,lpfa40fcf390r139,lpfa40fcf390r131,lpfa40fcf390r140],[10,37283248140,12931337740,16831184770,230466683320,300000001000,68709803480,20679735000,128154509370,-63593283745,321455810,52468466790,1206122356,3733056640,31919134350,65038047270,2885437659]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r137,lpfa40fcf390r90,lpfa40fcf390r139,lpfa40fcf390r131,lpfa40fcf390r141],[20,74566496280,25862675480,33662369540,403224613460,600000002000,137419606960,41359470000,256309018740,-127186567490,642911620,104936933580,5297682371,7466113280,78265456995,72367341360,2885437659]⟩]
private theorem lpfa40fcf390k7:FQ.allOk 17 lpfa40fcf390c7=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c8:List FQ.C:=[⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r137,lpfa40fcf390r90,lpfa40fcf390r139,lpfa40fcf390r131,lpfa40fcf390r142],[10,37283248140,12931337740,16831184770,217149278740,300000001000,59831533760,29558004720,119276239650,-63593283745,321455810,43590197070,1428079099,3733056640,28589783205,60598912410,443913486]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r137,lpfa40fcf390r90,lpfa40fcf390r139,lpfa40fcf390r131,lpfa40fcf390r143],[140,521965473960,181038728360,235636586780,3111116060120,4200000014000,961937248720,289516290000,1794163131180,-890305972430,4500381340,734558535060,22656588302,52262792960,475722257490,795115155420,2885437659]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r128,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r132],[2,7456649628,2586267548,3366236954,15280095561,17832098878,3023335272,60000000200,8183120030,17877907696,29033919465,38978441377,-12718656749,64291162,14629640358,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r144],[2,7456649628,2586267548,3366236954,5159816758,28858162574,17832098878,19389575332,60000000200,8183120030,17877907696,35279880722,-12718656749,64291162,14629640358,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r137,lpfa40fcf390r90,lpfa40fcf390r134],[4,14913299256,5172535096,6732473908,6228073501,41350085088,19297957696,55145390724,120000000400,35755815392,70559761444,-25437313498,128582324,29259280716,818312003,1493222656,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r135],[12,44739897768,15517605288,20197421724,47325140608,173148975444,106992593268,116337451992,360000001200,32732480120,107267446176,211679284332,-76311940494,385746972,87777842148,4479667968,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r136],[24,89479795536,31035210576,40394843448,160115241456,477227871368,213985186536,232674903984,720000002400,32732480120,214534892352,488823528904,-152623880988,771493944,175555684296,8959335936,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r137,lpfa40fcf390r90,lpfa40fcf390r145],[2,7456649628,2586267548,3366236954,12274648045,23083501272,17072734240,60000000200,3248267338,35755815392,35755815392,2547400602,-12718656749,64291162,818312003,746611328,24549360090]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r137,lpfa40fcf390r82,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,10808789227,18538593058,24549360090,3248267338,35755815392,1465858818,35755815392,2547400602,-12718656749,64291162,818312003,60000000200,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r129,lpfa40fcf390r146,lpfa40fcf390r90],[2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,60000000200,17877907696,7114863287,43463000752,-12718656749,64291162,14629640358,12274680045,818312003,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r129,lpfa40fcf390r146,lpfa40fcf390r82,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,17877907696,7114863287,43463000752,-12718656749,64291162,14629640358,12274680045,818312003,60000000200,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r128,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r147,lpfa40fcf390r90,lpfa40fcf390r138,lpfa40fcf390r131],[10,37283248140,12931337740,16831184770,87812360210,9718432400,300000001000,16241336690,188659388520,183719232740,267694462850,-63593283745,321455810,603061178,3733056640,3488498837,83129882610]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r90,lpfa40fcf390r132],[2,7456649628,2586267548,3366236954,75113971088,84003553298,60000000200,8183120030,14854572424,17832098878,3023335272,68012360842,-12718656749,64291162,11606305086,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r90,lpfa40fcf390r144],[2,7456649628,2586267548,3366236954,42381490968,67637313238,60000000200,8183120030,3248267338,3023335272,17832098878,19389575332,35279880722,-12718656749,64291162,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r147,lpfa40fcf390r90,lpfa40fcf390r134],[22,82023145908,28448943028,37028606494,576668521053,850391006008,660000002200,35730940718,33256687992,171603727568,213285328652,453543648182,-139905224239,707202782,2454936009,8212724608,6546496024]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r90,lpfa40fcf390r136],[24,89479795536,31035210576,40394843448,606775331976,942577679336,720000002400,32732480120,38979208056,36280023264,213985186536,232674903984,488823528904,-152623880988,771493944,8959335936,818312003]⟩]
private theorem lpfa40fcf390k8:FQ.allOk 17 lpfa40fcf390c8=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c9:List FQ.C:=[⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r128,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r147,lpfa40fcf390r90,lpfa40fcf390r140,lpfa40fcf390r131],[10,37283248140,12931337740,16831184770,33685209800,97530792610,300000001000,16241336690,152574621580,165676849270,128154509370,-63593283745,321455810,603061178,3733056640,3488498837,83129882610]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r90,lpfa40fcf390r144],[2,7456649628,2586267548,3366236954,24549392090,67637313238,17832098878,60000000200,8183120030,3248267338,3023335272,19389575332,35279880722,-12718656749,64291162,746611328,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r147,lpfa40fcf390r90,lpfa40fcf390r134],[22,82023145908,28448943028,37028606494,405064793485,850391006008,171603727568,660000002200,35730940718,33256687992,213285328652,453543648182,-139905224239,707202782,2454936009,8212724608,6546496024]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r90,lpfa40fcf390r135],[12,44739897768,15517605288,20197421724,163662592600,405823879428,106992593268,360000001200,32732480120,19489604028,18140011632,116337451992,211679284332,-76311940494,385746972,4479667968,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r90,lpfa40fcf390r136],[24,89479795536,31035210576,40394843448,392790145440,942577679336,213985186536,720000002400,32732480120,38979208056,36280023264,232674903984,488823528904,-152623880988,771493944,8959335936,818312003]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r147,lpfa40fcf390r90,lpfa40fcf390r141],[22,82023145908,28448943028,37028606494,405064793485,850391006008,171603727568,660000002200,35730940718,33256687992,213285328652,453543648182,-139905224239,707202782,2454936009,8212724608,6546496024]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r148,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r147,lpfa40fcf390r90,lpfa40fcf390r142,lpfa40fcf390r131],[250,932081203500,323283443500,420779619250,5485150101835,7500000025000,229197686465,1438665180040,796073281960,2924782827290,-1589832093625,8036395250,1032631762790,18565028287,93326416000,13953995348,2043362076880]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r148,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r147,lpfa40fcf390r90,lpfa40fcf390r143,lpfa40fcf390r131],[130,484682225820,168107390620,218805402010,2916466431555,3900000013000,166626381145,893227445240,268836555000,1666008621810,-826712688685,4178925530,682090068270,11328294151,48529736320,3488498837,1045803485560]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r125,lpfa40fcf390r147,lpfa40fcf390r82,lpfa40fcf390r83],[300,1118497444200,387940132200,504935543100,1640523942245,307506657090,5744758301070,487240100700,453500290800,3113182062600,2908436299800,-1756873114760,9643674300,30185079518,77469181173,9000000030000,111991699200]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r128,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r138,lpfa40fcf390r131],[30,111849744420,38794013220,50493554310,230268715840,83430803220,900000003000,48724010070,553916942000,545127086440,778960941430,-190779851235,964367430,2412244712,11199169920,9862435333,267481483170]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r134],[20,74566496280,25862675480,33662369540,558836390175,840035532980,600000002000,32482673380,30233352720,178320988780,193895753320,434630007520,-127186567490,642911620,2454936009,7466113280,5728184021]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r128,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r140,lpfa40fcf390r131],[30,111849744420,38794013220,50493554310,131208688300,313699519060,900000003000,48724010070,487876923640,512107077260,384463528110,-190779851235,964367430,2412244712,11199169920,9862435333,267481483170]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r134],[20,74566496280,25862675480,33662369540,380515401395,840035532980,178320988780,600000002000,32482673380,30233352720,193895753320,434630007520,-127186567490,642911620,2454936009,7466113280,5728184021]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r141],[20,74566496280,25862675480,33662369540,380515401395,840035532980,178320988780,600000002000,32482673380,30233352720,193895753320,434630007520,-127186567490,642911620,2454936009,7466113280,5728184021]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r142,lpfa40fcf390r131],[190,708381714660,245695417060,319792510630,600864868130,4339512337635,5700000019000,807805125395,890596105725,2237686971370,-1208272391155,6107660390,499219728285,18565028287,70928076160,9862435333,1694049393410]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r143,lpfa40fcf390r131],[400,1491329925600,517253509600,673247390800,1617950039560,9374590197820,12000000040000,1939417119420,1636164419780,5126180374800,-2543731349800,12858232400,1289763651820,45313176604,149322265600,9862435333,3566419775600]⟩]
private theorem lpfa40fcf390k9:FQ.allOk 17 lpfa40fcf390c9=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c10:List FQ.C:=[⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r76,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r91,lpfa40fcf390r149,lpfa40fcf390r90,lpfa40fcf390r134],[20,74566496280,25862675480,33662369540,186619648075,452244026340,178320988780,193895753320,600000002000,178779076960,434630007520,-127186567490,642911620,146296403580,2454936009,7466113280,5728184021]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r122,lpfa40fcf390r123,lpfa40fcf390r125,lpfa40fcf390r149,lpfa40fcf390r82,lpfa40fcf390r83],[240,894797955360,310352105760,403948434480,1222724694385,63871399020,5215560090240,389792080560,362800232640,2554417049100,2326749039840,-1457144612590,7714939440,13818839458,77469181173,7200000024000,89593359360]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r120,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r124,lpfa40fcf390r83],[4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,120000000400,1649114343,27635147047,135525108204,9769782688,-28610638814,128582324,1624133669,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r125,lpfa40fcf390r124,lpfa40fcf390r83],[4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,120000000400,27635147047,135525108204,16366240060,-30809457938,128582324,549704781,1624133669,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r125,lpfa40fcf390r127,lpfa40fcf390r83],[12,44739897768,15517605288,20197421724,80662751124,9877181356,360000001200,260778004512,19489604028,18140011632,195312852272,116337451992,-137414881607,385746972,3273248012,309876724692,4479667968]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r91,lpfa40fcf390r130,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,35266595681,77956882754,3023335272,60000000200,8183120030,17877907696,17832098878,68012360842,-12718656749,64291162,14629640358,818312003,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r137,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,10808789227,18538593058,60000000200,24549360090,3248267338,35755815392,1465858818,35755815392,2547400602,-12718656749,64291162,818312003,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r91,lpfa40fcf390r129,lpfa40fcf390r146,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,60000000200,17877907696,7114863287,43463000752,-12718656749,64291162,14629640358,12274680045,818312003,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r125,lpfa40fcf390r147,lpfa40fcf390r83],[300,1118497444200,387940132200,504935543100,1640523942245,307506657090,9000000030000,5744758301070,487240100700,453500290800,3113182062600,2908436299800,-1756873114760,9643674300,30185079518,77469181173,111991699200]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r150,lpfa40fcf390r151,lpfa40fcf390r125,lpfa40fcf390r149,lpfa40fcf390r83],[240,894797955360,310352105760,403948434480,1222724694385,63871399020,7200000024000,5215560090240,389792080560,362800232640,2554417049100,2326749039840,-1457144612590,7714939440,13818839458,77469181173,89593359360]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r120,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r124,lpfa40fcf390r83],[4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,120000000400,1649114343,27635147047,135525108204,9769782688,28610638814,128582324,1624133669,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r121,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r125,lpfa40fcf390r124,lpfa40fcf390r83],[4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,120000000400,27635147047,135525108204,16366240060,30809457938,128582324,549704781,1624133669,1493222656]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r125,lpfa40fcf390r127,lpfa40fcf390r83],[12,44739897768,15517605288,20197421724,80662751124,9877181356,360000001200,260778004512,19489604028,18140011632,195312852272,116337451992,137414881607,385746972,3273248012,309876724692,4479667968]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r96,lpfa40fcf390r48,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r91,lpfa40fcf390r130,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,35266595681,77956882754,3023335272,60000000200,8183120030,17877907696,17832098878,68012360842,12718656749,64291162,14629640358,818312003,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r76,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r137,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,10808789227,18538593058,60000000200,24549360090,3248267338,35755815392,1465858818,35755815392,2547400602,12718656749,64291162,818312003,746611328]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r55,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r76,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r91,lpfa40fcf390r129,lpfa40fcf390r146,lpfa40fcf390r83],[2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,60000000200,17877907696,7114863287,43463000752,12718656749,64291162,14629640358,12274680045,818312003,746611328]⟩]
private theorem lpfa40fcf390k10:FQ.allOk 17 lpfa40fcf390c10=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c11:List FQ.C:=[⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r125,lpfa40fcf390r147,lpfa40fcf390r83],[300,1118497444200,387940132200,504935543100,1640523942245,307506657090,9000000030000,5744758301070,487240100700,453500290800,3113182062600,2908436299800,1756873114760,9643674300,30185079518,77469181173,111991699200]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r115,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r70,lpfa40fcf390r126,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r101,lpfa40fcf390r75,lpfa40fcf390r152,lpfa40fcf390r153,lpfa40fcf390r125,lpfa40fcf390r149,lpfa40fcf390r83],[240,894797955360,310352105760,403948434480,1222724694385,63871399020,7200000024000,5215560090240,389792080560,362800232640,2554417049100,2326749039840,1457144612590,7714939440,13818839458,77469181173,89593359360]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r70,lpfa40fcf390r120,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r154,lpfa40fcf390r129],[4,14913299256,5172535096,50761914268,34680302940,24611003152,24611003152,120000000400,3273248012,35755815392,55303685828,40271942095,128582324,6732473908,1493222656,29259280716,175879027812,89576137912]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r99,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r94,lpfa40fcf390r154,lpfa40fcf390r129,lpfa40fcf390r137],[4,14913299256,5172535096,98224010442,18064507128,18064507128,120000000400,35755815392,2931717636,40271942095,128582324,6732473908,1493222656,29259280716,43877649348,228250996004,89576137912,1636624006]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r99,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r94,lpfa40fcf390r154,lpfa40fcf390r129,lpfa40fcf390r147],[6,22369948884,7758802644,122786655573,35279880722,35279880722,180000000600,53633723088,28946936544,74728373195,192873486,10098710862,2239833984,43888921074,8534633812,383292094156,93448606718,2454936009]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r70,lpfa40fcf390r86,lpfa40fcf390r101,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r154,lpfa40fcf390r129,lpfa40fcf390r149],[12,44739897768,15517605288,196474590966,293969003762,86926001504,86926001504,360000001200,107267446176,303467184234,153548306405,385746972,20197421724,4479667968,87777842148,750217948252,203263453496,4909872018]⟩,⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r113,lpfa40fcf390r87,lpfa40fcf390r88,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r94,lpfa40fcf390r124,lpfa40fcf390r155,lpfa40fcf390r156,lpfa40fcf390r92,lpfa40fcf390r157],[4,14913299256,5172535096,86925937504,42893754532,120000000400,234222162044,16366239981,128582324,6732473908,1493222656,119067395496,3273248012,195443011380,16366240060,6046670544,6596457372]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r99,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r159,lpfa40fcf390r82,lpfa40fcf390r160,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r162,lpfa40fcf390r80,lpfa40fcf390r163],[3,3879401322,83465116493,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,11184974442,89033722159,1460995412,-2074894913,96436743,63090543419,5049355431,1119916992]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r162,lpfa40fcf390r165,lpfa40fcf390r166,lpfa40fcf390r163],[3,3879401322,5049355431,82004121081,1460995412,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,-2074894913,96436743,63090543419,89033722159,-11184974442,1119916992]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r162,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r163],[3,3879401322,5049355431,82004121081,1460995412,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,-2074894913,96436743,63090543419,-85305397345,3728324814,1119916992]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r160,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r162,lpfa40fcf390r169,lpfa40fcf390r170,lpfa40fcf390r163],[3,3879401322,5049355431,83465116493,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,1460995412,-2074894913,96436743,63090543419,77848747717,11184974442,1119916992]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r159,lpfa40fcf390r171,lpfa40fcf390r172,lpfa40fcf390r173,lpfa40fcf390r174,lpfa40fcf390r79,lpfa40fcf390r163],[3,5049355431,56060942341,69213892231,7584344224,9456820331,9456820331,90000000300,2454936009,4872401007,43888921074,11184974442,37147364679,25943178740,2364205142,96436743,3879401322,1119916992]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r175,lpfa40fcf390r176,lpfa40fcf390r177,lpfa40fcf390r178,lpfa40fcf390r179,lpfa40fcf390r180,lpfa40fcf390r181],[3,11184974442,18913577662,61629548007,9456820331,9456820331,90000000300,2454936009,3792172112,1080228895,51473265298,-8299579652,48332339121,3879401322,5049355431,96436743,1119916992,63090543419]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r148,lpfa40fcf390r182,lpfa40fcf390r176,lpfa40fcf390r183,lpfa40fcf390r184,lpfa40fcf390r179,lpfa40fcf390r185,lpfa40fcf390r102,lpfa40fcf390r105],[1,3728324814,19999981000,10233155126,4535536719,4535536719,30000000100,818312003,1624133669,7334726027,5464464281,16110779707,1293133774,1683118477,32145581,373305664,20543182669,17877907696]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r113,lpfa40fcf390r186,lpfa40fcf390r175,lpfa40fcf390r176,lpfa40fcf390r183,lpfa40fcf390r184,lpfa40fcf390r179,lpfa40fcf390r185,lpfa40fcf390r94,lpfa40fcf390r155,lpfa40fcf390r187],[1,3728324814,27334707027,2665274973,30000000100,818312003,9456820331,17877907696,385746893,16110779707,1293133774,1683118477,32145581,373305664,29766848874,27334728027,1624133669]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r175,lpfa40fcf390r176,lpfa40fcf390r183,lpfa40fcf390r184,lpfa40fcf390r179,lpfa40fcf390r185,lpfa40fcf390r103,lpfa40fcf390r105,lpfa40fcf390r188],[3,11184974442,18913577662,61629548007,9456820331,9456820331,90000000300,2454936009,4872401007,-8299579652,48332339121,3879401322,5049355431,96436743,1119916992,51473265298,53633723088,63090543419]⟩]
private theorem lpfa40fcf390k11:FQ.allOk 17 lpfa40fcf390c11=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c12:List FQ.C:=[⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r176,lpfa40fcf390r189,lpfa40fcf390r80,lpfa40fcf390r190,lpfa40fcf390r191,lpfa40fcf390r192,lpfa40fcf390r105,lpfa40fcf390r94],[3,11184974442,3879401322,82004121081,61629548007,9456820331,9456820331,90000000300,2454936009,4872401007,48332339121,-2074894913,5049355431,96436743,1119916992,63090543419,53633723088,51473265298]⟩]
private theorem lpfa40fcf390k12:FQ.allOk 17 lpfa40fcf390c12=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c13:List FQ.C:=[⟨[lpfa40fcf390r67,lpfa40fcf390r68,lpfa40fcf390r84,lpfa40fcf390r22,lpfa40fcf390r70,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r193,lpfa40fcf390r101,lpfa40fcf390r88,lpfa40fcf390r97,lpfa40fcf390r89,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r94,lpfa40fcf390r127,lpfa40fcf390r194,lpfa40fcf390r195],[4,14913299256,5172535096,229338860108,120000000400,3273248012,35755815392,37827281324,109338848108,128582324,-18913640741,6732473908,1493222656,29259280716,9728547388,37827281324,37827281324,147166193432]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r119,lpfa40fcf390r85,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r196,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r82,lpfa40fcf390r198,lpfa40fcf390r162,lpfa40fcf390r199],[4,5172535096,6732473908,109338828029,71209931033,60548834222,37827282272,120000000400,3273247933,79,6496534676,58518561195,79,14913299256,93493441364,128582324,71511630468,1493222656]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r82,lpfa40fcf390r200,lpfa40fcf390r198,lpfa40fcf390r201,lpfa40fcf390r199],[10,12931337740,16831184770,273347070270,79250739852,122844984962,73583096716,73583096716,300000001000,8183120030,16241336690,199764183554,126181086838,37283248140,128537624746,13149497333,321455810,126181086838,3733056640]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r82,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r201,lpfa40fcf390r80,lpfa40fcf390r163],[30,38794013220,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,111849744420,385612874238,42341594289,964367430,378543260514,50493554310,11199169920]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r201,lpfa40fcf390r165,lpfa40fcf390r166,lpfa40fcf390r163],[30,38794013220,50493554310,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,42341594289,964367430,378543260514,385612874238,-111849744420,11199169920]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r201,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r163],[30,38794013220,50493554310,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,42341594289,964367430,378543260514,-348329626098,37283248140,11199169920]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r122,lpfa40fcf390r161,lpfa40fcf390r201,lpfa40fcf390r169,lpfa40fcf390r170,lpfa40fcf390r163],[30,38794013220,50493554310,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,42341594289,964367430,378543260514,273763129818,111849744420,11199169920]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r196,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r171,lpfa40fcf390r172,lpfa40fcf390r203,lpfa40fcf390r174,lpfa40fcf390r152,lpfa40fcf390r163],[2,2586267548,3366236954,48588380466,42812326858,33547665044,60000000200,1636624006,3248267338,24349408698,1636624006,7456649628,24764909786,4444409582,38553128734,64291162,8001658217,746611328]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r196,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r171,lpfa40fcf390r172,lpfa40fcf390r203,lpfa40fcf390r204,lpfa40fcf390r90,lpfa40fcf390r163],[2,2586267548,3366236954,48588380466,42812326858,33547665044,60000000200,1636624006,3248267338,24349408698,1636624006,7456649628,24764909786,4444409582,38553128734,7808784731,64291162,746611328]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r196,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r171,lpfa40fcf390r172,lpfa40fcf390r203,lpfa40fcf390r205,lpfa40fcf390r161,lpfa40fcf390r163],[2,2586267548,3366236954,48588380466,42812326858,33547665044,60000000200,1636624006,3248267338,24349408698,1636624006,7456649628,24764909786,4444409582,38553128734,7808784731,64291162,746611328]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r82,lpfa40fcf390r175,lpfa40fcf390r79,lpfa40fcf390r206,lpfa40fcf390r207,lpfa40fcf390r208,lpfa40fcf390r209,lpfa40fcf390r191],[6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,-16599159304,7758802644,10098710862,192873486,63090543419,63090543419,2239833984]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r82,lpfa40fcf390r175,lpfa40fcf390r177,lpfa40fcf390r80,lpfa40fcf390r210,lpfa40fcf390r208,lpfa40fcf390r211,lpfa40fcf390r212],[6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,-16599159304,7758802644,10098710862,192873486,63090543419,63090543419,2239833984]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r175,lpfa40fcf390r176,lpfa40fcf390r177,lpfa40fcf390r178,lpfa40fcf390r179,lpfa40fcf390r208,lpfa40fcf390r213,lpfa40fcf390r180,lpfa40fcf390r214],[6,22369948884,176254939786,15168688448,18913640662,18913640662,180000000600,4909872018,9744802014,87777842148,-16599159304,96664678242,7758802644,10098710862,192873486,69213892231,69213892231,2239833984,12246697624]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r112,lpfa40fcf390r86,lpfa40fcf390r175,lpfa40fcf390r176,lpfa40fcf390r183,lpfa40fcf390r184,lpfa40fcf390r179,lpfa40fcf390r208,lpfa40fcf390r185,lpfa40fcf390r94,lpfa40fcf390r213],[6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,87777842148,9744802014,-16599159304,96664678242,7758802644,10098710862,192873486,63090543419,2239833984,100024539772,63090543419]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r175,lpfa40fcf390r176,lpfa40fcf390r183,lpfa40fcf390r184,lpfa40fcf390r179,lpfa40fcf390r208,lpfa40fcf390r185,lpfa40fcf390r103,lpfa40fcf390r105,lpfa40fcf390r213],[6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,9744802014,-16599159304,96664678242,7758802644,10098710862,192873486,63090543419,2239833984,100024539772,107267446176,63090543419]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r197,lpfa40fcf390r82,lpfa40fcf390r215,lpfa40fcf390r216,lpfa40fcf390r217,lpfa40fcf390r150,lpfa40fcf390r79,lpfa40fcf390r218,lpfa40fcf390r163],[2,7456649628,3366236954,39669412554,10844215198,30000003000,60000000200,1636624006,937220061,2311047277,10377906946,18534257478,15000001500,708455392,-25377908446,2964464031,2586267548,64291162,746611328]⟩]
private theorem lpfa40fcf390k13:FQ.allOk 18 lpfa40fcf390c13=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c14:List FQ.C:=[⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r197,lpfa40fcf390r82,lpfa40fcf390r215,lpfa40fcf390r217,lpfa40fcf390r219,lpfa40fcf390r83,lpfa40fcf390r212],[10,37283248140,12931337740,16831184770,199763973554,5667643136,49261888246,147166193432,300000001000,8183120030,5748783393,10492553297,52597990122,91254376606,73583096716,-126181086838,14113864763,321455810,3733056640]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r197,lpfa40fcf390r82,lpfa40fcf390r215,lpfa40fcf390r217,lpfa40fcf390r220,lpfa40fcf390r79,lpfa40fcf390r206,lpfa40fcf390r221,lpfa40fcf390r180],[10,37283248140,199763973554,5667643136,49261888246,147166193432,300000001000,8183120030,5748783393,10492553297,52597990122,91254376606,73583096716,-126181086838,14113864763,12931337740,16831184770,321455810,3733056640]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r22,lpfa40fcf390r78,lpfa40fcf390r72,lpfa40fcf390r196,lpfa40fcf390r160,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r189,lpfa40fcf390r80,lpfa40fcf390r190,lpfa40fcf390r191,lpfa40fcf390r105,lpfa40fcf390r103,lpfa40fcf390r222,lpfa40fcf390r223],[2,7456649628,2586267548,62547448602,60000000200,3248267338,1636624006,53282786788,38553128734,109327816882,-7808784731,3366236954,64291162,746611328,35755815392,6250910960,36916504728,106315576836]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r112,lpfa40fcf390r116,lpfa40fcf390r82,lpfa40fcf390r217,lpfa40fcf390r189,lpfa40fcf390r80,lpfa40fcf390r190,lpfa40fcf390r191,lpfa40fcf390r187,lpfa40fcf390r224],[10,37283248140,12931337740,273347070270,79250739852,73583096716,73583096716,300000001000,8183120030,175442975084,3336101876,91254376606,-126181086838,14113864763,16831184770,321455810,3733056640,16241336690,126181086838]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r196,lpfa40fcf390r116,lpfa40fcf390r197,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r176,lpfa40fcf390r227,lpfa40fcf390r79,lpfa40fcf390r90,lpfa40fcf390r228,lpfa40fcf390r163],[36,134219693304,60592265172,473602764685,128681234360,1080000003600,14842029087,69782143917,142550167643,422518644095,1212933808834,182648253386,1315781110740,-257495749326,46552815864,1157240916,14617203021,13439003904]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r227,lpfa40fcf390r79,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r229,lpfa40fcf390r230,lpfa40fcf390r163,lpfa40fcf390r231],[10,37283248140,16831184770,998820707770,1301262181626,1598930670366,300000001000,89389538480,1177599994730,2516307786530,-474804040825,12931337740,321455810,73148201790,725473637500,45212635723,3733056640,82242151416]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r202,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r227,lpfa40fcf390r79,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r232,lpfa40fcf390r163,lpfa40fcf390r233,lpfa40fcf390r94,lpfa40fcf390r234],[32,119306394048,53859791264,494062995460,960000003200,286046523136,42644735568,49904155892,444774320136,-113398299991,41380280768,1028658592,234074245728,416032944648,11945781248,26185984096,536506219320,163318849948]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r202,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r227,lpfa40fcf390r79,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r232,lpfa40fcf390r230,lpfa40fcf390r163,lpfa40fcf390r94,lpfa40fcf390r235],[16,59653197024,26929895632,232308097440,128820105076,480000001600,143023261568,39168462660,336109400632,-33880029967,20690140384,514329296,117037122864,102523607496,6546496024,5972890624,373745974488,271476896100]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r72,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r176,lpfa40fcf390r227,lpfa40fcf390r79,lpfa40fcf390r90,lpfa40fcf390r230,lpfa40fcf390r163,lpfa40fcf390r103,lpfa40fcf390r222,lpfa40fcf390r105],[2,7456649628,3366236954,54669414054,9807623738,60000000200,3248267338,16207595170,35438525612,64636749754,-12718656749,2586267548,64291162,818312003,746611328,-92028028438,8024475140,35755815392]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r202,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r227,lpfa40fcf390r79,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r236,lpfa40fcf390r237,lpfa40fcf390r163,lpfa40fcf390r94],[2,7456649628,3366236954,90515161109,1511667636,60000000200,17877907696,25902382836,68012360842,64636749754,-12718656749,2586267548,64291162,14629640358,9671883257,818312003,746611328,85571821065]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r164,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r160,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r227,lpfa40fcf390r79,lpfa40fcf390r90,lpfa40fcf390r91,lpfa40fcf390r238,lpfa40fcf390r239,lpfa40fcf390r163],[6,22369948884,10098710862,187627536102,127966153136,180000000600,53633723088,238262476210,147707111656,409501969062,324840169742,-62705330337,7758802644,192873486,43888921074,58168725996,4909872018,2239833984]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r196,lpfa40fcf390r116,lpfa40fcf390r197,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r176,lpfa40fcf390r205,lpfa40fcf390r240,lpfa40fcf390r228,lpfa40fcf390r163],[36,134219693304,46552815864,60592265172,473602764685,128681234360,1080000003600,14842029087,69782143917,142550167643,422518644095,1212933808834,182648253386,1315781110740,257495749326,1157240916,14617203021,13439003904]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r176,lpfa40fcf390r205,lpfa40fcf390r240,lpfa40fcf390r91,lpfa40fcf390r232,lpfa40fcf390r230,lpfa40fcf390r163],[2,7456649628,2586267548,3366236954,38620463774,75979078158,17832098878,60000000200,17877907696,16207595170,27414050472,64636749754,12718656749,64291162,14629640358,8024475140,818312003,746611328]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r160,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r241,lpfa40fcf390r176,lpfa40fcf390r205,lpfa40fcf390r240,lpfa40fcf390r91,lpfa40fcf390r237,lpfa40fcf390r163],[4,14913299256,5172535096,6732473908,161686555704,120000000400,35755815392,35664197756,2806932558,-7945442386,29033919465,22987248921,129273499508,25437313498,128582324,29259280716,1636624006,1493222656]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r160,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r205,lpfa40fcf390r240,lpfa40fcf390r91,lpfa40fcf390r238,lpfa40fcf390r239,lpfa40fcf390r163],[6,22369948884,7758802644,10098710862,187627536102,127966153136,180000000600,53633723088,238262476210,147707111656,409501969062,324840169742,62705330337,192873486,43888921074,58168725996,4909872018,2239833984]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r160,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r205,lpfa40fcf390r240,lpfa40fcf390r91,lpfa40fcf390r238,lpfa40fcf390r239,lpfa40fcf390r163],[6,22369948884,7758802644,10098710862,127966153136,187627536102,180000000600,53633723088,366228629346,147707111656,409501969062,324840169742,62705330337,192873486,43888921074,58168725996,4909872018,2239833984]⟩]
private theorem lpfa40fcf390k14:FQ.allOk 18 lpfa40fcf390c14=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c15:List FQ.C:=[⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r196,lpfa40fcf390r116,lpfa40fcf390r197,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r176,lpfa40fcf390r161,lpfa40fcf390r242,lpfa40fcf390r228,lpfa40fcf390r163],[36,134219693304,46552815864,60592265172,473602764685,128681234360,1080000003600,14842029087,69782143917,142550167643,422518644095,1212933808834,182648253386,1315781110740,1157240916,257495749326,14617203021,13439003904]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r176,lpfa40fcf390r161,lpfa40fcf390r242,lpfa40fcf390r91,lpfa40fcf390r232,lpfa40fcf390r230,lpfa40fcf390r163],[2,7456649628,2586267548,3366236954,38620463774,75979078158,17832098878,60000000200,17877907696,16207595170,27414050472,64636749754,64291162,12718656749,14629640358,8024475140,818312003,746611328]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r160,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r241,lpfa40fcf390r176,lpfa40fcf390r161,lpfa40fcf390r242,lpfa40fcf390r91,lpfa40fcf390r237,lpfa40fcf390r163],[4,14913299256,5172535096,6732473908,161686555704,120000000400,35755815392,35664197756,2806932558,-7945442386,29033919465,22987248921,129273499508,128582324,25437313498,29259280716,1636624006,1493222656]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r48,lpfa40fcf390r119,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r160,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r161,lpfa40fcf390r242,lpfa40fcf390r91,lpfa40fcf390r238,lpfa40fcf390r239,lpfa40fcf390r163],[6,22369948884,7758802644,10098710862,187627536102,127966153136,180000000600,53633723088,238262476210,147707111656,409501969062,324840169742,192873486,62705330337,43888921074,58168725996,4909872018,2239833984]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r78,lpfa40fcf390r86,lpfa40fcf390r160,lpfa40fcf390r225,lpfa40fcf390r217,lpfa40fcf390r176,lpfa40fcf390r161,lpfa40fcf390r242,lpfa40fcf390r91,lpfa40fcf390r238,lpfa40fcf390r239,lpfa40fcf390r163],[6,22369948884,7758802644,10098710862,127966153136,187627536102,180000000600,53633723088,366228629346,147707111656,409501969062,324840169742,192873486,62705330337,43888921074,58168725996,4909872018,2239833984]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r197,lpfa40fcf390r225,lpfa40fcf390r215,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r243,lpfa40fcf390r166,lpfa40fcf390r221,lpfa40fcf390r244],[21,27155809254,35345488017,444244599326,115679948121,190492542198,630000002100,17184552063,34106807049,266975574,125234345730,34537977142,95246271099,-116866685403,29721099057,-111853726621,-78294821094,675057201,7839418944]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r197,lpfa40fcf390r225,lpfa40fcf390r215,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r221,lpfa40fcf390r244],[21,27155809254,35345488017,444244599326,115679948121,190492542198,630000002100,17184552063,34106807049,266975574,125234345730,34537977142,95246271099,-116866685403,29721099057,-85755452923,26098273698,675057201,7839418944]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r89,lpfa40fcf390r164,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r73,lpfa40fcf390r197,lpfa40fcf390r225,lpfa40fcf390r215,lpfa40fcf390r217,lpfa40fcf390r226,lpfa40fcf390r169,lpfa40fcf390r170,lpfa40fcf390r221,lpfa40fcf390r244],[21,27155809254,35345488017,444244599326,115679948121,190492542198,630000002100,17184552063,34106807049,266975574,125234345730,34537977142,95246271099,-116866685403,29721099057,33558905527,78294821094,675057201,7839418944]⟩]
private theorem lpfa40fcf390k15:FQ.allOk 18 lpfa40fcf390c15=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c16:List FQ.C:=[⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r82,lpfa40fcf390r175,lpfa40fcf390r79,lpfa40fcf390r206,lpfa40fcf390r207,lpfa40fcf390r245,lpfa40fcf390r246,lpfa40fcf390r191],[60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r82,lpfa40fcf390r175,lpfa40fcf390r177,lpfa40fcf390r80,lpfa40fcf390r210,lpfa40fcf390r245,lpfa40fcf390r247,lpfa40fcf390r212],[60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r82,lpfa40fcf390r175,lpfa40fcf390r177,lpfa40fcf390r178,lpfa40fcf390r179,lpfa40fcf390r245,lpfa40fcf390r248,lpfa40fcf390r180],[60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r74,lpfa40fcf390r82,lpfa40fcf390r182,lpfa40fcf390r249,lpfa40fcf390r250,lpfa40fcf390r179,lpfa40fcf390r245,lpfa40fcf390r185],[9,33554923326,235315868046,67047067788,38508536843,57076856347,40819830471,40819830471,270000000900,7364808027,14617203021,50068224689,10696495197,69293144709,23265657534,11638203966,15148066293,289310229,26786270259,3359750976]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r68,lpfa40fcf390r22,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r251,lpfa40fcf390r73,lpfa40fcf390r74,lpfa40fcf390r252,lpfa40fcf390r175,lpfa40fcf390r176,lpfa40fcf390r183,lpfa40fcf390r184,lpfa40fcf390r179,lpfa40fcf390r185,lpfa40fcf390r94,lpfa40fcf390r98],[1,3728324814,2665274973,30000000100,818312003,1624133669,10500,9456799331,27334707027,10500,-9071073438,16110779707,1293133774,1683118477,32145581,373305664,29766848874,9456820331]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r159,lpfa40fcf390r175,lpfa40fcf390r253,lpfa40fcf390r254,lpfa40fcf390r165,lpfa40fcf390r255,lpfa40fcf390r256,lpfa40fcf390r208,lpfa40fcf390r213,lpfa40fcf390r257],[6,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,22369948884,-16599159304,7758802644,10098710862,17368478370,2239833984,192873486,62511922961,40174741487,578620458]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r74,lpfa40fcf390r175,lpfa40fcf390r258,lpfa40fcf390r254,lpfa40fcf390r165,lpfa40fcf390r255,lpfa40fcf390r256,lpfa40fcf390r259,lpfa40fcf390r260,lpfa40fcf390r257,lpfa40fcf390r166],[3,42857620515,21904426983,9456820331,9456820331,90000000300,2454936009,4872401007,4742420508,39146500566,-8299579652,23365422395,5049355431,8684239185,1119916992,96436743,3879401322,7289189415,289310229,-11184974442]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r112,lpfa40fcf390r86,lpfa40fcf390r175,lpfa40fcf390r254,lpfa40fcf390r255,lpfa40fcf390r256,lpfa40fcf390r259,lpfa40fcf390r260,lpfa40fcf390r257,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r94,lpfa40fcf390r261],[6,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,87777842148,9744802014,-16599159304,10098710862,2239833984,192873486,7758802644,14578378830,63090543419,-9911828742,7456649628,100024539772,62511922961]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r48,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r148,lpfa40fcf390r182,lpfa40fcf390r254,lpfa40fcf390r262,lpfa40fcf390r263,lpfa40fcf390r264,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r259,lpfa40fcf390r260,lpfa40fcf390r102,lpfa40fcf390r105],[1,19999981000,10233155126,4535536719,4535536719,30000000100,818312003,1624133669,7334726027,5464464281,1683118477,373305664,32145581,746611328,-1651971457,1242774938,1293133774,1779555220,20543182669,17877907696]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r113,lpfa40fcf390r186,lpfa40fcf390r175,lpfa40fcf390r254,lpfa40fcf390r262,lpfa40fcf390r263,lpfa40fcf390r264,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r94,lpfa40fcf390r259,lpfa40fcf390r260,lpfa40fcf390r155,lpfa40fcf390r187],[1,27334707027,2665274973,30000000100,818312003,9456820331,17877907696,385746893,1683118477,373305664,32145581,746611328,-1651971457,1242774938,29766848874,1293133774,1779555220,27334728027,1624133669]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r119,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r175,lpfa40fcf390r254,lpfa40fcf390r255,lpfa40fcf390r256,lpfa40fcf390r259,lpfa40fcf390r260,lpfa40fcf390r257,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r103,lpfa40fcf390r105,lpfa40fcf390r261],[6,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,9744802014,-16599159304,10098710862,2239833984,192873486,7758802644,14578378830,63090543419,-9911828742,7456649628,100024539772,107267446176,62511922961]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r175,lpfa40fcf390r254,lpfa40fcf390r262,lpfa40fcf390r263,lpfa40fcf390r264,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r103,lpfa40fcf390r105,lpfa40fcf390r259,lpfa40fcf390r260,lpfa40fcf390r188],[3,18913577662,61629548007,9456820331,9456820331,90000000300,2454936009,4872401007,-8299579652,5049355431,1119916992,96436743,2239833984,-4955914371,3728324814,51473265298,53633723088,3879401322,5338665660,63090543419]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r86,lpfa40fcf390r116,lpfa40fcf390r74,lpfa40fcf390r159,lpfa40fcf390r175,lpfa40fcf390r258,lpfa40fcf390r254,lpfa40fcf390r255,lpfa40fcf390r256,lpfa40fcf390r259,lpfa40fcf390r260,lpfa40fcf390r257,lpfa40fcf390r170],[3,42857620515,21904426983,9456820331,9456820331,90000000300,2454936009,4872401007,4742420508,39146500566,2500735257,-8299579652,23365422395,5049355431,1119916992,96436743,3879401322,7289189415,289310229,8684239185]⟩]
private theorem lpfa40fcf390k16:FQ.allOk 19 lpfa40fcf390c16=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c17:List FQ.C:=[⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r175,lpfa40fcf390r206,lpfa40fcf390r249,lpfa40fcf390r250,lpfa40fcf390r165,lpfa40fcf390r262,lpfa40fcf390r265,lpfa40fcf390r245,lpfa40fcf390r266],[60,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,223699488840,338732754312,39886389063,77588026440,61100719557,771225748476,22398339840,1928734860,183485425677,5786204580]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r175,lpfa40fcf390r249,lpfa40fcf390r250,lpfa40fcf390r267,lpfa40fcf390r165,lpfa40fcf390r262,lpfa40fcf390r265,lpfa40fcf390r245,lpfa40fcf390r268],[42,1148057695134,300943996128,172460857364,231806190100,293094450582,293094450582,1260000004200,34369104126,68213614098,250290707744,156589642188,205203816768,54311618508,34854930177,35836045857,603676246434,15678837888,1350114402,120524224461,39886389063]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r159,lpfa40fcf390r182,lpfa40fcf390r250,lpfa40fcf390r269,lpfa40fcf390r267,lpfa40fcf390r165,lpfa40fcf390r262,lpfa40fcf390r265,lpfa40fcf390r257,lpfa40fcf390r266],[42,1148057695134,300943996128,172460857364,231806190100,190492542198,190492542198,1260000004200,34369104126,68213614098,250290707744,156589642188,102601908384,8528713287,54311618508,62162262747,603676246434,15678837888,1350114402,39886389063,120524224461]⟩,⟨[lpfa40fcf390r158,lpfa40fcf390r99,lpfa40fcf390r22,lpfa40fcf390r48,lpfa40fcf390r202,lpfa40fcf390r33,lpfa40fcf390r100,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r197,lpfa40fcf390r74,lpfa40fcf390r159,lpfa40fcf390r182,lpfa40fcf390r249,lpfa40fcf390r250,lpfa40fcf390r165,lpfa40fcf390r270,lpfa40fcf390r256,lpfa40fcf390r271,lpfa40fcf390r245],[9,241102072626,69361549620,45066235367,58619844235,40819830471,40819830471,270000000900,7364808027,14617203021,51996959549,4910290617,33554923326,24422898450,11638203966,15148066293,136669521339,3359750976,289310229,6719501952,27654200946]⟩]
private theorem lpfa40fcf390k17:FQ.allOk 20 lpfa40fcf390c17=true:=by decide +kernel
@[reducible] private noncomputable def lpfa40fcf390c18:List FQ.C:=[⟨[lpfa40fcf390r158,lpfa40fcf390r22,lpfa40fcf390r78,lpfa40fcf390r71,lpfa40fcf390r72,lpfa40fcf390r251,lpfa40fcf390r73,lpfa40fcf390r74,lpfa40fcf390r252,lpfa40fcf390r175,lpfa40fcf390r267,lpfa40fcf390r272,lpfa40fcf390r265,lpfa40fcf390r273,lpfa40fcf390r167,lpfa40fcf390r168,lpfa40fcf390r94,lpfa40fcf390r259,lpfa40fcf390r271,lpfa40fcf390r98],[1,2665274973,30000000100,818312003,1624133669,10500,9456799331,27334707027,10500,-9071073438,1683118477,373305664,32145581,746611328,-1651971457,1242774938,29766848874,1293133774,1779555220,9456820331]⟩]
private theorem lpfa40fcf390k18:FQ.allOk 21 lpfa40fcf390c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x302:MixRules62 .aux 512 ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ 373305664:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 0 ζ h.q.hc h.q.hi h.q.hs h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 1 ζ h.q.hc h.q.hi h.q.hs h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpfa40fcf390k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpfa40fcf390k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpfa40fcf390k4 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpfa40fcf390k4 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpfa40fcf390k3 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (FQ.f1 lpfa40fcf390k0 1 d1x0 d5x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (128) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 2 ζ h.q.hc h.q.hL h.q.hK h.cz h.pay.pos ut z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 0 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut ay ez z0x1 d0x0 d0x1 d0x2 d1x0 d4x0 d5x1 d6x0 d7x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 3 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 4 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2 d5x3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 5 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d4x3 d4x5 ve
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 7 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d3x1 d4x0 d4x5 ve
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpfa40fcf390k3 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lpfa40fcf390k1 0 d1x0 d3x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpfa40fcf390k3 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz uk z0x0 z0x1 d0x1 d0x2 d1x1 d2x1 d3x0 d3x2 d4x0 d5x0
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lpfa40fcf390k1 1 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos um uk z0x1 d0x0 d0x1 d0x2 d1x1 d4x0 d6x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos um ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpfa40fcf390k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos um ut uv uk ez kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.cz h.pay.pos h.pay.floor ut uv av cm hg z0x1 d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 7 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpfa40fcf390k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 10 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpfa40fcf390k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpfa40fcf390k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 11 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpfa40fcf390k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpfa40fcf390k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpfa40fcf390k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpfa40fcf390k1 3 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hk g0x0 wax1 wax2 wax3 d3x3 d4x0
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpfa40fcf390k1 4 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue hg hs lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases step53 w (0) with d6x0|d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 4 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
       ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d2x2 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 14 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x1
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
       ·exact False.elim (FQ.f2 lpfa40fcf390k1 5 h.q.he.2 vr d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k11 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpfa40fcf390k17 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpfa40fcf390k17 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpfa40fcf390k17 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs xmu2 lmu xmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 5 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpfa40fcf390k17 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lpfa40fcf390k0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 7 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f21 lpfa40fcf390k18 0 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 8 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 9 ζ h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d7x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 10 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lpfa40fcf390k1 5 h.q.he.2 vr d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpfa40fcf390k16 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lpfa40fcf390k4 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpfa40fcf390k4 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k13 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpfa40fcf390k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lpfa40fcf390k5 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpfa40fcf390k12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpfa40fcf390k3 1 h.q.he.2 hg high.eq wax0 d3x1 d3x3 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (426) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 6 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lpfa40fcf390k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k14 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpfa40fcf390k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpfa40fcf390k15 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x302

section ProofsLocalPay71PriceProofG25663x181
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpde6c9d98fer0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpde6c9d98fer1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpde6c9d98fer2:FQ.R:=.le (.mul (2) (.k 1024)) (.v 0)
private noncomputable def lpde6c9d98fer3:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def lpde6c9d98fer4:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def lpde6c9d98fer5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpde6c9d98fer6:FQ.R:=.le (.v 1) (.k 1024)
private noncomputable def lpde6c9d98fer7:FQ.R:=.le (.v 1) (.mul (2) (.k 1024))
private noncomputable def lpde6c9d98fer8:FQ.R:=.le (.v 1) (.mul (3) (.k 1024))
private noncomputable def lpde6c9d98fer9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpde6c9d98fer10:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpde6c9d98fer11:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpde6c9d98fer12:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpde6c9d98fer13:FQ.R:=.le (.v 1) (.k 1379)
private noncomputable def lpde6c9d98fer14:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpde6c9d98fer15:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpde6c9d98fer16:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpde6c9d98fer17:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpde6c9d98fer18:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def lpde6c9d98fer19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 1024))
private noncomputable def lpde6c9d98fer20:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpde6c9d98fer21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpde6c9d98fer22:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpde6c9d98fer23:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpde6c9d98fer24:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpde6c9d98fer25:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpde6c9d98fer26:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpde6c9d98fer27:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpde6c9d98fer28:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpde6c9d98fer29:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpde6c9d98fer30:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpde6c9d98fer31:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def lpde6c9d98fer32:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpde6c9d98fer33:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lpde6c9d98fer34:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lpde6c9d98fer35:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpde6c9d98fer36:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpde6c9d98fer37:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lpde6c9d98fer38:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpde6c9d98fer39:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpde6c9d98fer40:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpde6c9d98fer41:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpde6c9d98fer42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpde6c9d98fer43:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpde6c9d98fer44:FQ.R:=.eq (.v 2) (.k 1024)
private noncomputable def lpde6c9d98fer45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def lpde6c9d98fer46:FQ.R:=.le (.v 6) (.k 853)
private noncomputable def lpde6c9d98fer47:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lpde6c9d98fer48:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpde6c9d98fer49:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpde6c9d98fer50:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpde6c9d98fer51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 1024)
private noncomputable def lpde6c9d98fer52:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpde6c9d98fer53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 1024))
private noncomputable def lpde6c9d98fer54:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpde6c9d98fer55:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpde6c9d98fer56:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpde6c9d98fer57:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpde6c9d98fer58:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def lpde6c9d98fer59:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpde6c9d98fer60:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpde6c9d98fer61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 1024))
private noncomputable def lpde6c9d98fer62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def lpde6c9d98fer63:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 0)) (.v 5)
private noncomputable def lpde6c9d98fer64:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 7)))) (.add (.mul (3) (.sub (.v 4) (.v 3))) (.v 0))
private noncomputable def lpde6c9d98fer65:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 7)) (.v 4)) (.v 6))
private noncomputable def lpde6c9d98fer66:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 7)) (.mul (4) (.v 6))) (.mul (2) (.v 0))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lpde6c9d98fer67:FQ.R:=.eq (.v 7) (.k 1024)
private noncomputable def lpde6c9d98fer68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 6)) (.v 2))) (.mul (6) (.k 1024))
private noncomputable def lpde6c9d98fer69:FQ.R:=.le (.v 5) (.k 1310)
private noncomputable def lpde6c9d98fer70:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpde6c9d98fer71:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpde6c9d98fer72:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpde6c9d98fer73:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def lpde6c9d98fer74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 1024))
private noncomputable def lpde6c9d98fer75:FQ.R:=.le (.v 7) (.k 852)
private noncomputable def lpde6c9d98fer76:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 7))
private noncomputable def lpde6c9d98fer77:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lpde6c9d98fer78:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def lpde6c9d98fer79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 7)) (.v 2))) (.mul (6) (.k 1024))
private noncomputable def lpde6c9d98fer80:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 1)
private noncomputable def lpde6c9d98fer81:FQ.R:=.le (.v 5) (.k 1307)
private noncomputable def lpde6c9d98fer82:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpde6c9d98fer83:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpde6c9d98fer84:FQ.R:=.eq (.v 1) (.k 1024)
private noncomputable def lpde6c9d98fer85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def lpde6c9d98fer86:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lpde6c9d98fer87:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpde6c9d98fer88:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 4)
private noncomputable def lpde6c9d98fer89:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lpde6c9d98fer90:FQ.R:=.eq (.mul (4) (.add (.sub (.v 9) (.v 8)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def lpde6c9d98fer91:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 9)) (.mul (4) (.v 5))) (.v 7)) (.v 4))) (.mul (4) (.v 10))) (.mul (10) (.v 3))) (.mul (48) (.v 2))) (.k 28)) (.v 11)
private noncomputable def lpde6c9d98fer92:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 8) (.v 4))
private noncomputable def lpde6c9d98fer93:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 3))) (.mul (4) (.k 344))
private noncomputable def lpde6c9d98fer94:FQ.R:=.le (.v 11) (.k 1307)
private noncomputable def lpde6c9d98fer95:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lpde6c9d98fer96:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28550210993) (.sub (.v 0) (.v 1))) (.mul (25272818561) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5188437758) (.v 3))) (.mul (19191057578) (.sub (.v 4) (.v 5)))) (.mul (-24379479336) (.v 6))) (.mul (-4150579741) (.sub (.v 7) (.v 5)))) (.mul (519705433) (.v 8))) (.mul (575060042) (.v 9))) (.mul (858679538) (.v 10))) (.mul (100) (.v 11))) (.mul (1033473666) (.v 12))) (.mul (1037644935) (.v 13))) (.k 0)
private noncomputable def lpde6c9d98fer97:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpde6c9d98fer98:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpde6c9d98fer99:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpde6c9d98fer100:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpde6c9d98fer101:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpde6c9d98fer102:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpde6c9d98fer103:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpde6c9d98fer104:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpde6c9d98fer105:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpde6c9d98fer106:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpde6c9d98fer107:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpde6c9d98fer108:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpde6c9d98fer109:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpde6c9d98fer110:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def lpde6c9d98fer111:FQ.R:=.le (.mul (0) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer112:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def lpde6c9d98fer113:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpde6c9d98fer114:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpde6c9d98fer115:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpde6c9d98fer116:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpde6c9d98fer117:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpde6c9d98fer118:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpde6c9d98fer119:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lpde6c9d98fer120:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer121:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def lpde6c9d98fer122:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lpde6c9d98fer123:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpde6c9d98fer124:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpde6c9d98fer125:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpde6c9d98fer126:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpde6c9d98fer127:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpde6c9d98fer128:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def lpde6c9d98fer129:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpde6c9d98fer130:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer131:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lpde6c9d98fer132:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpde6c9d98fer133:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 514))
private noncomputable def lpde6c9d98fer134:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpde6c9d98fer135:FQ.R:=.le (.mul (4) (.add (.k 514) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpde6c9d98fer136:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpde6c9d98fer137:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpde6c9d98fer138:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpde6c9d98fer139:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpde6c9d98fer140:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpde6c9d98fer141:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpde6c9d98fer142:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpde6c9d98fer143:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lpde6c9d98fer144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpde6c9d98fer145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpde6c9d98fer146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpde6c9d98fer147:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpde6c9d98fer148:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpde6c9d98fer149:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpde6c9d98fer150:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpde6c9d98fer151:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpde6c9d98fer152:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpde6c9d98fer153:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpde6c9d98fer154:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpde6c9d98fer155:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpde6c9d98fer156:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpde6c9d98fer157:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpde6c9d98fer158:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def lpde6c9d98fer159:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpde6c9d98fer160:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpde6c9d98fer161:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpde6c9d98fer162:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpde6c9d98fer163:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpde6c9d98fer164:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def lpde6c9d98fer165:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer166:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpde6c9d98fer167:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28550210993) (.sub (.v 0) (.v 1))) (.mul (25272818561) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5188437758) (.v 3))) (.mul (19191057578) (.sub (.v 4) (.v 5)))) (.mul (-24379479336) (.v 6))) (.mul (-4150579741) (.sub (.v 7) (.v 5)))) (.mul (519705433) (.v 8))) (.mul (5000) (.v 6))) (.mul (575060042) (.v 9))) (.mul (858679538) (.v 10))) (.mul (-10359758275) (.v 11))) (.mul (100) (.v 12))) (.mul (1033473666) (.v 13))) (.mul (1037644935) (.v 14))) (.k 0)
private noncomputable def lpde6c9d98fer168:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpde6c9d98fer169:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer170:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def lpde6c9d98fer171:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpde6c9d98fer172:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpde6c9d98fer173:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpde6c9d98fer174:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def lpde6c9d98fer175:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def lpde6c9d98fer176:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpde6c9d98fer177:FQ.R:=.eq (.v 11) (.mul (3) (.k 1024))
private noncomputable def lpde6c9d98fer178:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpde6c9d98fer179:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def lpde6c9d98fer180:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lpde6c9d98fer181:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpde6c9d98fer182:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def lpde6c9d98fer183:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpde6c9d98fer184:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def lpde6c9d98fer185:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer186:FQ.R:=.le (.mul (6) (.k 1024)) (.v 14)
private noncomputable def lpde6c9d98fer187:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpde6c9d98fer188:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpde6c9d98fer189:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpde6c9d98fer190:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpde6c9d98fer191:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpde6c9d98fer192:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpde6c9d98fer193:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpde6c9d98fer194:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpde6c9d98fer195:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpde6c9d98fer196:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpde6c9d98fer197:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpde6c9d98fer198:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lpde6c9d98fer199:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpde6c9d98fer200:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpde6c9d98fer201:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpde6c9d98fer202:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpde6c9d98fer203:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpde6c9d98fer204:FQ.R:=.le (.v 15) (.k 1024)
private noncomputable def lpde6c9d98fer205:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def lpde6c9d98fer206:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer207:FQ.R:=.le (.v 15) (.mul (2) (.k 1024))
private noncomputable def lpde6c9d98fer208:FQ.R:=.le (.mul (0) (.k 1024)) (.v 14)
private noncomputable def lpde6c9d98fer209:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lpde6c9d98fer210:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpde6c9d98fer211:FQ.R:=.le (.sub (.v 15) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer212:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lpde6c9d98fer213:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpde6c9d98fer214:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpde6c9d98fer215:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpde6c9d98fer216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def lpde6c9d98fer217:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 460))
private noncomputable def lpde6c9d98fer218:FQ.R:=.le (.mul (2) (.add (.k 460) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpde6c9d98fer219:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpde6c9d98fer220:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpde6c9d98fer221:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def lpde6c9d98fer222:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def lpde6c9d98fer223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def lpde6c9d98fer224:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpde6c9d98fer225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lpde6c9d98fer226:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpde6c9d98fer227:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def lpde6c9d98fer228:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpde6c9d98fer229:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 344))
private noncomputable def lpde6c9d98fer230:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpde6c9d98fer231:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 15)
private noncomputable def lpde6c9d98fer232:FQ.R:=.le (.v 9) (.k 1310)
private noncomputable def lpde6c9d98fer233:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def lpde6c9d98fer234:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpde6c9d98fer235:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 342))
private noncomputable def lpde6c9d98fer236:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def lpde6c9d98fer237:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def lpde6c9d98fer238:FQ.R:=.le (.add (.k 1310) (.k 1)) (.v 9)
private noncomputable def lpde6c9d98fer239:FQ.R:=.le (.add (.k 1379) (.k 1)) (.v 10)
private noncomputable def lpde6c9d98fer240:FQ.R:=.le (.add (.k 1307) (.k 1)) (.v 9)
private noncomputable def lpde6c9d98fer241:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpde6c9d98fer242:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpde6c9d98fer243:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpde6c9d98fer244:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpde6c9d98fer245:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def lpde6c9d98fer246:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpde6c9d98fer247:FQ.R:=.le (.v 9) (.k 3358)
private noncomputable def lpde6c9d98fer248:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lpde6c9d98fer249:FQ.R:=.le (.add (.k 3358) (.k 1)) (.v 9)
private noncomputable def lpde6c9d98fer250:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpde6c9d98fer251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpde6c9d98fer252:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpde6c9d98fer253:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpde6c9d98fer254:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpde6c9d98fer255:FQ.R:=.eq (.v 11) (.mul (2) (.k 1024))
private noncomputable def lpde6c9d98fer256:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 1024))
private noncomputable def lpde6c9d98fer257:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 1024))
private noncomputable def lpde6c9d98fer258:FQ.R:=.le (.mul (11) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpde6c9d98fer259:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lpde6c9d98fer260:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lpde6c9d98fer261:FQ.R:=.le (.v 3) (.k 1450)
private noncomputable def lpde6c9d98fer262:FQ.R:=.le (.add (.k 1450) (.k 1)) (.v 3)
private noncomputable def lpde6c9d98fer263:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpde6c9d98fer264:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 1024))
private noncomputable def lpde6c9d98fer265:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 1024))
private noncomputable def lpde6c9d98fer266:FQ.R:=.le (.mul (17) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpde6c9d98fer267:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpde6c9d98fer268:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def lpde6c9d98fer269:FQ.R:=.le (.v 16) (.mul (2) (.k 1024))
private noncomputable def lpde6c9d98fer270:FQ.R:=.le (.v 16) (.mul (3) (.k 1024))
private noncomputable def lpde6c9d98fer271:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def lpde6c9d98fer272:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 16))) (.v 14)
@[reducible] private noncomputable def lpde6c9d98fec0:List FQ.C:=[⟨[lpde6c9d98fer0,lpde6c9d98fer1],[1,1]⟩,⟨[lpde6c9d98fer1,lpde6c9d98fer0],[1,1]⟩,⟨[lpde6c9d98fer2,lpde6c9d98fer3],[1,1]⟩]
private theorem lpde6c9d98fek0:FQ.allOk 1 lpde6c9d98fec0=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec1:List FQ.C:=[⟨[lpde6c9d98fer4,lpde6c9d98fer5,lpde6c9d98fer6],[4,1,1]⟩,⟨[lpde6c9d98fer4,lpde6c9d98fer5,lpde6c9d98fer7],[4,1,1]⟩,⟨[lpde6c9d98fer4,lpde6c9d98fer5,lpde6c9d98fer8],[4,1,1]⟩,⟨[lpde6c9d98fer9,lpde6c9d98fer10,lpde6c9d98fer11],[1,1,1]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer13,lpde6c9d98fer14],[2,1,1]⟩]
private theorem lpde6c9d98fek1:FQ.allOk 2 lpde6c9d98fec1=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec2:List FQ.C:=[⟨[lpde6c9d98fer15,lpde6c9d98fer16],[1,1]⟩,⟨[lpde6c9d98fer17,lpde6c9d98fer18],[1,1]⟩,⟨[lpde6c9d98fer19,lpde6c9d98fer20],[1,1]⟩,⟨[lpde6c9d98fer20,lpde6c9d98fer19],[1,1]⟩,⟨[lpde6c9d98fer9,lpde6c9d98fer21,lpde6c9d98fer22,lpde6c9d98fer23],[3,1,1,2]⟩]
private theorem lpde6c9d98fek2:FQ.allOk 3 lpde6c9d98fec2=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec3:List FQ.C:=[⟨[lpde6c9d98fer9,lpde6c9d98fer24,lpde6c9d98fer25,lpde6c9d98fer26,lpde6c9d98fer27],[3,2,1,1,2]⟩]
private theorem lpde6c9d98fek3:FQ.allOk 4 lpde6c9d98fec3=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec4:List FQ.C:=[⟨[lpde6c9d98fer9,lpde6c9d98fer28,lpde6c9d98fer29,lpde6c9d98fer30,lpde6c9d98fer31,lpde6c9d98fer32,lpde6c9d98fer33],[5,3,3,3,4,1,6]⟩,⟨[lpde6c9d98fer9,lpde6c9d98fer28,lpde6c9d98fer29,lpde6c9d98fer34,lpde6c9d98fer35,lpde6c9d98fer36,lpde6c9d98fer37],[5,3,3,4,1,3,6]⟩,⟨[lpde6c9d98fer9,lpde6c9d98fer28,lpde6c9d98fer38,lpde6c9d98fer39,lpde6c9d98fer40,lpde6c9d98fer41],[2,1,1,1,-3,1]⟩]
private theorem lpde6c9d98fek4:FQ.allOk 6 lpde6c9d98fec4=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec5:List FQ.C:=[⟨[lpde6c9d98fer12,lpde6c9d98fer42,lpde6c9d98fer43,lpde6c9d98fer44,lpde6c9d98fer45,lpde6c9d98fer46,lpde6c9d98fer47],[4,4,12,8,-3,12,12]⟩]
private theorem lpde6c9d98fek5:FQ.allOk 7 lpde6c9d98fec5=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec6:List FQ.C:=[⟨[lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer29,lpde6c9d98fer30,lpde6c9d98fer48,lpde6c9d98fer49,lpde6c9d98fer50,lpde6c9d98fer51,lpde6c9d98fer52],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer29,lpde6c9d98fer30,lpde6c9d98fer48,lpde6c9d98fer49,lpde6c9d98fer50,lpde6c9d98fer53,lpde6c9d98fer52],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer29,lpde6c9d98fer30,lpde6c9d98fer48,lpde6c9d98fer49,lpde6c9d98fer50,lpde6c9d98fer54,lpde6c9d98fer52],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer55,lpde6c9d98fer56,lpde6c9d98fer30,lpde6c9d98fer57,lpde6c9d98fer58,lpde6c9d98fer59,lpde6c9d98fer60,lpde6c9d98fer61],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer55,lpde6c9d98fer56,lpde6c9d98fer30,lpde6c9d98fer57,lpde6c9d98fer58,lpde6c9d98fer59,lpde6c9d98fer60,lpde6c9d98fer62],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer63,lpde6c9d98fer64,lpde6c9d98fer65,lpde6c9d98fer66,lpde6c9d98fer67,lpde6c9d98fer68,lpde6c9d98fer69,lpde6c9d98fer26],[16,3,1,6,6,32,-6,3,126]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer55,lpde6c9d98fer70,lpde6c9d98fer71,lpde6c9d98fer72,lpde6c9d98fer73,lpde6c9d98fer74,lpde6c9d98fer75],[12,8,4,4,12,8,-3,12]⟩,⟨[lpde6c9d98fer12,lpde6c9d98fer63,lpde6c9d98fer76,lpde6c9d98fer77,lpde6c9d98fer78,lpde6c9d98fer79,lpde6c9d98fer80,lpde6c9d98fer81,lpde6c9d98fer26],[20,4,4,8,40,-7,4,4,164]⟩,⟨[lpde6c9d98fer82,lpde6c9d98fer83,lpde6c9d98fer84,lpde6c9d98fer85,lpde6c9d98fer86,lpde6c9d98fer87,lpde6c9d98fer26,lpde6c9d98fer46],[12,36,24,-9,4,4,28,36]⟩]
private theorem lpde6c9d98fek6:FQ.allOk 8 lpde6c9d98fec6=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec7:List FQ.C:=[⟨[lpde6c9d98fer12,lpde6c9d98fer24,lpde6c9d98fer30,lpde6c9d98fer88,lpde6c9d98fer89,lpde6c9d98fer78,lpde6c9d98fer90,lpde6c9d98fer91,lpde6c9d98fer92,lpde6c9d98fer93,lpde6c9d98fer27,lpde6c9d98fer94,lpde6c9d98fer95],[105,153,2,105,60,120,-10,1,100,4,153,1,55]⟩]
private theorem lpde6c9d98fek7:FQ.allOk 12 lpde6c9d98fec7=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec8:List FQ.C:=[⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer12,lpde6c9d98fer98,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer104,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer107,lpde6c9d98fer108,lpde6c9d98fer109],[1,519705433,6554320226,3200,3277392432,100,575060042,858679538,5661003401,9379480836,5661000201,9338998299,-5188424958,1033473666,1037644935]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer12,lpde6c9d98fer98,lpde6c9d98fer99,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer104,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer107,lpde6c9d98fer108,lpde6c9d98fer110,lpde6c9d98fer111],[1,519705433,6554320226,3200,3277392432,575060042,858679538,5661003401,9379480836,5661000201,9338998299,-5188424958,1033473666,100,1037644935]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer115,lpde6c9d98fer116,lpde6c9d98fer117,lpde6c9d98fer118,lpde6c9d98fer119,lpde6c9d98fer120],[2,1039410866,2066947332,50545605122,6554784864,200,1150120084,1717359076,9059146792,17587090730,48758958672,1090944268,30080955674,9595528789,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer115,lpde6c9d98fer116,lpde6c9d98fer117,lpde6c9d98fer118,lpde6c9d98fer119,lpde6c9d98fer110,lpde6c9d98fer111],[2,1039410866,2066947332,50545605122,6554784864,1150120084,1717359076,9059146792,17587090730,48758958672,1090944268,30080955674,9595528789,200,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer115,lpde6c9d98fer116,lpde6c9d98fer117,lpde6c9d98fer118,lpde6c9d98fer121,lpde6c9d98fer122],[2,1039410866,2066947332,50545605122,6554784864,200,1150120084,1717359076,9059146792,17587090730,48758958672,1090944268,30080955674,7520238919,2075289870]⟩]
private theorem lpde6c9d98fek8:FQ.allOk 14 lpde6c9d98fec8=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec9:List FQ.C:=[⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer100,lpde6c9d98fer125,lpde6c9d98fer126,lpde6c9d98fer127,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer129,lpde6c9d98fer130,lpde6c9d98fer22],[2,1039410866,2066947332,13512109443,61674663070,10018478782,200,720780315,2867479160,2276756215,6315804037,53087784918,-8329177199,429339769,2075289870,6554784864]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer129,lpde6c9d98fer130,lpde6c9d98fer133,lpde6c9d98fer27],[2,1039410866,2066947332,26016722504,6406756157,24620945980,200,12172998677,30835359575,5750600420,45348679623,-14095419719,1150120084,2075289870,2883121260,18066161116]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer134,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer125,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer130,lpde6c9d98fer135],[2,1039410866,2066947332,17630121688,12157356577,1150120084,6554784864,200,1150120084,17587561488,13323118761,16698158339,15781317667,-4894459047,2075289870,1717359076]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer125,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer129,lpde6c9d98fer110,lpde6c9d98fer111],[2,1039410866,2066947332,27504936375,11452218362,6554784864,720780315,4278028649,12893778992,28719671871,2867479160,18633154727,-8329177199,429339769,200,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer136,lpde6c9d98fer129,lpde6c9d98fer130],[2,1039410866,2066947332,20777653435,5685975842,6554784864,200,10044271169,12893778992,22472909141,5750600420,24879917457,-9290217619,240260105,429339769,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer136,lpde6c9d98fer129,lpde6c9d98fer110,lpde6c9d98fer111],[2,1039410866,2066947332,20777653435,5685975842,6554784864,10044271169,12893778992,22472909141,5750600420,24879917457,-9290217619,240260105,429339769,200,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer128,lpde6c9d98fer136,lpde6c9d98fer139,lpde6c9d98fer130],[12,6236465196,12401683992,32531116196,10815375552,39328709184,1200,215579017548,10304154456,42471323964,137042905992,111478529004,-101088369971,2300240168,250082620068,12451739220]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer128,lpde6c9d98fer136,lpde6c9d98fer139,lpde6c9d98fer110,lpde6c9d98fer111],[12,6236465196,12401683992,32531116196,10815375552,39328709184,215579017548,10304154456,42471323964,137042905992,111478529004,-101088369971,2300240168,250082620068,1200,12451739220]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer141,lpde6c9d98fer142,lpde6c9d98fer130,lpde6c9d98fer143],[2,1039410866,2066947332,3511858576,27289839236,24258935554,6554784864,200,15040477837,49395517038,-8344819299,13323118761,1893060240,575060042,2075289870,9536720900]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer144],[2,1039410866,2066947332,42712401846,44398801096,7078553994,6554784864,200,5750600420,15040477837,9536720900,53181637518,-8344819299,13323118761,2075289870,575060042]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer130,lpde6c9d98fer145,lpde6c9d98fer146],[2,1039410866,2066947332,3014320824,7715112360,6554784864,200,15287321320,1717359076,10721771074,20401363374,11105794038,-8344819299,2075289870,476836045,98223997]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer141,lpde6c9d98fer130,lpde6c9d98fer148],[2,1039410866,2066947332,15923879686,21396399416,9536720900,9953854204,6554784864,200,15040477837,35929836258,-8344819299,13323118761,8625900630,2075289870,575060042]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer149],[6,3118232598,6200841996,1766835698,29685595728,28610162700,55739264502,19664354592,600,11501200840,45121433511,90537707514,-25034457897,39969356283,6225869610,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer150],[12,6236465196,12401683992,26536073076,105375994816,57220325400,111478529004,39328709184,1200,11501200840,90242867022,204077816708,-50068915794,79938712566,12451739220,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer142,lpde6c9d98fer110,lpde6c9d98fer111],[2,1039410866,2066947332,7297979056,44398801096,9536720900,7078553994,6554784864,5750600420,15040477837,53181637518,-8344819299,13323118761,575060042,200,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer151,lpde6c9d98fer130,lpde6c9d98fer152,lpde6c9d98fer143],[2,1039410866,2066947332,10538725188,26151995794,6554784864,200,15040477837,34804067300,10805329258,-8344819299,13323118761,94653012,2075289870,480407030,7643660660]⟩]
private theorem lpde6c9d98fek9:FQ.allOk 15 lpde6c9d98fec9=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec10:List FQ.C:=[⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer144],[2,1039410866,2066947332,10976280398,9536720900,7078553994,6554784864,200,5750600420,15040477837,30982236970,22199400548,-8344819299,13323118761,2075289870,575060042]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer145,lpde6c9d98fer146],[2,1039410866,2066947332,9222272772,6554784864,200,15287321320,1717359076,7707450250,18894202962,11105794038,-8344819299,2075289870,1507160412,476836045,98223997]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer151,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer148],[2,1039410866,2066947332,4144598156,3786120480,24330355254,6554784864,200,15040477837,30179235838,-8344819299,13323118761,287530021,2075289870,2765571679,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer151,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer154,lpde6c9d98fer143],[2,1039410866,2066947332,32153254752,6554784864,200,11433596195,3606881642,26393115358,-8344819299,9716237119,94653012,2075289870,3873485712,480407030,7643660660]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer144],[2,1039410866,2066947332,33175680946,44398801096,9536720900,7078553994,6554784864,200,5750600420,15040477837,53181637518,-8344819299,13323118761,2075289870,575060042]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer145,lpde6c9d98fer146],[50,25985271650,51673683300,188942029620,513969863730,163869621600,5000,193241003380,376011945925,655528910190,-208620482475,333077969025,51882246750,132150025110,2473799644,11902701406]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer151,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer155],[2,1039410866,2066947332,4144598156,3786120480,24330355254,6554784864,200,15040477837,30179235838,-8344819299,13323118761,287530021,2075289870,2765571679,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer151,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer156,lpde6c9d98fer143],[26,13512341258,26870315316,389167889976,85212203232,2600,129420469335,66105742546,323894218454,-108482650887,107094801347,1710896186,26978768310,43149208806,960814060,89759447980]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer151,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer157,lpde6c9d98fer143],[14,7275876062,14468631324,215464642664,45883494048,1400,80035173365,25248171494,184751807506,-58413735093,68013659833,1142978114,14527029090,29516435134,240203515,43897484020]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer153,lpde6c9d98fer146],[2,1039410866,2066947332,9895198576,9536720900,18579754834,6554784864,200,5750600420,15040477837,30179235838,-8344819299,13323118761,2075289870,1327921574,575060042]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer151,lpde6c9d98fer130,lpde6c9d98fer158],[2,1039410866,2066947332,8625868630,19216281200,14515585664,6554784864,200,1717359076,30080955674,30080955674,7176834158,-8344819299,575060042,2075289870,17251801260]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer151,lpde6c9d98fer110,lpde6c9d98fer111],[2,1039410866,2066947332,8625868630,1964479940,14515585664,6554784864,17251801260,1717359076,30080955674,30080955674,7176834158,-8344819299,575060042,200,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer141,lpde6c9d98fer159,lpde6c9d98fer130],[2,1039410866,2066947332,22230602024,9536752900,6554784864,200,14623376533,9536720900,417101304,35929836258,-8344819299,12906017457,8625900630,575060042,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer141,lpde6c9d98fer159,lpde6c9d98fer110,lpde6c9d98fer111],[2,1039410866,2066947332,22230602024,9536752900,6554784864,14623376533,9536720900,417101304,35929836258,-8344819299,12906017457,8625900630,575060042,200,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer160,lpde6c9d98fer130,lpde6c9d98fer152,lpde6c9d98fer143],[2,1039410866,2066947332,25366807456,24450248876,26151995794,6554784864,200,15040477837,47502456798,-8344819299,13323118761,47326506,2075289870,527733536,9063455840]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer146],[2,1039410866,2066947332,8208799326,9895198576,18579754834,6554784864,200,5750600420,15040477837,9536720900,30179235838,-8344819299,13323118761,2075289870,575060042]⟩]
private theorem lpde6c9d98fek10:FQ.allOk 15 lpde6c9d98fec10=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec11:List FQ.C:=[⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer160,lpde6c9d98fer130,lpde6c9d98fer148],[22,11433519526,22736420652,167929898256,183604989796,204377303174,72102633504,2200,165445256207,87652128640,377976397578,-91793012289,146554306371,1725180126,22828188570,4600480336]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer149],[6,3118232598,6200841996,30376998398,29685595728,55739264502,19664354592,600,11501200840,45121433511,28610162700,90537707514,-25034457897,39969356283,6225869610,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer130,lpde6c9d98fer150],[12,6236465196,12401683992,195234927480,328333052824,39328709184,1200,11501200840,10304154456,42471323964,57220325400,111478529004,204077816708,-50068915794,12451739220,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer161,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer162,lpde6c9d98fer154,lpde6c9d98fer143],[2,1039410866,2066947332,30646094340,6554784864,200,1507160412,11433596195,3606881642,26393115358,-8344819299,9716237119,2075289870,94653012,480407030,7643660660]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer145,lpde6c9d98fer146],[50,25985271650,51673683300,56792004510,513969863730,163869621600,5000,193241003380,376011945925,188942029620,655528910190,-208620482475,333077969025,51882246750,2473799644,11902701406]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer150],[12,6236465196,12401683992,83756398476,105375994816,111478529004,39328709184,1200,11501200840,90242867022,57220325400,204077816708,-50068915794,79938712566,12451739220,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer160,lpde6c9d98fer130,lpde6c9d98fer155],[22,11433519526,22736420652,23049450564,87652128640,204377303174,72102633504,2200,165445256207,297698627962,80277769616,-91793012289,146554306371,1725180126,22828188570,4600480336]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer161,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer160,lpde6c9d98fer130,lpde6c9d98fer156,lpde6c9d98fer143],[50,25985271650,51673683300,736488536130,163869621600,5000,38232732070,243621221995,132390723930,617609201070,-208620482475,200687245095,1710896186,51882246750,2110934144,221309060640]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer160,lpde6c9d98fer130,lpde6c9d98fer148],[22,11433519526,22736420652,23049450564,87652128640,204377303174,72102633504,2200,165445256207,297698627962,80277769616,-91793012289,146554306371,1725180126,22828188570,4600480336]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer132,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer149],[6,3118232598,6200841996,26151924332,28610162700,55739264502,19664354592,600,11501200840,45121433511,88770871816,1766835698,-25034457897,39969356283,6225869610,287530021]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer161,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer160,lpde6c9d98fer130,lpde6c9d98fer157,lpde6c9d98fer143],[26,13512341258,26870315316,392684335850,85212203232,2600,27058196766,148636750535,46889461346,343110499654,-108482650887,126311082547,1142978114,26978768310,527733536,112547590560]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer144],[2,1039410866,2066947332,49790955840,58555909084,6554784864,200,5750600420,7961923843,9536720900,7078553994,53181637518,-8344819299,6244564767,2075289870,575060042]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer160,lpde6c9d98fer130,lpde6c9d98fer148],[22,11433519526,22736420652,80277769616,183604989796,87652128640,204377303174,72102633504,2200,165445256207,377976397578,-91793012289,146554306371,1725180126,22828188570,4600480336]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer128,lpde6c9d98fer136,lpde6c9d98fer160,lpde6c9d98fer110,lpde6c9d98fer111],[100,51970543300,103347366600,236358937735,715334679770,327739243200,1588089629510,85867953800,353927699700,1142024216600,928987741700,-390865019080,5275189174,20840218339,10000,103764493500]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer163,lpde6c9d98fer130,lpde6c9d98fer152,lpde6c9d98fer143],[2,1039410866,2066947332,24025889786,23503718756,27414035954,6554784864,200,15040477837,46871436718,-8344819299,13323118761,63102008,2075289870,511958034,9536720900]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer163,lpde6c9d98fer130,lpde6c9d98fer148],[10,5197054330,10334736660,88486450095,106981997080,92898774170,32773924320,1000,75202389185,47683604500,179649181290,-41724096495,66615593805,862590063,10376449350,2012710147]⟩]
private theorem lpde6c9d98fek11:FQ.allOk 15 lpde6c9d98fec11=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec12:List FQ.C:=[⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer161,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer163,lpde6c9d98fer130,lpde6c9d98fer154,lpde6c9d98fer143],[2,1039410866,2066947332,30961604380,6554784864,200,3084710612,11433596195,3606881642,26393115358,-8344819299,9716237119,63102008,2075289870,511958034,9536720900]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer130,lpde6c9d98fer146],[2,1039410866,2066947332,9895198576,8208799326,18579754834,6554784864,200,5750600420,15040477837,1327921574,30179235838,-8344819299,13323118761,2075289870,575060042]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer163,lpde6c9d98fer130,lpde6c9d98fer148],[10,5197054330,10334736660,40802845595,106981997080,47683604500,92898774170,32773924320,1000,75202389185,179649181290,-41724096495,66615593805,862590063,10376449350,2012710147]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer163,lpde6c9d98fer130,lpde6c9d98fer155],[10,5197054330,10334736660,40802845595,106981997080,47683604500,92898774170,32773924320,1000,75202389185,179649181290,-41724096495,66615593805,862590063,10376449350,2012710147]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer161,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer163,lpde6c9d98fer130,lpde6c9d98fer156,lpde6c9d98fer143],[38,19748806454,39271999308,575471532370,124540912416,3800,40690970438,186520845665,99248233238,470751709762,-158551566681,153891023221,1710896186,39430507530,1535874102,181197697100]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer161,lpde6c9d98fer113,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer128,lpde6c9d98fer140,lpde6c9d98fer163,lpde6c9d98fer130,lpde6c9d98fer157,lpde6c9d98fer143],[40,20788217320,41338946640,624351667940,131095697280,4000,56574631900,228671923900,72137632840,527862307160,-166896385980,194324742380,2285956228,41505797400,767937051,190734418000]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer128,lpde6c9d98fer136,lpde6c9d98fer163,lpde6c9d98fer110,lpde6c9d98fer111],[240,124729303920,248033679840,546421232225,1466720611380,786574183680,4311580350960,206083089120,849426479280,2740858119840,2229570580080,-979756482470,4324366682,62520655017,24000,249034784400]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer125,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer164,lpde6c9d98fer129,lpde6c9d98fer165],[2,1039410866,2066947332,27504936375,11452218362,6554784864,200,720780315,4278028649,12893778992,28719671871,2867479160,18633154727,-8329177199,429339769,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer164,lpde6c9d98fer136,lpde6c9d98fer129,lpde6c9d98fer165],[2,1039410866,2066947332,20777653435,5685975842,6554784864,200,10044271169,12893778992,22472909141,5750600420,24879917457,-9290217619,240260105,429339769,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer164,lpde6c9d98fer136,lpde6c9d98fer139,lpde6c9d98fer165],[12,6236465196,12401683992,32531116196,10815375552,39328709184,1200,215579017548,10304154456,42471323964,137042905992,111478529004,-101088369971,2300240168,250082620068,12451739220]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer164,lpde6c9d98fer140,lpde6c9d98fer142,lpde6c9d98fer165],[2,1039410866,2066947332,7297979056,44398801096,9536720900,7078553994,6554784864,200,5750600420,15040477837,53181637518,-8344819299,13323118761,575060042,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer164,lpde6c9d98fer151,lpde6c9d98fer165],[2,1039410866,2066947332,8625868630,1964479940,14515585664,6554784864,200,17251801260,1717359076,30080955674,30080955674,7176834158,-8344819299,575060042,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer164,lpde6c9d98fer140,lpde6c9d98fer141,lpde6c9d98fer159,lpde6c9d98fer165],[2,1039410866,2066947332,22230602024,9536752900,6554784864,200,14623376533,9536720900,417101304,35929836258,-8344819299,12906017457,8625900630,575060042,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer164,lpde6c9d98fer136,lpde6c9d98fer160,lpde6c9d98fer165],[100,51970543300,103347366600,236358937735,715334679770,327739243200,10000,1588089629510,85867953800,353927699700,1142024216600,928987741700,-390865019080,5275189174,20840218339,103764493500]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer164,lpde6c9d98fer136,lpde6c9d98fer163,lpde6c9d98fer165],[240,124729303920,248033679840,546421232225,1466720611380,786574183680,24000,4311580350960,206083089120,849426479280,2740858119840,2229570580080,-979756482470,4324366682,62520655017,249034784400]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer125,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer166,lpde6c9d98fer129,lpde6c9d98fer165],[2,1039410866,2066947332,27504936375,11452218362,6554784864,200,720780315,4278028649,12893778992,28719671871,2867479160,18633154727,8329177199,429339769,2075289870]⟩]
private theorem lpde6c9d98fek12:FQ.allOk 15 lpde6c9d98fec12=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec13:List FQ.C:=[⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer131,lpde6c9d98fer132,lpde6c9d98fer166,lpde6c9d98fer136,lpde6c9d98fer129,lpde6c9d98fer165],[2,1039410866,2066947332,20777653435,5685975842,6554784864,200,10044271169,12893778992,22472909141,5750600420,24879917457,9290217619,240260105,429339769,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer166,lpde6c9d98fer136,lpde6c9d98fer139,lpde6c9d98fer165],[12,6236465196,12401683992,32531116196,10815375552,39328709184,1200,215579017548,10304154456,42471323964,137042905992,111478529004,101088369971,2300240168,250082620068,12451739220]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer123,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer113,lpde6c9d98fer106,lpde6c9d98fer166,lpde6c9d98fer140,lpde6c9d98fer142,lpde6c9d98fer165],[2,1039410866,2066947332,7297979056,44398801096,9536720900,7078553994,6554784864,200,5750600420,15040477837,53181637518,8344819299,13323118761,575060042,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer166,lpde6c9d98fer151,lpde6c9d98fer165],[2,1039410866,2066947332,8625868630,1964479940,14515585664,6554784864,200,17251801260,1717359076,30080955674,30080955674,7176834158,8344819299,575060042,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer56,lpde6c9d98fer124,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer113,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer106,lpde6c9d98fer166,lpde6c9d98fer140,lpde6c9d98fer141,lpde6c9d98fer159,lpde6c9d98fer165],[2,1039410866,2066947332,22230602024,9536752900,6554784864,200,14623376533,9536720900,417101304,35929836258,8344819299,12906017457,8625900630,575060042,2075289870]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer166,lpde6c9d98fer136,lpde6c9d98fer160,lpde6c9d98fer165],[100,51970543300,103347366600,236358937735,715334679770,327739243200,10000,1588089629510,85867953800,353927699700,1142024216600,928987741700,390865019080,5275189174,20840218339,103764493500]⟩,⟨[lpde6c9d98fer96,lpde6c9d98fer97,lpde6c9d98fer112,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer100,lpde6c9d98fer138,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer116,lpde6c9d98fer105,lpde6c9d98fer166,lpde6c9d98fer136,lpde6c9d98fer163,lpde6c9d98fer165],[240,124729303920,248033679840,546421232225,1466720611380,786574183680,24000,4311580350960,206083089120,849426479280,2740858119840,2229570580080,979756482470,4324366682,62520655017,249034784400]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer168,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer115,lpde6c9d98fer170,lpde6c9d98fer110,lpde6c9d98fer171,lpde6c9d98fer172],[1,1,1033473666,24379474336,26909218963,26015895737,3277392432,100,575060042,858679538,3984101263,9339017498,519705433,20240902832,15040477837,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer170,lpde6c9d98fer110,lpde6c9d98fer128,lpde6c9d98fer171,lpde6c9d98fer174],[1,1033473666,24379474336,5118178132,4224854907,164386599,3113005833,100,575060042,858679538,13323118761,519705433,26466914498,259393477,18153483670,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer128,lpde6c9d98fer171,lpde6c9d98fer175,lpde6c9d98fer176,lpde6c9d98fer174],[1,1033473666,24379474336,5118178132,4224854907,164386599,3113005833,100,575060042,858679538,13323118761,259393477,18153483670,26466914498,-519705433,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer128,lpde6c9d98fer171,lpde6c9d98fer177,lpde6c9d98fer178,lpde6c9d98fer174],[3,3100420998,73138423008,15354534396,12674564721,493159797,9339017499,300,1725180126,2576038614,39969356283,778180431,54460451010,-78881038061,519705433,3112934805]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer128,lpde6c9d98fer171,lpde6c9d98fer179,lpde6c9d98fer180,lpde6c9d98fer174],[1,1033473666,24379474336,5118178132,4224854907,164386599,3113005833,100,575060042,858679538,13323118761,259393477,18153483670,25947209065,519705433,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer170,lpde6c9d98fer181,lpde6c9d98fer182,lpde6c9d98fer164,lpde6c9d98fer109,lpde6c9d98fer174],[1,16066043508,23271661802,4224854907,164386599,3113005833,100,575060042,858679538,13323118761,519705433,9840052842,8313430828,259393477,1033473666,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer161,lpde6c9d98fer115,lpde6c9d98fer104,lpde6c9d98fer183,lpde6c9d98fer184,lpde6c9d98fer185,lpde6c9d98fer186,lpde6c9d98fer187,lpde6c9d98fer87],[1,519705433,10232340724,3277392432,100,575060042,858679538,9339017499,21000,15040456837,-5188416758,10359758275,1033473666,1037644935,29999997000,9338996499]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer161,lpde6c9d98fer183,lpde6c9d98fer188,lpde6c9d98fer184,lpde6c9d98fer185,lpde6c9d98fer186,lpde6c9d98fer189,lpde6c9d98fer190],[3,1559116299,57100358986,24200852972,9832177296,300,1725180126,2576038614,16038064022,4099041318,18718033697,31079274825,3100420998,3112934805,57633580482,45121433511]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer115,lpde6c9d98fer127,lpde6c9d98fer183,lpde6c9d98fer184,lpde6c9d98fer185,lpde6c9d98fer186,lpde6c9d98fer187,lpde6c9d98fer191,lpde6c9d98fer192],[1,519705433,24379474336,893323225,3277392432,100,575060042,9339017499,15040477837,4150579741,10359758275,1033473666,1037644935,29999997000,24379495336,858679538]⟩]
private theorem lpde6c9d98fek13:FQ.allOk 15 lpde6c9d98fec13=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec14:List FQ.C:=[⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer188,lpde6c9d98fer184,lpde6c9d98fer185,lpde6c9d98fer186,lpde6c9d98fer193,lpde6c9d98fer190,lpde6c9d98fer194],[1,519705433,6225990666,18528019941,683173553,2594218879,100,575060042,858679538,518786954,10359758275,1033473666,1037644935,17547973668,15040477837,18153483670]⟩]
private theorem lpde6c9d98fek14:FQ.allOk 15 lpde6c9d98fec14=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec15:List FQ.C:=[⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer170,lpde6c9d98fer110,lpde6c9d98fer197,lpde6c9d98fer198,lpde6c9d98fer172],[3,3100420998,73138423008,24957309876,5964917641,17635792769,10398930405,20231107701,300,1725180126,2576038614,15040477837,1559116299,35832382686,3111290727,32676270606,3112934805]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer170,lpde6c9d98fer110,lpde6c9d98fer128,lpde6c9d98fer198,lpde6c9d98fer174],[3,3100420998,73138423008,24957309876,5964917641,17635792769,10398930405,20231107701,300,1725180126,2576038614,15040477837,1559116299,35832382686,6224225532,32676270606,3112934805]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer128,lpde6c9d98fer198,lpde6c9d98fer175,lpde6c9d98fer176,lpde6c9d98fer174],[3,3100420998,73138423008,24957309876,5964917641,17635792769,10398930405,20231107701,300,1725180126,2576038614,15040477837,6224225532,32676270606,35832382686,-1559116299,3112934805]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer128,lpde6c9d98fer198,lpde6c9d98fer177,lpde6c9d98fer178,lpde6c9d98fer174],[3,3100420998,73138423008,24957309876,5964917641,17635792769,10398930405,20231107701,300,1725180126,2576038614,15040477837,6224225532,32676270606,-35312677253,519705433,3112934805]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer128,lpde6c9d98fer198,lpde6c9d98fer179,lpde6c9d98fer180,lpde6c9d98fer174],[3,3100420998,73138423008,24957309876,5964917641,17635792769,10398930405,20231107701,300,1725180126,2576038614,15040477837,6224225532,32676270606,34273266387,1559116299,3112934805]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer196,lpde6c9d98fer170,lpde6c9d98fer181,lpde6c9d98fer182,lpde6c9d98fer168,lpde6c9d98fer166,lpde6c9d98fer174],[2,2066947332,41808458934,50545911164,35653996646,6554784864,200,1150120084,1717359076,23195877270,1150120084,1039410866,19680105684,5800369654,32479476006,4894459047,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer196,lpde6c9d98fer170,lpde6c9d98fer181,lpde6c9d98fer182,lpde6c9d98fer168,lpde6c9d98fer200,lpde6c9d98fer174],[2,2066947332,41808458934,50545911164,35653996646,6554784864,200,1150120084,1717359076,23195877270,1150120084,1039410866,19680105684,5800369654,32479476006,4894459047,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer196,lpde6c9d98fer170,lpde6c9d98fer181,lpde6c9d98fer182,lpde6c9d98fer168,lpde6c9d98fer201,lpde6c9d98fer174],[2,2066947332,41808458934,50545911164,35653996646,6554784864,200,1150120084,1717359076,23195877270,1150120084,1039410866,19680105684,5800369654,32479476006,4894459047,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer110,lpde6c9d98fer202,lpde6c9d98fer188,lpde6c9d98fer109,lpde6c9d98fer203,lpde6c9d98fer204,lpde6c9d98fer205],[1,519705433,28604329243,4599391178,683173553,2594218879,100,575060042,858679538,13323118761,25947209065,4224854907,518786954,1033473666,9076741835,9076741835,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer110,lpde6c9d98fer202,lpde6c9d98fer188,lpde6c9d98fer206,lpde6c9d98fer203,lpde6c9d98fer207,lpde6c9d98fer208],[1,519705433,28604329243,4599391178,683173553,2594218879,100,575060042,858679538,13323118761,25947209065,4224854907,518786954,1033473666,9076741835,9076741835,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer202,lpde6c9d98fer188,lpde6c9d98fer184,lpde6c9d98fer206,lpde6c9d98fer203,lpde6c9d98fer209,lpde6c9d98fer208],[1,519705433,28604329243,4599391178,683173553,2594218879,100,575060042,858679538,13323118761,4224854907,518786954,10359758275,1033473666,9076741835,9076741835,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer188,lpde6c9d98fer184,lpde6c9d98fer185,lpde6c9d98fer203,lpde6c9d98fer186,lpde6c9d98fer193,lpde6c9d98fer190,lpde6c9d98fer209],[1,519705433,24379474336,374536271,683173553,2594218879,100,575060042,858679538,518786954,10359758275,1033473666,9076741835,1037644935,17547973668,15040477837,9076741835]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer114,lpde6c9d98fer104,lpde6c9d98fer170,lpde6c9d98fer188,lpde6c9d98fer210,lpde6c9d98fer211,lpde6c9d98fer175,lpde6c9d98fer212,lpde6c9d98fer203],[3,53491364719,17284420318,2049520659,7782656637,300,1725180126,2576038614,20322297994,19647058289,1559116299,1556360862,16160811505,3100420998,7785003906,3112934805,9326290608]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer213,lpde6c9d98fer214,lpde6c9d98fer215,lpde6c9d98fer164,lpde6c9d98fer109,lpde6c9d98fer174],[7,3637938031,123630913370,24855391401,75025683281,3916616341,700,4025420294,6010756766,31087277109,83707060257,47025406982,9340263385,-78112684091,16391245585,7234315662,7263514545]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer195,lpde6c9d98fer28,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer216,lpde6c9d98fer205,lpde6c9d98fer190,lpde6c9d98fer217],[8,4157643464,8267789328,153689379952,27890415924,87981704516,800,4600480336,6869436304,11598288056,110300185732,57100421986,-96589125966,18173335477,8301159480,85528958528,15754007250]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer215,lpde6c9d98fer216,lpde6c9d98fer205,lpde6c9d98fer218],[7,3637938031,7234315662,131321803002,81834433454,16397267475,39339014499,700,4025420294,6010756766,52648418153,52643921004,32769534083,-52643921004,10589741173,7263514545,39334517350]⟩]
private theorem lpde6c9d98fek15:FQ.allOk 16 lpde6c9d98fec15=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec16:List FQ.C:=[⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer219,lpde6c9d98fer114,lpde6c9d98fer110,lpde6c9d98fer215,lpde6c9d98fer216,lpde6c9d98fer205,lpde6c9d98fer192,lpde6c9d98fer220],[1,519705433,1033473666,24379474336,8319103292,3466310135,6743702567,100,575060042,12015291105,3025186732,11424422129,-10892090202,2074741844,1037644935,858679538,10892090202]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer221,lpde6c9d98fer109,lpde6c9d98fer222],[1,519705433,17928423721,1868052677,1415852855,9917360750,292651952,100,575060042,858679538,4441039587,11424422129,6451050615,-10892090202,2074741844,1033473666,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer195,lpde6c9d98fer28,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer223,lpde6c9d98fer208,lpde6c9d98fer190],[1,519705433,1033473666,17635771769,1575400725,1123200903,10210012702,100,575060042,858679538,3025186732,11424422129,6743702567,-10892090202,2074741844,1037644935,5964917641]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer219,lpde6c9d98fer114,lpde6c9d98fer110,lpde6c9d98fer215,lpde6c9d98fer223,lpde6c9d98fer208,lpde6c9d98fer192,lpde6c9d98fer220],[1,519705433,1033473666,24379474336,8319103292,3466310135,6743702567,100,575060042,12015291105,3025186732,11424422129,-10892090202,2074741844,1037644935,858679538,10892090202]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer108,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer229,lpde6c9d98fer22,lpde6c9d98fer230],[6,3118232598,600,8648859364,81934639618,263055720114,260531431406,-42286259157,6200841996,3450360252,6225869610,171351122636,55739264502,73037992062,8649363780,19664354592,99763498564]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer190,lpde6c9d98fer229,lpde6c9d98fer27,lpde6c9d98fer231],[2,1039410866,12600175907,21081668983,200,30408172345,87685240038,74457307246,-14095419719,2066947332,1150120084,2075289870,59999994000,24345997354,2883121260,14526884119,9289877417]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer190,lpde6c9d98fer229,lpde6c9d98fer232,lpde6c9d98fer27,lpde6c9d98fer233],[40,20788217320,674369416700,4029780184424,4000,300809556740,1016009444480,267112964965,41338946640,60161911348,41505797400,1199999880000,412600927744,206300463872,37159509668,3898684487144,3682465824100]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer108,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer22,lpde6c9d98fer235,lpde6c9d98fer236],[2,1039410866,200,34183694859,108301684997,9755101441,100588107108,-21688306319,2066947332,1150120084,2075289870,20979588236,8824653393,24345997354,6554784864,2883121260,30371546400]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer108,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer22,lpde6c9d98fer235,lpde6c9d98fer237],[4,2078821732,48857186836,224612372036,400,11501200840,64441434780,12776480371,4133894664,2300240168,4150579740,119999988000,37159509668,48691994708,13109569728,5766242520,163869279236]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer108,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer238,lpde6c9d98fer22,lpde6c9d98fer230],[6,3118232598,20182353236,600,42291722293,133315263414,159622187306,-20662849707,6200841996,1288019307,6225869610,179999982000,77362673952,77362673952,2162340945,19664354592,106251025815]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer195,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer190,lpde6c9d98fer22,lpde6c9d98fer237],[8,4157643464,183565878048,221458164532,48691994708,800,2883121260,-37222078068,8433910064,29076595639,8267789328,1717359076,8301159480,239999976000,103150231936,26219139456,249573217740]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer238,lpde6c9d98fer27],[6,3118232598,20182353236,106251025815,600,42291722293,133315263414,159622187306,-20662849707,6200841996,1288019307,6225869610,179999982000,77362673952,77362673952,2162340945,86586671223]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer233,lpde6c9d98fer22,lpde6c9d98fer230],[4,2078821732,43090944316,400,1441560630,5734958320,52908949740,8451798481,4133894664,858679538,4150579740,119999988000,48691994708,51575115968,100440611516,13109569728,110729082266]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer233,lpde6c9d98fer27],[4,2078821732,43090944316,110729082266,400,1441560630,5734958320,52908949740,8451798481,4133894664,858679538,4150579740,119999988000,48691994708,51575115968,100440611516,97619512538]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer239,lpde6c9d98fer22,lpde6c9d98fer1],[6,3118232598,28154983324,600,3450360252,31329355922,97438428018,131717981998,-14683377141,6200841996,6225869610,179999982000,83342146518,90242867022,5152077228,19664354592,29647969620]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer108,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer233,lpde6c9d98fer240,lpde6c9d98fer22,lpde6c9d98fer230],[8,4157643464,83298767372,800,8586795380,100051656960,14741256017,8267789328,1717359076,8301159480,239999976000,103150231936,103150231936,169166889172,2883121260,26219139456,310834923592]⟩]
private theorem lpde6c9d98fek16:FQ.allOk 16 lpde6c9d98fec16=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec17:List FQ.C:=[⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer228,lpde6c9d98fer190,lpde6c9d98fer233,lpde6c9d98fer240,lpde6c9d98fer27],[8,4157643464,83298767372,310834923592,800,8586795380,100051656960,14741256017,8267789328,1717359076,8301159480,239999976000,103150231936,103150231936,169166889172,2883121260,284615784136]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer219,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer241,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer226,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer242],[8,4157643464,26219139456,800,2883121260,103150231936,5642197956,35880809039,119112343757,18647759183,252170554290,-33316708796,8267789328,1717359076,8301159480,234357778044,116031748599]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer140,lpde6c9d98fer243,lpde6c9d98fer244,lpde6c9d98fer227,lpde6c9d98fer228,lpde6c9d98fer187,lpde6c9d98fer245],[14,7275876062,45883494048,1400,105283344859,56967841998,284838915990,486843079838,-58413735093,14468631324,93261831327,6924140756,4025420294,14527029090,270496517194,413075817244,66757046300]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer140,lpde6c9d98fer246,lpde6c9d98fer244,lpde6c9d98fer227,lpde6c9d98fer247],[10,5197054330,881789428450,1102910717656,1402910687656,32773924320,1000,75202389185,1032194416820,2167986416390,-407170826125,10334736660,66615593805,637994685090,39419973173,10376449350,73089345926]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer140,lpde6c9d98fer246,lpde6c9d98fer243,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer248,lpde6c9d98fer249,lpde6c9d98fer236],[16,8315286928,52438278912,1600,120323822696,-12085794652,141584543096,-34495246395,16535578656,106584950088,14293507600,202182548488,16602318960,277817403512,228561850740,9200960672,54965981452]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer140,lpde6c9d98fer243,lpde6c9d98fer244,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer248,lpde6c9d98fer237],[16,8315286928,178926666512,52438278912,1600,120323822696,24472014740,214700161880,-15908800079,16535578656,106584950088,105572461432,4600480336,16602318960,374427490568,127105250052,203399017252]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer102,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer244,lpde6c9d98fer227,lpde6c9d98fer193,lpde6c9d98fer250,lpde6c9d98fer190],[6,3118232598,146276846016,11260081276,19664354592,600,5152077228,34601882684,90439427350,131362315018,-25034457897,6200841996,1725180126,6225869610,-193017808676,17350081424,90242867022]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer195,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer140,lpde6c9d98fer251,lpde6c9d98fer227,lpde6c9d98fer187,lpde6c9d98fer22,lpde6c9d98fer237],[8,4157643464,287045401408,223801207608,14157107988,800,60161911348,-37159509668,8559046864,29092237739,8267789328,53292475044,2300240168,8301159480,286004779360,26219139456,249886059740]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer140,lpde6c9d98fer252,lpde6c9d98fer253,lpde6c9d98fer227],[2,1039410866,37177374644,32701039928,6554784864,200,15040477837,92701033928,39698049762,106264994872,74457307246,-14095419719,2066947332,13323118761,18579754834,1150120084,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer225,lpde6c9d98fer109,lpde6c9d98fer140,lpde6c9d98fer252,lpde6c9d98fer253,lpde6c9d98fer227],[2,1039410866,32701039928,37177374644,6554784864,200,15040477837,55523659284,39698049762,106264994872,74457307246,-14095419719,2066947332,13323118761,18579754834,1150120084,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer114,lpde6c9d98fer196,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer184,lpde6c9d98fer201,lpde6c9d98fer226,lpde6c9d98fer174],[18,9354697794,18602525988,270818197507,77277048290,58993063776,1800,6487022835,38341713189,64582102889,142205028101,387840293854,89949770408,393336124254,74962594791,3864057921,18677608830]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer184,lpde6c9d98fer201,lpde6c9d98fer140,lpde6c9d98fer243,lpde6c9d98fer244,lpde6c9d98fer174],[6,3118232598,6200841996,111576683168,158317645828,28610162700,19664354592,600,45121433511,34601882684,73089345926,131362315018,25034457897,39969356283,17350081424,1725180126,6225869610]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer241,lpde6c9d98fer184,lpde6c9d98fer201,lpde6c9d98fer140,lpde6c9d98fer251,lpde6c9d98fer174],[6,3118232598,6200841996,163430367112,28610162700,19664354592,600,45121433511,1378296998,-13116910266,46473355455,25237693473,131362315018,25034457897,39969356283,1725180126,6225869610]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer201,lpde6c9d98fer140,lpde6c9d98fer252,lpde6c9d98fer253,lpde6c9d98fer174],[2,1039410866,2066947332,37177374644,32701039928,6554784864,200,15040477837,92701033928,39698049762,106264994872,74457307246,14095419719,13323118761,18579754834,1150120084,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer201,lpde6c9d98fer140,lpde6c9d98fer252,lpde6c9d98fer253,lpde6c9d98fer174],[2,1039410866,2066947332,32701039928,37177374644,6554784864,200,15040477837,55523659284,39698049762,106264994872,74457307246,14095419719,13323118761,18579754834,1150120084,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer114,lpde6c9d98fer196,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer184,lpde6c9d98fer254,lpde6c9d98fer226,lpde6c9d98fer174],[18,9354697794,18602525988,270818197507,77277048290,58993063776,1800,6487022835,38341713189,64582102889,142205028101,387840293854,89949770408,393336124254,74962594791,3864057921,18677608830]⟩]
private theorem lpde6c9d98fek17:FQ.allOk 16 lpde6c9d98fec17=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec18:List FQ.C:=[⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer184,lpde6c9d98fer254,lpde6c9d98fer140,lpde6c9d98fer243,lpde6c9d98fer244,lpde6c9d98fer174],[6,3118232598,6200841996,111576683168,158317645828,28610162700,19664354592,600,45121433511,34601882684,73089345926,131362315018,25034457897,39969356283,17350081424,1725180126,6225869610]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer241,lpde6c9d98fer184,lpde6c9d98fer254,lpde6c9d98fer140,lpde6c9d98fer251,lpde6c9d98fer174],[6,3118232598,6200841996,163430367112,28610162700,19664354592,600,45121433511,1378296998,-13116910266,46473355455,25237693473,131362315018,25034457897,39969356283,1725180126,6225869610]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer184,lpde6c9d98fer254,lpde6c9d98fer140,lpde6c9d98fer252,lpde6c9d98fer253,lpde6c9d98fer174],[2,1039410866,2066947332,37177374644,32701039928,6554784864,200,15040477837,92701033928,39698049762,106264994872,74457307246,14095419719,13323118761,18579754834,1150120084,2075289870]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer196,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer256],[1,1033473666,17928423721,1868052677,1415852855,9917360750,292651952,100,575060042,858679538,4441039587,6451050615,-10892090202,-11944127562,-519705433,1037644935,2074741844]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer196,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer257,lpde6c9d98fer109],[1,17928423721,1868052677,1415852855,9917360750,292651952,100,575060042,858679538,4441039587,6451050615,-10892090202,-11944127562,-519705433,1037644935,2074741844,1033473666]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer199,lpde6c9d98fer196,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer226,lpde6c9d98fer187],[6,6200841996,86012542148,30019206451,19664354592,600,2162340945,25787557984,51661866388,137800478660,21462876094,127993808820,-3118232598,6225869610,24987531597,1288019307,38341713189]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer140,lpde6c9d98fer246,lpde6c9d98fer243,lpde6c9d98fer244,lpde6c9d98fer259],[30,31004209980,5954100438318,5972310919868,98321772960,3000,225607167555,3096583250460,6488368086180,-15591162990,31129348050,1221512478375,199846781415,1032194626820,881789428450,118259919519,219268037778]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer195,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer224,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer140,lpde6c9d98fer243,lpde6c9d98fer260,lpde6c9d98fer187,lpde6c9d98fer261],[2,2066947332,350261378,26875530932,6554784864,200,15040477837,1068474914,15406206028,-1039410866,2075289870,3842236677,13323118761,23670106190,1150120084,36329887810,4992071192]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer195,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer215,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer140,lpde6c9d98fer243,lpde6c9d98fer244,lpde6c9d98fer187,lpde6c9d98fer262],[16,16535578656,178926666512,127105250052,52438278912,1600,120323822696,24472014740,206384874952,-8315286928,16602318960,15908800079,106584950088,105572461432,4600480336,374427490568,203399017252]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer102,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer244,lpde6c9d98fer193,lpde6c9d98fer250,lpde6c9d98fer190],[6,6200841996,146276846016,11260081276,19664354592,600,5152077228,34601882684,90439427350,128244082420,-3118232598,6225869610,25034457897,1725180126,-193017808676,17350081424,90242867022]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer195,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer140,lpde6c9d98fer263,lpde6c9d98fer251,lpde6c9d98fer187],[12,12401683992,423309053315,21235661982,39328709184,1200,90242867022,124943029870,319089825108,256488164840,-6236465196,12451739220,50068915794,79938712566,39227993691,3450360252,468235162731]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer140,lpde6c9d98fer252,lpde6c9d98fer253],[2,2066947332,37177374644,32701039928,6554784864,200,15040477837,92701033928,39698049762,106264994872,73417896380,-1039410866,2075289870,14095419719,13323118761,18579754834,1150120084]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer113,lpde6c9d98fer202,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer255,lpde6c9d98fer176,lpde6c9d98fer222,lpde6c9d98fer258,lpde6c9d98fer140,lpde6c9d98fer252,lpde6c9d98fer253],[2,2066947332,32701039928,37177374644,6554784864,200,15040477837,55523659284,39698049762,106264994872,73417896380,-1039410866,2075289870,14095419719,13323118761,18579754834,1150120084]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer196,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer177,lpde6c9d98fer178,lpde6c9d98fer222,lpde6c9d98fer264],[3,3100420998,53785271163,5604158031,4247558565,29752082250,877955856,300,1725180126,2576038614,13323118761,19353151845,-32676270606,-35312677253,519705433,3112934805,6224225532]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer196,lpde6c9d98fer224,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer177,lpde6c9d98fer178,lpde6c9d98fer222,lpde6c9d98fer265,lpde6c9d98fer109],[24,427450463594,53328381378,225273982305,2776088283,2400,13801441008,20608308912,106584950088,7079264275,150577656195,-235924813458,-259847772344,4157643464,24903478440,45546245691,24803367984]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer56,lpde6c9d98fer147,lpde6c9d98fer99,lpde6c9d98fer108,lpde6c9d98fer102,lpde6c9d98fer199,lpde6c9d98fer196,lpde6c9d98fer224,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer177,lpde6c9d98fer178,lpde6c9d98fer222,lpde6c9d98fer266],[6,6200841996,109196889674,22195194240,79393279886,19664354592,600,5152077228,3450360252,30080955674,33629596090,74258192848,23180235170,74077729254,1039410866,6225869610,14683377141]⟩]
private theorem lpde6c9d98fek18:FQ.allOk 16 lpde6c9d98fec18=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec19:List FQ.C:=[⟨[lpde6c9d98fer167,lpde6c9d98fer169,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer28,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer113,lpde6c9d98fer196,lpde6c9d98fer224,lpde6c9d98fer213,lpde6c9d98fer215,lpde6c9d98fer234,lpde6c9d98fer179,lpde6c9d98fer180,lpde6c9d98fer222],[24,24803367984,488178791182,235513364142,43088999541,2776088283,2400,13801441008,20608308912,106584950088,37443428069,59485164813,-53739830694,91092491382,8619175064,12472930392,24903478440]⟩]
private theorem lpde6c9d98fek19:FQ.allOk 16 lpde6c9d98fec19=true:=by decide +kernel
@[reducible] private noncomputable def lpde6c9d98fec20:List FQ.C:=[⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer188,lpde6c9d98fer109,lpde6c9d98fer267,lpde6c9d98fer268,lpde6c9d98fer205],[6,3118232598,146276846016,45815578434,11929835282,35271585538,4099041318,15565313274,600,3450360252,5152077228,30080955674,68546532774,24896902128,6200841996,16338135303,16338135303,6225869610]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer188,lpde6c9d98fer206,lpde6c9d98fer267,lpde6c9d98fer269,lpde6c9d98fer208],[6,3118232598,146276846016,45815578434,11929835282,35271585538,4099041318,15565313274,600,3450360252,5152077228,30080955674,68546532774,24896902128,6200841996,16338135303,16338135303,6225869610]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer110,lpde6c9d98fer188,lpde6c9d98fer206,lpde6c9d98fer267,lpde6c9d98fer270,lpde6c9d98fer208],[6,3118232598,146276846016,45815578434,11929835282,35271585538,4099041318,15565313274,600,3450360252,5152077228,30080955674,68546532774,24896902128,6200841996,16338135303,16338135303,6225869610]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer97,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer103,lpde6c9d98fer196,lpde6c9d98fer104,lpde6c9d98fer188,lpde6c9d98fer210,lpde6c9d98fer271,lpde6c9d98fer184,lpde6c9d98fer267,lpde6c9d98fer186],[1,519705433,17066924832,7081575773,683173553,2594218879,100,575060042,858679538,4673755659,4133894664,7312549504,1896751842,3951109726,1033473666,2091968947,1033473666,1037644935]⟩,⟨[lpde6c9d98fer167,lpde6c9d98fer137,lpde6c9d98fer12,lpde6c9d98fer56,lpde6c9d98fer195,lpde6c9d98fer99,lpde6c9d98fer173,lpde6c9d98fer108,lpde6c9d98fer101,lpde6c9d98fer102,lpde6c9d98fer196,lpde6c9d98fer170,lpde6c9d98fer188,lpde6c9d98fer109,lpde6c9d98fer271,lpde6c9d98fer175,lpde6c9d98fer272,lpde6c9d98fer267],[6,146276846016,45815578434,11929835282,35271585538,4099041318,15565313274,600,3450360252,5152077228,30080955674,3118232598,24896902128,2314445913,3886396083,71664765372,6225869610,16338135303]⟩]
private theorem lpde6c9d98fek20:FQ.allOk 17 lpde6c9d98fec20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x181:MixRules62 .psi 1024 ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpde6c9d98fek8 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpde6c9d98fek8 1 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpde6c9d98fek6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (514) with d3x0|d3x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.floor av ur ezr erz z0x0 d1x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 d1x1 d2x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ez ezr erz hz.hw z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 1 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 3 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 5 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 7 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 5 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 8 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 3 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 7 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 10 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez ezr erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 0 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 4 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpde6c9d98fek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 5 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez ezr erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpde6c9d98fek6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpde6c9d98fek6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpde6c9d98fek8 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpde6c9d98fek8 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpde6c9d98fek8 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 7 ζ hw h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv uk cm hg d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpde6c9d98fek0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpde6c9d98fek0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpde6c9d98fek2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 12 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpde6c9d98fek2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpde6c9d98fek2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpde6c9d98fek20 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv hg ie hs hL d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpde6c9d98fek1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpde6c9d98fek20 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv hg ie hs wax1 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpde6c9d98fek1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpde6c9d98fek20 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpde6c9d98fek1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpde6c9d98fek20 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 13 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re uk ue hk g0x0 wax0 d2x2 d3x0 d4x0
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pos h.pay.pole.1 re hk hs g0x0 wax0 d2x2 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek13 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 d2x2 d3x0 d5x0 d5x1
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 d0x0 d2x2 d3x0 d3x5 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lpde6c9d98fek1 3 h.q.he.2 vr d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpde6c9d98fek14 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 d2x2 d3x0 d3x5 d5x0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpde6c9d98fek20 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 12 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ue cm hs rv lmu2 g0x0 y2 d0x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lpde6c9d98fek6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpde6c9d98fek6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (460) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 d0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 d0x1 d1x1 d1x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 d0x2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpde6c9d98fek4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 T (1379) with d6x0|d6x0
          ·rcases splitGap53 h.modT (by decide) (344) with d7x0|d7x0
           ·rcases step53 p (1310) with d8x0|d8x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpde6c9d98fek6 5 h.q.he.1 h.pay.floor lm high.eq high.w5 g0x0 wax0 d8x0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 4 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0 d10x0
             ·rcases step53 p (1307) with d10x0|d10x0
              ·rcases step53 a (1) with d11x0|d11x0
               ·exact False.elim (FQ.f12 lpde6c9d98fek7 0 h.q.hv.1 h.bi un ie high.eq g0x0 wax0 d1x1 d4x0 d7x0 d9x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 5 ζ h.q.hc h.q.he.2 h.bi h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d7x0 d9x0 d11x0
              ·rcases step53 k (852) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpde6c9d98fek6 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 6 ζ h.q.hc h.q.he.2 h.bi h.cz high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d7x0 d8x0 d9x0 d11x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases splitGap53 h.modT (by decide) (342) with d10x0|d10x0
              ·rcases step53 k (853) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 7 ζ h.q.hc h.cz lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d9x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 8 ζ h.q.hc h.q.he.2 h.q.hi h.cz high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d9x0 d10x0 d11x0
              ·rcases step53 k (853) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·exact False.elim (FQ.f7 lpde6c9d98fek5 0 h.q.he.1 lm high.eq g0x0 wax0 d11x0 d12x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 9 ζ h.q.hc h.q.he.2 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d8x0 d9x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 11 ζ h.q.hc h.q.he.2 h.bi h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d8x0 d9x0
           ·exact False.elim (FQ.f2 lpde6c9d98fek1 4 un d6x0 d7x0)
          ·rcases step53 k (852) with d7x0|d7x0
           ·exact False.elim (FQ.f8 lpde6c9d98fek6 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0)
           ·rcases step53 p (1307) with d8x0|d8x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpde6c9d98fek6 7 h.q.he.1 h.pay.floor high.eq high.w5 g0x0 wax0 d7x0 d8x0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 12 ζ h.q.hc h.q.he.2 h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 13 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 14 ζ h.q.hc h.q.he.2 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d5x0 d6x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek16 15 ζ h.q.hc h.q.he.2 h.cz high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 0 ζ h.q.hc h.q.he.2 h.bi h.cz high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0
         ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lpde6c9d98fek4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d5x2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 1 ζ h.q.hc h.bi h.cz h.pay.floor um ie lm high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d6x0
       ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d0x0 d3x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lpde6c9d98fek4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 2 ζ h.q.hc h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0 d4x0
        ·rcases step53 p (3358) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d5x0
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 4 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d1x2 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 5 ζ h.q.hc h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases step53 k (853) with d5x0|d5x0
         ·exact False.elim (FQ.f8 lpde6c9d98fek6 8 lm high.eq g0x0 wax0 d0x1 d2x0 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x2 d2x0 d3x0 d5x0
        ·exact False.elim (FQ.f3 lpde6c9d98fek2 4 h.q.he.2 d0x1 d2x0 d4x0)
       ·exact False.elim (FQ.f4 lpde6c9d98fek3 0 h.q.he.2 h.bi d0x1 d2x0 d3x0)
      ·exact False.elim (FQ.f6 lpde6c9d98fek4 2 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 wax0 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek17 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 5 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d2x1 d3x0
      ·exact False.elim (FQ.f1 lpde6c9d98fek0 0 d1x0 d3x4)
    ·rcases step53 p (1653) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 6 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x2 d1x3 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (1450) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 7 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm g0x0 g0x1 y2 d0x0 d1x0 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 8 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x2 d1x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 9 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 10 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lpde6c9d98fek4 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 11 ζ h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 12 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek18 15 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpde6c9d98fek19 0 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x181
