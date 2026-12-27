import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofG25663x419
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp51a946bd98r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp51a946bd98r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp51a946bd98r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp51a946bd98r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp51a946bd98r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lp51a946bd98r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp51a946bd98r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lp51a946bd98r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lp51a946bd98r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lp51a946bd98r9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp51a946bd98r10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp51a946bd98r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp51a946bd98r12:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lp51a946bd98r13:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp51a946bd98r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp51a946bd98r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp51a946bd98r16:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp51a946bd98r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lp51a946bd98r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lp51a946bd98r19:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp51a946bd98r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp51a946bd98r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp51a946bd98r22:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp51a946bd98r23:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp51a946bd98r24:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp51a946bd98r25:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp51a946bd98r26:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp51a946bd98r27:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp51a946bd98r28:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp51a946bd98r29:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp51a946bd98r30:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp51a946bd98r31:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lp51a946bd98r32:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lp51a946bd98r33:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp51a946bd98r34:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp51a946bd98r35:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp51a946bd98r36:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lp51a946bd98r37:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lp51a946bd98r38:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lp51a946bd98r39:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp51a946bd98r40:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp51a946bd98r41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp51a946bd98r42:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp51a946bd98r43:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp51a946bd98r44:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp51a946bd98r45:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp51a946bd98r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp51a946bd98r47:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp51a946bd98r48:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp51a946bd98r49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp51a946bd98r50:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp51a946bd98r51:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp51a946bd98r52:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp51a946bd98r53:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lp51a946bd98r54:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lp51a946bd98r55:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp51a946bd98r56:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp51a946bd98r57:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lp51a946bd98r58:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp51a946bd98r59:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp51a946bd98r60:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp51a946bd98r61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lp51a946bd98r62:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp51a946bd98r63:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lp51a946bd98r64:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp51a946bd98r65:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp51a946bd98r66:FQ.R:=.eq (.v 3) (.sub (.v 5) (.v 4))
private noncomputable def lp51a946bd98r67:FQ.R:=.le (.sub (.mul (4) (.v 6)) (.mul (2) (.add (.v 5) (.v 1)))) (.v 7)
private noncomputable def lp51a946bd98r68:FQ.R:=.le (.v 7) (.sub (.mul (4) (.v 6)) (.k 256))
private noncomputable def lp51a946bd98r69:FQ.R:=.le (.v 3) (.k 41)
private noncomputable def lp51a946bd98r70:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp51a946bd98r71:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp51a946bd98r72:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp51a946bd98r73:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp51a946bd98r74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp51a946bd98r75:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp51a946bd98r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp51a946bd98r77:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lp51a946bd98r78:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp51a946bd98r79:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp51a946bd98r80:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp51a946bd98r81:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp51a946bd98r82:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lp51a946bd98r83:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lp51a946bd98r84:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp51a946bd98r85:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp51a946bd98r86:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp51a946bd98r87:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lp51a946bd98r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lp51a946bd98r89:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lp51a946bd98r90:FQ.R:=.le (.v 5) (.k 283)
private noncomputable def lp51a946bd98r91:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 0)
private noncomputable def lp51a946bd98r92:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp51a946bd98r93:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lp51a946bd98r94:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lp51a946bd98r95:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp51a946bd98r96:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp51a946bd98r97:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lp51a946bd98r98:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp51a946bd98r99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lp51a946bd98r100:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lp51a946bd98r101:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp51a946bd98r102:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp51a946bd98r103:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp51a946bd98r104:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lp51a946bd98r105:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lp51a946bd98r106:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp51a946bd98r107:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp51a946bd98r108:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp51a946bd98r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lp51a946bd98r110:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp51a946bd98r111:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp51a946bd98r112:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp51a946bd98r113:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp51a946bd98r114:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp51a946bd98r115:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp51a946bd98r116:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp51a946bd98r117:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp51a946bd98r118:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lp51a946bd98r119:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp51a946bd98r120:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp51a946bd98r121:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lp51a946bd98r122:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp51a946bd98r123:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp51a946bd98r124:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp51a946bd98r125:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lp51a946bd98r126:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def lp51a946bd98r127:FQ.R:=.eq (.v 3) (.k 256)
private noncomputable def lp51a946bd98r128:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def lp51a946bd98r129:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 7))) (.mul (10) (.v 1))) (.mul (48) (.v 8))) (.k 28)) (.v 9)
private noncomputable def lp51a946bd98r130:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp51a946bd98r131:FQ.R:=.le (.v 7) (.k 352)
private noncomputable def lp51a946bd98r132:FQ.R:=.le (.v 9) (.k 286)
private noncomputable def lp51a946bd98r133:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lp51a946bd98r134:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 6)
private noncomputable def lp51a946bd98r135:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp51a946bd98r136:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lp51a946bd98r137:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp51a946bd98r138:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lp51a946bd98r139:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp51a946bd98r140:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp51a946bd98r141:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lp51a946bd98r142:FQ.R:=.le (.v 10) (.k 283)
private noncomputable def lp51a946bd98r143:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp51a946bd98r144:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 88))
private noncomputable def lp51a946bd98r145:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp51a946bd98r146:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lp51a946bd98r147:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lp51a946bd98r148:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (3170897401) (.v 2))) (.mul (16907702575) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-13092305425) (.v 6))) (.mul (-2250475156) (.sub (.v 7) (.v 5)))) (.mul (5688234143) (.v 8))) (.mul (1286050621) (.v 9))) (.mul (1894456756) (.v 10))) (.mul (3974721965) (.v 11))) (.mul (2113182254) (.v 12))) (.mul (2960351439) (.v 13))) (.mul (573472789) (.v 14))) (.k 0)
private noncomputable def lp51a946bd98r149:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp51a946bd98r150:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp51a946bd98r151:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp51a946bd98r152:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp51a946bd98r153:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp51a946bd98r154:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp51a946bd98r155:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp51a946bd98r156:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp51a946bd98r157:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp51a946bd98r158:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp51a946bd98r159:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp51a946bd98r160:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp51a946bd98r161:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp51a946bd98r162:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lp51a946bd98r163:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp51a946bd98r164:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp51a946bd98r165:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp51a946bd98r166:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp51a946bd98r167:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp51a946bd98r168:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp51a946bd98r169:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp51a946bd98r170:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp51a946bd98r171:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lp51a946bd98r172:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lp51a946bd98r173:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp51a946bd98r174:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp51a946bd98r175:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp51a946bd98r176:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp51a946bd98r177:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp51a946bd98r178:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp51a946bd98r179:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lp51a946bd98r180:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp51a946bd98r181:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp51a946bd98r182:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp51a946bd98r183:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lp51a946bd98r184:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp51a946bd98r185:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lp51a946bd98r186:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp51a946bd98r187:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp51a946bd98r188:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp51a946bd98r189:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp51a946bd98r190:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp51a946bd98r191:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp51a946bd98r192:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp51a946bd98r193:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp51a946bd98r194:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp51a946bd98r195:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp51a946bd98r196:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp51a946bd98r197:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp51a946bd98r198:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp51a946bd98r199:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp51a946bd98r200:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp51a946bd98r201:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp51a946bd98r202:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp51a946bd98r203:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp51a946bd98r204:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp51a946bd98r205:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp51a946bd98r206:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp51a946bd98r207:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp51a946bd98r208:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp51a946bd98r209:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp51a946bd98r210:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp51a946bd98r211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp51a946bd98r212:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp51a946bd98r213:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp51a946bd98r214:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp51a946bd98r215:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (3170897401) (.v 2))) (.mul (16907702575) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-13092305425) (.v 6))) (.mul (-2250475156) (.sub (.v 7) (.v 5)))) (.mul (5688234143) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1286050621) (.v 9))) (.mul (1894456756) (.v 10))) (.mul (-25935869165) (.v 11))) (.mul (3974721965) (.v 12))) (.mul (2113182254) (.v 13))) (.mul (2960351439) (.v 14))) (.mul (573472789) (.v 15))) (.k 0)
private noncomputable def lp51a946bd98r216:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp51a946bd98r217:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp51a946bd98r218:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp51a946bd98r219:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp51a946bd98r220:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp51a946bd98r221:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp51a946bd98r222:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp51a946bd98r223:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp51a946bd98r224:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp51a946bd98r225:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp51a946bd98r226:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp51a946bd98r227:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp51a946bd98r228:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp51a946bd98r229:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp51a946bd98r230:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp51a946bd98r231:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp51a946bd98r232:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp51a946bd98r233:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lp51a946bd98r234:FQ.R:=.le (.mul (3) (.k 256)) (.v 15)
private noncomputable def lp51a946bd98r235:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp51a946bd98r236:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def lp51a946bd98r237:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def lp51a946bd98r238:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp51a946bd98r239:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp51a946bd98r240:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lp51a946bd98r241:FQ.R:=.le (.mul (15) (.k 256)) (.v 15)
private noncomputable def lp51a946bd98r242:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp51a946bd98r243:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp51a946bd98r244:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lp51a946bd98r245:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lp51a946bd98r246:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp51a946bd98r247:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp51a946bd98r248:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lp51a946bd98r249:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp51a946bd98r250:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp51a946bd98r251:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp51a946bd98r252:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp51a946bd98r253:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp51a946bd98r254:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp51a946bd98r255:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp51a946bd98r256:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp51a946bd98r257:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp51a946bd98r258:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lp51a946bd98r259:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp51a946bd98r260:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lp51a946bd98r261:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lp51a946bd98r262:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp51a946bd98r263:FQ.R:=.le (.add (.k 41) (.k 1)) (.v 3)
private noncomputable def lp51a946bd98r264:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 63))
private noncomputable def lp51a946bd98r265:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp51a946bd98r266:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp51a946bd98r267:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lp51a946bd98r268:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp51a946bd98r269:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp51a946bd98r270:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp51a946bd98r271:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp51a946bd98r272:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp51a946bd98r273:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp51a946bd98r274:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp51a946bd98r275:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp51a946bd98r276:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp51a946bd98r277:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp51a946bd98r278:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp51a946bd98r279:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp51a946bd98r280:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp51a946bd98r281:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp51a946bd98r282:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp51a946bd98r283:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp51a946bd98r284:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp51a946bd98r285:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lp51a946bd98r286:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lp51a946bd98r287:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lp51a946bd98r288:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp51a946bd98r289:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lp51a946bd98r290:FQ.R:=.le (.add (.k 352) (.k 1)) (.v 10)
private noncomputable def lp51a946bd98r291:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def lp51a946bd98r292:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lp51a946bd98r293:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def lp51a946bd98r294:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp51a946bd98r295:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp51a946bd98r296:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp51a946bd98r297:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lp51a946bd98r298:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lp51a946bd98r299:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lp51a946bd98r300:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp51a946bd98r301:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp51a946bd98r302:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp51a946bd98r303:FQ.R:=.le (.v 9) (.k 825)
private noncomputable def lp51a946bd98r304:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp51a946bd98r305:FQ.R:=.le (.add (.k 825) (.k 1)) (.v 9)
private noncomputable def lp51a946bd98r306:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp51a946bd98r307:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp51a946bd98r308:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp51a946bd98r309:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp51a946bd98r310:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp51a946bd98r311:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp51a946bd98r312:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp51a946bd98r313:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lp51a946bd98r314:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp51a946bd98r315:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp51a946bd98r316:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp51a946bd98r317:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lp51a946bd98r318:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp51a946bd98r319:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp51a946bd98r320:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp51a946bd98r321:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp51a946bd98r322:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp51a946bd98r323:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp51a946bd98c0:List FQ.C:=[⟨[lp51a946bd98r0,lp51a946bd98r1],[1,1]⟩,⟨[lp51a946bd98r1,lp51a946bd98r0],[1,1]⟩,⟨[lp51a946bd98r2,lp51a946bd98r3],[1,1]⟩]
private theorem lp51a946bd98k0:FQ.allOk 1 lp51a946bd98c0=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c1:List FQ.C:=[⟨[lp51a946bd98r4,lp51a946bd98r5,lp51a946bd98r6],[4,1,1]⟩,⟨[lp51a946bd98r4,lp51a946bd98r5,lp51a946bd98r7],[4,1,1]⟩,⟨[lp51a946bd98r4,lp51a946bd98r5,lp51a946bd98r8],[4,1,1]⟩,⟨[lp51a946bd98r1,lp51a946bd98r9,lp51a946bd98r10],[2,1,1]⟩,⟨[lp51a946bd98r11,lp51a946bd98r12,lp51a946bd98r13],[2,1,1]⟩]
private theorem lp51a946bd98k1:FQ.allOk 2 lp51a946bd98c1=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c2:List FQ.C:=[⟨[lp51a946bd98r14,lp51a946bd98r15],[1,1]⟩,⟨[lp51a946bd98r16,lp51a946bd98r17],[1,1]⟩,⟨[lp51a946bd98r18,lp51a946bd98r19],[1,1]⟩,⟨[lp51a946bd98r19,lp51a946bd98r18],[1,1]⟩,⟨[lp51a946bd98r20,lp51a946bd98r21,lp51a946bd98r22,lp51a946bd98r23],[3,1,1,2]⟩]
private theorem lp51a946bd98k2:FQ.allOk 3 lp51a946bd98c2=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c3:List FQ.C:=[⟨[lp51a946bd98r11,lp51a946bd98r24,lp51a946bd98r25,lp51a946bd98r26,lp51a946bd98r27,lp51a946bd98r28],[2,2,-1,1,1,4]⟩]
private theorem lp51a946bd98k3:FQ.allOk 5 lp51a946bd98c3=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c4:List FQ.C:=[⟨[lp51a946bd98r11,lp51a946bd98r29,lp51a946bd98r30,lp51a946bd98r31,lp51a946bd98r32],[4,4,4,1,4]⟩,⟨[lp51a946bd98r11,lp51a946bd98r33,lp51a946bd98r34,lp51a946bd98r35,lp51a946bd98r36,lp51a946bd98r37,lp51a946bd98r38],[3,2,3,4,1,1,6]⟩,⟨[lp51a946bd98r20,lp51a946bd98r39,lp51a946bd98r40,lp51a946bd98r35,lp51a946bd98r41,lp51a946bd98r42,lp51a946bd98r43],[5,3,3,4,1,6,3]⟩,⟨[lp51a946bd98r20,lp51a946bd98r39,lp51a946bd98r40,lp51a946bd98r44,lp51a946bd98r45,lp51a946bd98r46,lp51a946bd98r47],[5,3,3,3,4,1,6]⟩,⟨[lp51a946bd98r20,lp51a946bd98r39,lp51a946bd98r48,lp51a946bd98r49,lp51a946bd98r50,lp51a946bd98r51],[2,1,1,1,-3,1]⟩]
private theorem lp51a946bd98k4:FQ.allOk 6 lp51a946bd98c4=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c5:List FQ.C:=[⟨[lp51a946bd98r11,lp51a946bd98r52,lp51a946bd98r35,lp51a946bd98r53,lp51a946bd98r54,lp51a946bd98r55,lp51a946bd98r56,lp51a946bd98r57],[3,3,4,3,1,2,3,8]⟩]
private theorem lp51a946bd98k5:FQ.allOk 7 lp51a946bd98c5=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c6:List FQ.C:=[⟨[lp51a946bd98r11,lp51a946bd98r39,lp51a946bd98r40,lp51a946bd98r44,lp51a946bd98r58,lp51a946bd98r59,lp51a946bd98r60,lp51a946bd98r61,lp51a946bd98r62],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp51a946bd98r11,lp51a946bd98r39,lp51a946bd98r40,lp51a946bd98r44,lp51a946bd98r58,lp51a946bd98r59,lp51a946bd98r60,lp51a946bd98r63,lp51a946bd98r62],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp51a946bd98r11,lp51a946bd98r39,lp51a946bd98r40,lp51a946bd98r44,lp51a946bd98r58,lp51a946bd98r59,lp51a946bd98r60,lp51a946bd98r64,lp51a946bd98r62],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp51a946bd98r11,lp51a946bd98r33,lp51a946bd98r34,lp51a946bd98r65,lp51a946bd98r66,lp51a946bd98r67,lp51a946bd98r68,lp51a946bd98r69],[16,8,2,2,-2,1,1,6]⟩,⟨[lp51a946bd98r11,lp51a946bd98r33,lp51a946bd98r34,lp51a946bd98r44,lp51a946bd98r70,lp51a946bd98r71,lp51a946bd98r72,lp51a946bd98r73,lp51a946bd98r74],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp51a946bd98r11,lp51a946bd98r33,lp51a946bd98r34,lp51a946bd98r44,lp51a946bd98r70,lp51a946bd98r71,lp51a946bd98r72,lp51a946bd98r73,lp51a946bd98r75],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp51a946bd98r11,lp51a946bd98r33,lp51a946bd98r34,lp51a946bd98r44,lp51a946bd98r70,lp51a946bd98r71,lp51a946bd98r73,lp51a946bd98r76,lp51a946bd98r77],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lp51a946bd98r11,lp51a946bd98r33,lp51a946bd98r78,lp51a946bd98r79,lp51a946bd98r80,lp51a946bd98r81,lp51a946bd98r82,lp51a946bd98r83],[12,8,4,4,12,8,-3,12]⟩,⟨[lp51a946bd98r84,lp51a946bd98r85,lp51a946bd98r86,lp51a946bd98r87,lp51a946bd98r88,lp51a946bd98r89,lp51a946bd98r90,lp51a946bd98r91,lp51a946bd98r92],[3,3,1,10,1,5,3,28,98]⟩,⟨[lp51a946bd98r84,lp51a946bd98r85,lp51a946bd98r86,lp51a946bd98r87,lp51a946bd98r88,lp51a946bd98r89,lp51a946bd98r93,lp51a946bd98r94,lp51a946bd98r92],[5,5,11,54,-10,27,28,5,210]⟩]
private theorem lp51a946bd98k6:FQ.allOk 8 lp51a946bd98c6=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c7:List FQ.C:=[⟨[lp51a946bd98r20,lp51a946bd98r39,lp51a946bd98r40,lp51a946bd98r44,lp51a946bd98r95,lp51a946bd98r96,lp51a946bd98r97,lp51a946bd98r98,lp51a946bd98r99,lp51a946bd98r100],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp51a946bd98r11,lp51a946bd98r39,lp51a946bd98r34,lp51a946bd98r101,lp51a946bd98r71,lp51a946bd98r102,lp51a946bd98r103,lp51a946bd98r104,lp51a946bd98r105,lp51a946bd98r106],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp51a946bd98r20,lp51a946bd98r39,lp51a946bd98r34,lp51a946bd98r44,lp51a946bd98r45,lp51a946bd98r107,lp51a946bd98r108,lp51a946bd98r109,lp51a946bd98r110,lp51a946bd98r111],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp51a946bd98r11,lp51a946bd98r112,lp51a946bd98r113,lp51a946bd98r114,lp51a946bd98r115,lp51a946bd98r87,lp51a946bd98r116,lp51a946bd98r117,lp51a946bd98r118,lp51a946bd98r119],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lp51a946bd98r20,lp51a946bd98r39,lp51a946bd98r40,lp51a946bd98r120,lp51a946bd98r81,lp51a946bd98r121,lp51a946bd98r122,lp51a946bd98r123,lp51a946bd98r124,lp51a946bd98r125],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp51a946bd98k7:FQ.allOk 9 lp51a946bd98c7=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c8:List FQ.C:=[⟨[lp51a946bd98r20,lp51a946bd98r39,lp51a946bd98r126,lp51a946bd98r127,lp51a946bd98r128,lp51a946bd98r129,lp51a946bd98r130,lp51a946bd98r131,lp51a946bd98r132,lp51a946bd98r133,lp51a946bd98r134],[20,40,20,40,15,4,40,16,4,192,220]⟩]
private theorem lp51a946bd98k8:FQ.allOk 10 lp51a946bd98c8=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c9:List FQ.C:=[⟨[lp51a946bd98r11,lp51a946bd98r39,lp51a946bd98r135,lp51a946bd98r136,lp51a946bd98r137,lp51a946bd98r138,lp51a946bd98r139,lp51a946bd98r140,lp51a946bd98r141,lp51a946bd98r142,lp51a946bd98r143,lp51a946bd98r144],[21,6,21,55,180,140,-30,3,49,3,19,12]⟩,⟨[lp51a946bd98r11,lp51a946bd98r39,lp51a946bd98r135,lp51a946bd98r136,lp51a946bd98r137,lp51a946bd98r145,lp51a946bd98r138,lp51a946bd98r139,lp51a946bd98r140,lp51a946bd98r146,lp51a946bd98r147,lp51a946bd98r118],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lp51a946bd98k9:FQ.allOk 11 lp51a946bd98c9=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c10:List FQ.C:=[⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r150,lp51a946bd98r151,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r154,lp51a946bd98r155,lp51a946bd98r156,lp51a946bd98r157,lp51a946bd98r158,lp51a946bd98r159,lp51a946bd98r160],[18,102388214574,386228424094,197237134105,57474533193,71544995370,23148911178,34100221608,49626979052,71085362212,164576135438,74440513578,38037280572,53286325902,10322510202]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r150,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r154,lp51a946bd98r155,lp51a946bd98r156,lp51a946bd98r157,lp51a946bd98r158,lp51a946bd98r159,lp51a946bd98r161,lp51a946bd98r162],[18,102388214574,386228424094,197237134105,57474533193,23148911178,34100221608,49626979052,71085362212,164576135438,74440513578,38037280572,53286325902,71544995370,10322510202]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r151,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r167,lp51a946bd98r168,lp51a946bd98r157,lp51a946bd98r169,lp51a946bd98r170,lp51a946bd98r171],[1,5688234143,2113182254,20078604976,3815402150,3974721965,1286050621,4802441601,1894456756,19158177731,13092305425,27749532844,7500002000,2960351439,573472789]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r152,lp51a946bd98r166,lp51a946bd98r157,lp51a946bd98r161,lp51a946bd98r162,lp51a946bd98r175,lp51a946bd98r176],[3,17064702429,6339546762,8881054317,50723107725,20118723544,86145403127,19158177731,19158177731,3858151863,41624299266,12406752263,11924165895,1720418367,35940928998,90000024000]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r152,lp51a946bd98r157,lp51a946bd98r161,lp51a946bd98r162,lp51a946bd98r177,lp51a946bd98r178,lp51a946bd98r176],[3,17064702429,6339546762,8881054317,50723107725,20118723544,86145403127,19158177731,19158177731,3858151863,12406752263,11924165895,1720418367,5683370268,83248598532,90000024000]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r151,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r167,lp51a946bd98r168,lp51a946bd98r157,lp51a946bd98r179,lp51a946bd98r180],[1,5688234143,2113182254,2960351439,20078604976,3815402150,3974721965,1286050621,4802441601,1894456756,19158177731,13092305425,27749532844,7500002000,573472789]⟩]
private theorem lp51a946bd98k10:FQ.allOk 15 lp51a946bd98c10=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c11:List FQ.C:=[⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r184,lp51a946bd98r171,lp51a946bd98r185],[4,22752936572,8452729016,11841405756,362832168234,835728485784,18363128732,3918564146,15898887860,25721012420,4195517550,385284859964,-68349727415,5144202484,2293891156,12998982912]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r186,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r171,lp51a946bd98r187],[4,22752936572,8452729016,11841405756,131343056454,552797349164,177833405736,50216386502,15898887860,5144202484,5144202484,40204934938,138363140732,-27196107543,2293891156,7577827024]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r186,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r184,lp51a946bd98r161,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,216593610474,656992470744,119105246300,33166275698,3249745728,12722029508,26943737646,229297065020,-42351761591,1894456756,15898887860,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r188,lp51a946bd98r184,lp51a946bd98r171],[4,22752936572,8452729016,11841405756,225259599082,708988402392,145103212124,668818418,15898887860,25721012420,7445263278,255295030844,-46684755895,1083248576,1894456756,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r188,lp51a946bd98r184,lp51a946bd98r161,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,225259599082,708988402392,145103212124,668818418,25721012420,7445263278,255295030844,-46684755895,1083248576,1894456756,15898887860,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r183,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r190,lp51a946bd98r171],[6,34129404858,12679093524,17762108634,308924404188,224205693442,89334159804,23848331790,230693622276,83248598532,65693326340,-118401351509,2572101242,71881857996,269275140906,3440836734]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r183,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r190,lp51a946bd98r161,lp51a946bd98r162],[6,34129404858,12679093524,17762108634,308924404188,224205693442,89334159804,230693622276,83248598532,65693326340,-118401351509,2572101242,71881857996,269275140906,23848331790,3440836734]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r191,lp51a946bd98r192,lp51a946bd98r171,lp51a946bd98r193],[4,22752936572,8452729016,11841405756,75347094026,190953183796,233710570428,15898887860,55499065688,114855809516,-42628714995,47921238664,58051487964,2572101242,2293891156,141823988348]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r194],[4,22752936572,8452729016,11841405756,307194625844,564983124000,141823988348,8114081696,15898887860,25721012420,55499065688,230958785444,-42628714995,47921238664,2293891156,2572101242]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r195],[4,22752936572,8452729016,11841405756,140366465152,153446925280,110998131376,15898887860,77163037260,55499065688,90381963508,25190686084,-42628714995,47921238664,2293891156,2572101242]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r191,lp51a946bd98r171,lp51a946bd98r196],[4,22752936572,8452729016,11841405756,230031588584,462099074320,141823988348,20974587906,15898887860,55499065688,153795748184,-42628714995,47921238664,38581518630,2293891156,2572101242]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r197],[12,68258809716,25358187048,35524217268,484326666392,1231971148440,425471965044,178668319608,47696663580,51442024840,166497197064,384224207292,-127886144985,143763715992,6881673468,1286050621]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r198],[24,136517619432,50716374096,71048434536,1071537382464,2669710396240,850943930088,357336639216,95393327160,51442024840,332994394128,871332464264,-255772289970,287527431984,13763346936,1286050621]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r192,lp51a946bd98r161,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,333274058302,564983124000,8114081696,25721012420,55499065688,141823988348,230958785444,-42628714995,47921238664,2572101242,15898887860,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r199,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r200,lp51a946bd98r171,lp51a946bd98r193],[4,22752936572,8452729016,11841405756,76283888020,264225102738,15898887860,1099103158,55499065688,13218926248,25190686084,-42628714995,47921238664,2572101242,2293891156,77163037260]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r194],[4,22752936572,8452729016,11841405756,449018614192,564983124000,8114081696,15898887860,25721012420,55499065688,141823988348,230958785444,-42628714995,47921238664,2293891156,2572101242]⟩]
private theorem lp51a946bd98k11:FQ.allOk 16 lp51a946bd98c11=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c12:List FQ.C:=[⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r201,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r195],[4,22752936572,8452729016,11841405756,24793815560,103065553112,90381963508,110998131376,15898887860,77163037260,55499065688,25190686084,-42628714995,47921238664,2293891156,2572101242]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r201,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r200,lp51a946bd98r171,lp51a946bd98r196],[4,22752936572,8452729016,11841405756,18363562455,128786565532,116102975928,85277118956,15898887860,55499065688,128074735764,-42628714995,47921238664,1286050621,2293891156,1286050621]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r200,lp51a946bd98r161,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,153446925280,76063934102,110998131376,77163037260,55499065688,14318029406,25190686084,-42628714995,47921238664,2572101242,15898887860,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r191,lp51a946bd98r202,lp51a946bd98r171],[4,22752936572,8452729016,11841405756,114287032694,462099074320,141823988348,20974587906,15898887860,55499065688,153795748184,-42628714995,47921238664,38581518630,2572101242,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r191,lp51a946bd98r202,lp51a946bd98r161,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,114287032694,462099074320,141823988348,20974587906,55499065688,153795748184,-42628714995,47921238664,38581518630,2572101242,15898887860,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r171,lp51a946bd98r204,lp51a946bd98r193],[40,227529365720,84527290160,118414057560,677322379925,1038759518500,2917620583920,158988878600,554990656880,568043215520,-426287149950,479212386640,14512871991,22938911560,11208140429,1273111163570]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r171,lp51a946bd98r196],[44,250282302292,92980019176,130255463316,3588851604062,4851600705740,655117171896,174887766460,610489722568,1482900834568,1614590192764,-468915864945,527133625304,7716303726,25232802716,20576809936]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r197],[12,68258809716,25358187048,35524217268,909798631436,1231971148440,178668319608,47696663580,51442024840,166497197064,425471965044,384224207292,-127886144985,143763715992,6881673468,1286050621]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r198],[24,136517619432,50716374096,71048434536,1922481312552,2669710396240,357336639216,95393327160,51442024840,332994394128,850943930088,871332464264,-255772289970,287527431984,13763346936,1286050621]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r171,lp51a946bd98r205,lp51a946bd98r193],[40,227529365720,84527290160,118414057560,4833954185,366271092760,3141783392500,158988878600,554990656880,119717598360,-426287149950,479212386640,14512871991,22938911560,11208140429,1273111163570]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r171,lp51a946bd98r206],[4,22752936572,8452729016,11841405756,152868551324,410657049480,141823988348,59556106536,15898887860,25721012420,55499065688,128074735764,-42628714995,47921238664,2293891156,2572101242]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r171,lp51a946bd98r196],[44,250282302292,92980019176,130255463316,2105950769494,4851600705740,1482900834568,655117171896,174887766460,610489722568,1614590192764,-468915864945,527133625304,7716303726,25232802716,20576809936]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r171,lp51a946bd98r207],[44,250282302292,92980019176,130255463316,2105950769494,4851600705740,1482900834568,655117171896,174887766460,610489722568,1614590192764,-468915864945,527133625304,7716303726,25232802716,20576809936]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r199,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r171,lp51a946bd98r208,lp51a946bd98r193],[500,2844117071500,1056591127000,1480175719500,3681737425180,39080533673910,1987360982500,79677328050,6937383211000,1048144362340,-5328589374375,5990154833000,187014970102,286736394500,22416280858,15857848842480]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r171,lp51a946bd98r209,lp51a946bd98r193],[520,2957881754360,1098854772080,1539382748280,230963510840,4761524205880,40619021293920,2066855421800,7214878539440,1556328778680,-5541732949350,6229761026320,199875476312,298205850280,11208140429,16438363722120]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r183,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r161,lp51a946bd98r162],[300,1706470242900,633954676200,888105431700,11407093095810,7395553509265,4466707990200,10188305409270,4162429926600,3060270366245,-3002920215635,38846681798,3594092899800,134637570453,1192416589500,172041836700]⟩]
private theorem lp51a946bd98k12:FQ.allOk 16 lp51a946bd98c12=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c13:List FQ.C:=[⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r171,lp51a946bd98r204,lp51a946bd98r193],[20,113764682860,42263645080,59207028780,133062170090,374251039340,1652315251840,79494439300,277495328440,187269127820,-213143574975,239606193320,9675247994,11469455780,3185258216,709119941740]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r171,lp51a946bd98r196],[20,113764682860,42263645080,59207028780,1685661050825,2310495371600,297780532680,79494439300,277495328440,709119941740,768978740920,-213143574975,239606193320,3858151863,11469455780,9002354347]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r199,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r171,lp51a946bd98r205,lp51a946bd98r193],[20,113764682860,42263645080,59207028780,183135546380,1657967093290,79494439300,58053322870,277495328440,59858799180,-213143574975,239606193320,9675247994,11469455780,3185258216,709119941740]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r171,lp51a946bd98r196],[20,113764682860,42263645080,59207028780,976541109085,2310495371600,709119941740,297780532680,79494439300,277495328440,768978740920,-213143574975,239606193320,3858151863,11469455780,9002354347]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r171,lp51a946bd98r207],[20,113764682860,42263645080,59207028780,976541109085,2310495371600,709119941740,297780532680,79494439300,277495328440,768978740920,-213143574975,239606193320,3858151863,11469455780,9002354347]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r199,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r171,lp51a946bd98r208,lp51a946bd98r193],[380,2161528974340,803009256520,1124933546820,3097344395300,31421743317110,1510394346700,1182644589930,5272411240360,946201691460,-4049727924525,4552517673080,187014970102,217919659820,9555774648,13473278893060]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r199,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r183,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r171,lp51a946bd98r209,lp51a946bd98r193],[100,568823414300,211318225400,296035143900,915677731900,8297798611990,397472196500,282303468810,1387476642200,299293995900,-1065717874875,1198030966600,49968869078,57347278900,1194471831,3545599708700]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r183,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r161,lp51a946bd98r162],[80,455058731440,169054580320,236828115120,3221408252820,2166624093125,1191122130720,3075914963680,1109981313760,801112367615,-830698184270,4375223126,958424773280,44879190151,317977757200,45877823120]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r186,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r211,lp51a946bd98r184,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,216593610474,656992470744,119105246300,33166275698,15898887860,3249745728,12722029508,26943737646,229297065020,-42351761591,1894456756,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r211,lp51a946bd98r188,lp51a946bd98r184,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,225259599082,708988402392,145103212124,668818418,15898887860,25721012420,7445263278,255295030844,-46684755895,1083248576,1894456756,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r211,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r190,lp51a946bd98r162],[6,34129404858,12679093524,17762108634,308924404188,224205693442,89334159804,23848331790,230693622276,83248598532,65693326340,-118401351509,2572101242,71881857996,269275140906,3440836734]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r211,lp51a946bd98r175,lp51a946bd98r192,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,333274058302,564983124000,8114081696,15898887860,25721012420,55499065688,141823988348,230958785444,-42628714995,47921238664,2572101242,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r211,lp51a946bd98r175,lp51a946bd98r200,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,153446925280,76063934102,110998131376,15898887860,77163037260,55499065688,14318029406,25190686084,-42628714995,47921238664,2572101242,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r211,lp51a946bd98r175,lp51a946bd98r191,lp51a946bd98r202,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,114287032694,462099074320,141823988348,20974587906,15898887860,55499065688,153795748184,-42628714995,47921238664,38581518630,2572101242,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r211,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r162],[300,1706470242900,633954676200,888105431700,11407093095810,7395553509265,4466707990200,1192416589500,10188305409270,4162429926600,3060270366245,-3002920215635,38846681798,3594092899800,134637570453,172041836700]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r211,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r162],[80,455058731440,169054580320,236828115120,3221408252820,2166624093125,1191122130720,317977757200,3075914963680,1109981313760,801112367615,-830698184270,4375223126,958424773280,44879190151,45877823120]⟩]
private theorem lp51a946bd98k13:FQ.allOk 16 lp51a946bd98c13=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c14:List FQ.C:=[⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r186,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r212,lp51a946bd98r184,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,216593610474,656992470744,119105246300,33166275698,15898887860,3249745728,12722029508,26943737646,229297065020,42351761591,1894456756,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r181,lp51a946bd98r156,lp51a946bd98r182,lp51a946bd98r212,lp51a946bd98r188,lp51a946bd98r184,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,225259599082,708988402392,145103212124,668818418,15898887860,25721012420,7445263278,255295030844,46684755895,1083248576,1894456756,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r212,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r190,lp51a946bd98r162],[6,34129404858,12679093524,17762108634,308924404188,224205693442,89334159804,23848331790,230693622276,83248598532,65693326340,118401351509,2572101242,71881857996,269275140906,3440836734]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r212,lp51a946bd98r175,lp51a946bd98r192,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,333274058302,564983124000,8114081696,15898887860,25721012420,55499065688,141823988348,230958785444,42628714995,47921238664,2572101242,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r182,lp51a946bd98r212,lp51a946bd98r175,lp51a946bd98r200,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,153446925280,76063934102,110998131376,15898887860,77163037260,55499065688,14318029406,25190686084,42628714995,47921238664,2572101242,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r166,lp51a946bd98r182,lp51a946bd98r212,lp51a946bd98r175,lp51a946bd98r191,lp51a946bd98r202,lp51a946bd98r162],[4,22752936572,8452729016,11841405756,114287032694,462099074320,141823988348,20974587906,15898887860,55499065688,153795748184,42628714995,47921238664,38581518630,2572101242,2293891156]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r212,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r203,lp51a946bd98r162],[300,1706470242900,633954676200,888105431700,11407093095810,7395553509265,4466707990200,1192416589500,10188305409270,4162429926600,3060270366245,3002920215635,38846681798,3594092899800,134637570453,172041836700]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r95,lp51a946bd98r151,lp51a946bd98r189,lp51a946bd98r166,lp51a946bd98r168,lp51a946bd98r212,lp51a946bd98r188,lp51a946bd98r175,lp51a946bd98r210,lp51a946bd98r162],[80,455058731440,169054580320,236828115120,3221408252820,2166624093125,1191122130720,317977757200,3075914963680,1109981313760,801112367615,830698184270,4375223126,958424773280,44879190151,45877823120]⟩,⟨[lp51a946bd98r148,lp51a946bd98r149,lp51a946bd98r163,lp51a946bd98r172,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r152,lp51a946bd98r167,lp51a946bd98r168,lp51a946bd98r157,lp51a946bd98r169,lp51a946bd98r161,lp51a946bd98r162,lp51a946bd98r184,lp51a946bd98r213,lp51a946bd98r214],[1,5688234143,2113182254,2960351439,16289691464,2394559583,812436432,47575029071,10724234480,18277249064,7500002000,3974721965,573472789,473614189,24561638117,2368070945]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r167,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r219,lp51a946bd98r220],[1,2113182254,2960351439,31330980756,2250483156,2250475156,2250475156,3974721965,1286050621,11553867069,1894456756,12406752263,5688234143,39752380978,16907699575,30000008000,573472789]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r219,lp51a946bd98r160,lp51a946bd98r221],[12,25358187048,624106814332,76632806924,76632710924,76632710924,47696663580,15432607452,287527431984,22733481072,68258809716,576282589840,202892394900,-12406752263,409627105052,35524217268,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r219,lp51a946bd98r222,lp51a946bd98r223,lp51a946bd98r221],[12,25358187048,35524217268,624106814332,76632806924,76632710924,76632710924,47696663580,15432607452,287527431984,22733481072,202892394900,-12406752263,409627105052,576282589840,-68258809716,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r219,lp51a946bd98r224,lp51a946bd98r225,lp51a946bd98r221],[12,25358187048,35524217268,624106814332,76632806924,76632710924,76632710924,47696663580,15432607452,287527431984,22733481072,202892394900,-12406752263,409627105052,-553529653268,22752936572,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r219,lp51a946bd98r226,lp51a946bd98r227,lp51a946bd98r221],[12,25358187048,35524217268,624106814332,76632806924,76632710924,76632710924,47696663580,15432607452,287527431984,22733481072,202892394900,-12406752263,409627105052,508023780124,68258809716,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r228,lp51a946bd98r229,lp51a946bd98r159,lp51a946bd98r221],[12,35524217268,202892394900,130101903228,344581612508,76632710924,76632710924,47696663580,15432607452,287527431984,22733481072,68258809716,166655484788,409627105052,12406752263,25358187048,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r231,lp51a946bd98r232,lp51a946bd98r233,lp51a946bd98r234,lp51a946bd98r235,lp51a946bd98r236],[2,11376468286,468942436735,74657235419,74657235419,7949443930,2572101242,47921238664,3788913512,163971700257,-70156285107,51871738330,4226364508,5920702878,1146945578,130156301107,185655350795]⟩]
private theorem lp51a946bd98k14:FQ.allOk 16 lp51a946bd98c14=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c15:List FQ.C:=[⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r166,lp51a946bd98r230,lp51a946bd98r231,lp51a946bd98r232,lp51a946bd98r233,lp51a946bd98r234,lp51a946bd98r235,lp51a946bd98r237,lp51a946bd98r175],[1,5688234143,44657232419,30000003000,3170897401,3974721965,1286050621,13874766422,2250475156,25935869165,2113182254,2960351439,573472789,27749532844,19158177731,11980309666]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r230,lp51a946bd98r231,lp51a946bd98r232,lp51a946bd98r233,lp51a946bd98r234,lp51a946bd98r235,lp51a946bd98r237,lp51a946bd98r238],[1,5688234143,44657232419,30000003000,3170897401,3974721965,1286050621,23960619332,2250475156,25935869165,2113182254,2960351439,573472789,27749532844,19158177731,1894456756]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r150,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r154,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r231,lp51a946bd98r239,lp51a946bd98r240,lp51a946bd98r241],[6,34129404858,83248550532,37223031324,102406776263,19158177731,23848331790,7716303726,11366740536,83248598532,18197646918,-24813504526,155615214990,12679093524,17762108634,3440836734]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r231,lp51a946bd98r242,lp51a946bd98r243,lp51a946bd98r244,lp51a946bd98r178,lp51a946bd98r245],[12,68258809716,25358187048,35524217268,130101903228,344581612508,76632710924,76632710924,47696663580,15432607452,22733481072,311230429980,-12406752263,6881673468,612519499952,332994394128,202892394900]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r231,lp51a946bd98r242,lp51a946bd98r243,lp51a946bd98r178,lp51a946bd98r246],[12,68258809716,25358187048,35524217268,612519499952,130101903228,344581612508,76632710924,76632710924,47696663580,15432607452,22733481072,311230429980,-12406752263,6881673468,332994394128,409627105052]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r231,lp51a946bd98r247,lp51a946bd98r160,lp51a946bd98r248,lp51a946bd98r249,lp51a946bd98r178,lp51a946bd98r238],[12,68258809716,25358187048,612519499952,130101903228,344581612508,76632710924,76632710924,47696663580,15432607452,311230429980,-12406752263,35524217268,6881673468,409627105052,287527431984,22733481072]⟩]
private theorem lp51a946bd98k15:FQ.allOk 16 lp51a946bd98c15=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c16:List FQ.C:=[⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r252,lp51a946bd98r253,lp51a946bd98r220],[60,126790935240,177621086340,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,341294048580,1242904528992,578371799016,142779791211,1228881315156,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r253,lp51a946bd98r160,lp51a946bd98r221],[60,126790935240,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,341294048580,1242904528992,578371799016,142779791211,1228881315156,177621086340,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r253,lp51a946bd98r222,lp51a946bd98r223,lp51a946bd98r221],[60,126790935240,177621086340,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,578371799016,142779791211,1228881315156,1242904528992,-341294048580,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r253,lp51a946bd98r224,lp51a946bd98r225,lp51a946bd98r221],[60,126790935240,177621086340,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,578371799016,142779791211,1228881315156,-1129139846132,113764682860,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r183,lp51a946bd98r253,lp51a946bd98r226,lp51a946bd98r227,lp51a946bd98r221],[60,126790935240,177621086340,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,578371799016,142779791211,1228881315156,901610480412,341294048580,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r251,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r228,lp51a946bd98r255,lp51a946bd98r212,lp51a946bd98r221],[4,8452729016,11841405756,33304735780,57298057092,15898887860,5144202484,80409869876,7577827024,5144202484,22752936572,9430781352,39470265004,90421321440,138363140732,27196107543,2293891156]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r251,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r228,lp51a946bd98r255,lp51a946bd98r256,lp51a946bd98r221],[4,8452729016,11841405756,33304735780,57298057092,15898887860,5144202484,80409869876,7577827024,5144202484,22752936572,9430781352,39470265004,90421321440,138363140732,27196107543,2293891156]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r251,lp51a946bd98r217,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r228,lp51a946bd98r255,lp51a946bd98r257,lp51a946bd98r221],[4,8452729016,11841405756,33304735780,57298057092,15898887860,5144202484,80409869876,7577827024,5144202484,22752936572,9430781352,39470265004,90421321440,138363140732,27196107543,2293891156]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r159,lp51a946bd98r258,lp51a946bd98r259,lp51a946bd98r260,lp51a946bd98r248],[6,34129404858,312053407166,38316403462,38316355462,38316355462,23848331790,7716303726,143763715992,11366740536,254011890062,101446197450,-24813504526,12679093524,17762108634,102406776263,102406776263,3440836734]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r232,lp51a946bd98r160,lp51a946bd98r259,lp51a946bd98r261,lp51a946bd98r243],[6,34129404858,312053407166,38316403462,38316355462,38316355462,23848331790,7716303726,143763715992,11366740536,254011890062,101446197450,-24813504526,12679093524,17762108634,102406776263,102406776263,3440836734]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r231,lp51a946bd98r232,lp51a946bd98r233,lp51a946bd98r259,lp51a946bd98r262,lp51a946bd98r234,lp51a946bd98r263,lp51a946bd98r264,lp51a946bd98r175],[4,22752936572,41998048442,15898887860,5144202484,55499065688,29314458838,9001900624,103743476660,8452729016,11841405756,74657235419,74657235419,2293891156,76632710924,38316339462,47921238664]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r165,lp51a946bd98r251,lp51a946bd98r230,lp51a946bd98r231,lp51a946bd98r232,lp51a946bd98r233,lp51a946bd98r234,lp51a946bd98r235,lp51a946bd98r237,lp51a946bd98r265,lp51a946bd98r266],[1,5688234143,25366473104,30000003000,9601150506,3974721965,38107176163,6430253105,27971487576,25935869165,2113182254,2960351439,573472789,2028520424,96321214991,1286050621,21254454422]⟩,⟨[lp51a946bd98r215,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r166,lp51a946bd98r217,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r267,lp51a946bd98r268,lp51a946bd98r222,lp51a946bd98r269,lp51a946bd98r259,lp51a946bd98r262],[6,312053407166,38316403462,38316355462,38316355462,23848331790,7716303726,143763715992,11366740536,34129404858,101446197450,-24813504526,12679093524,17762108634,27805692372,3440836734,102406776263,65083900637]⟩,⟨[lp51a946bd98r215,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r150,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r154,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r268,lp51a946bd98r222,lp51a946bd98r269,lp51a946bd98r270,lp51a946bd98r271,lp51a946bd98r223],[6,83248550532,37223031324,102406776263,19158177731,23848331790,7716303726,11366740536,83248598532,18197646918,-24813504526,17762108634,27805692372,3440836734,12679093524,24643782102,-34129404858]⟩,⟨[lp51a946bd98r215,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r150,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r154,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r268,lp51a946bd98r269,lp51a946bd98r270,lp51a946bd98r271,lp51a946bd98r224,lp51a946bd98r225],[6,83248550532,37223031324,102406776263,19158177731,23848331790,7716303726,11366740536,83248598532,18197646918,-24813504526,17762108634,3440836734,12679093524,24643782102,-16429224086,11376468286]⟩,⟨[lp51a946bd98r215,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r95,lp51a946bd98r150,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r154,lp51a946bd98r217,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r268,lp51a946bd98r269,lp51a946bd98r259,lp51a946bd98r270,lp51a946bd98r227],[6,33960986328,86510595528,53119212059,19158177731,23848331790,7716303726,11366740536,83248598532,6323712486,67485211122,-24813504526,17762108634,3440836734,24643782102,12679093524,27805692372]⟩]
private theorem lp51a946bd98k16:FQ.allOk 17 lp51a946bd98c16=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c17:List FQ.C:=[⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r272,lp51a946bd98r273,lp51a946bd98r211,lp51a946bd98r159,lp51a946bd98r221],[12,68258809716,35524217268,1102464536288,149314470838,187630810300,187630810300,47696663580,15432607452,22733481072,110998131376,209394774448,202892394900,72681695914,-260312602214,43092297425,25358187048,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r242,lp51a946bd98r243,lp51a946bd98r177,lp51a946bd98r274],[20,113764682860,42263645080,59207028780,145363391828,1313262760588,264263553224,264263553224,79494439300,25721012420,554990656880,300536826804,192790599672,-409627105052,47593263737,11469455780,37889135120,409627105052]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r275,lp51a946bd98r159,lp51a946bd98r258,lp51a946bd98r234],[60,341294048580,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,901610480412,578371799016,-1228881315156,142779791211,126790935240,177621086340,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r166,lp51a946bd98r251,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r247,lp51a946bd98r160,lp51a946bd98r248,lp51a946bd98r276,lp51a946bd98r277],[6,34129404858,12679093524,168392820520,35327359868,23848331790,7716303726,11366740536,47921238664,10881982074,101446197450,-83248598532,24187862367,17762108634,3440836734,198197664918,281446215450]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r247,lp51a946bd98r160,lp51a946bd98r248,lp51a946bd98r249,lp51a946bd98r178,lp51a946bd98r278],[4,22752936572,8452729016,331894351524,120000012000,12683589604,15898887860,5144202484,7577827024,76632710924,257008898508,-16907702575,11841405756,2293891156,264263553224,110998131376,76632710924]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r247,lp51a946bd98r160,lp51a946bd98r248,lp51a946bd98r178,lp51a946bd98r279],[20,113764682860,42263645080,145363391828,1313262760588,264263553224,264263553224,79494439300,25721012420,37889135120,300536826804,192790599672,-409627105052,47593263737,59207028780,11469455780,554990656880,409627105052]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r280,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r153,lp51a946bd98r254,lp51a946bd98r161,lp51a946bd98r273,lp51a946bd98r247,lp51a946bd98r160,lp51a946bd98r248,lp51a946bd98r178,lp51a946bd98r281],[4,22752936572,8452729016,797921234160,1088578239640,172689203252,334638391064,334638391064,15898887860,7577827024,5144202484,756664353316,-430203914988,140123087989,11841405756,2293891156,110998131376,435348117472]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r247,lp51a946bd98r160,lp51a946bd98r248,lp51a946bd98r177,lp51a946bd98r274],[20,113764682860,42263645080,145363391828,1313262760588,264263553224,264263553224,79494439300,25721012420,554990656880,300536826804,192790599672,-409627105052,47593263737,59207028780,11469455780,37889135120,409627105052]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r158,lp51a946bd98r251,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r285,lp51a946bd98r286,lp51a946bd98r143],[4,22752936572,11841405756,62361754156,21160140432,15898887860,28518024120,129360623888,385284859964,356870701036,-68349727415,8452729016,5144202484,2293891156,222712434608,12998982912,225232492904]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r143,lp51a946bd98r178,lp51a946bd98r287,lp51a946bd98r277],[4,22752936572,11841405756,93036417412,15898887860,3249745728,80352827808,12722029508,129187535676,11791997287,8452729016,1894456756,2293891156,85554072360,92053563816,216575035512,190544646528]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r221,lp51a946bd98r285,lp51a946bd98r288,lp51a946bd98r143,lp51a946bd98r178,lp51a946bd98r1],[12,68258809716,35524217268,38050768812,47696663580,15432607452,133218938248,415089422196,608533521380,-81588322629,25358187048,6881673468,351543940600,22733481072,653673119824,287527431984,518067609756]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r221,lp51a946bd98r288,lp51a946bd98r143,lp51a946bd98r178,lp51a946bd98r289,lp51a946bd98r277],[12,68258809716,35524217268,317575874636,47696663580,279525105824,76632710924,229898132772,464495851828,-50723107725,25358187048,6881673468,22733481072,332994394128,287527431984,15432607452,409627009052]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r221,lp51a946bd98r285,lp51a946bd98r143,lp51a946bd98r178,lp51a946bd98r290,lp51a946bd98r1],[12,68258809716,35524217268,38050768812,47696663580,15432607452,133218938248,415089422196,608533521380,-81588322629,25358187048,6881673468,351543940600,653673119824,332994394128,22733481072,518067609756]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r221,lp51a946bd98r291,lp51a946bd98r143,lp51a946bd98r178,lp51a946bd98r290,lp51a946bd98r277],[12,68258809716,35524217268,317575874636,47696663580,279525105824,76632710924,229898132772,464495851828,-50723107725,25358187048,6881673468,15432607452,332994394128,332994394128,22733481072,409627009052]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r178,lp51a946bd98r292,lp51a946bd98r293,lp51a946bd98r294],[406,2309423062058,1201902684234,13785065539588,1613737117790,1939802266482,12497681194782,5633155167332,21796273215654,4453289603833,857951995124,738670580170,232829952334,3879604532964,2156336294526,2185532877744,69742926999438]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r295,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r296,lp51a946bd98r178,lp51a946bd98r297],[2,11376468286,5920702878,296369284052,7949443930,1624872864,290027489250,6361014754,69024679722,340692486726,-80384851009,4226364508,947228378,1146945578,111801715902,46026781908,236835880854]⟩]
private theorem lp51a946bd98k17:FQ.allOk 17 lp51a946bd98c17=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c18:List FQ.C:=[⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r296,lp51a946bd98r178,lp51a946bd98r292,lp51a946bd98r294],[64,364046985152,189462492096,2719398476908,254382205760,190045291092,2516461043244,341601831572,2343099289704,292208976175,135243664256,30311308096,36702258496,1092766438872,1472857021056,138049359444,4983743522076]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r295,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r296,lp51a946bd98r178,lp51a946bd98r298,lp51a946bd98r297],[2,11376468286,5920702878,375988054388,7949443930,369646259586,4736141890,95022645546,441434604294,-114100962937,4226364508,947228378,1146945578,141049427454,46026781908,1624872864,384699311478]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r296,lp51a946bd98r178,lp51a946bd98r294],[4,22752936572,11841405756,165906900168,110191818720,12683589604,15898887860,3249745728,12722029508,129187535676,11791997287,8452729016,1894456756,2293891156,85554072360,92053563816,216575035512]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r165,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r295,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r297,lp51a946bd98r299],[4,22752936572,11841405756,220066181764,15898887860,3249745728,92053563816,207382592160,12722029508,63514882176,383247064380,-67601605433,8452729016,1894456756,2293891156,100999375368,149068954536]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r165,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r284,lp51a946bd98r221,lp51a946bd98r274,lp51a946bd98r294],[1,5688234143,2960351439,20088206952,27547954680,3170897401,3974721965,812436432,23013390954,-7513751668,10908365829,5621564083,2113182254,473614189,573472789,10694259045,64838017923]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r175,lp51a946bd98r300,lp51a946bd98r221,lp51a946bd98r143,lp51a946bd98r285,lp51a946bd98r301,lp51a946bd98r297],[1,5688234143,2960351439,18170898901,3974721965,13874766422,15000001500,55935872165,-6937381961,2113182254,11980309666,15000001500,573472789,89657236919,46907702575,1286050621,10841825269]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r231,lp51a946bd98r159,lp51a946bd98r175,lp51a946bd98r302,lp51a946bd98r283,lp51a946bd98r221,lp51a946bd98r143,lp51a946bd98r303,lp51a946bd98r285,lp51a946bd98r294],[7,39817639001,20722460073,22196281807,50000005000,27823053755,97123364954,181551084155,14792275778,83862167662,5000000500,3938331523,4014309523,112600606933,997646653,118353897025,334107264117]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r175,lp51a946bd98r304,lp51a946bd98r302,lp51a946bd98r221,lp51a946bd98r296],[4,22752936572,11841405756,127186904836,11971759836,12683589604,15898887860,55499065688,102618886512,308981249684,-42628714995,8452729016,47921238664,76897874092,2572101242,2293891156,136453980628]⟩,⟨[lp51a946bd98r215,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r217,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r175,lp51a946bd98r300,lp51a946bd98r302,lp51a946bd98r221,lp51a946bd98r143,lp51a946bd98r305,lp51a946bd98r285],[72,213145303608,1080626390223,286179981480,998983182384,409552858296,960740030041,3379309781666,-412756899040,152149122288,862582295952,852321777351,10841825269,41290040808,5555449560841,70911994174,2921997924102]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r11,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r175,lp51a946bd98r304,lp51a946bd98r221,lp51a946bd98r305,lp51a946bd98r296],[4,22752936572,11841405756,178628929676,120000012000,12683589604,15898887860,55499065688,38316355462,180376187584,-16907702575,8452729016,47921238664,38316355462,2293891156,5144202484,149314486838]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r250,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r175,lp51a946bd98r306,lp51a946bd98r307,lp51a946bd98r221,lp51a946bd98r92,lp51a946bd98r1],[36,204776429148,106572651804,36513367632,143089990740,499491591192,782210516136,2078629068996,1962107363388,-383658434955,76074561144,431291147976,154977084572,23148911178,20645020404,503803001696,1002975093620]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r283,lp51a946bd98r159,lp51a946bd98r175,lp51a946bd98r308,lp51a946bd98r309,lp51a946bd98r221],[4,22752936572,11841405756,25809390288,479387890384,15898887860,55499065688,466704300780,159558686872,444840966500,355190662172,-68349727415,8452729016,47921238664,59556106536,5144202484,2293891156]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r310,lp51a946bd98r231,lp51a946bd98r257,lp51a946bd98r284,lp51a946bd98r221],[4,22752936572,8452729016,11841405756,17643265400,277175968204,15898887860,3249745728,30684521272,137067738064,74358175656,205112035204,24185029816,216534844444,42351761591,1894456756,2293891156]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r310,lp51a946bd98r231,lp51a946bd98r257,lp51a946bd98r175,lp51a946bd98r300,lp51a946bd98r302,lp51a946bd98r221],[12,68258809716,25358187048,35524217268,1649394220528,34100286848,47696663580,166497197064,391371678196,171402678908,272907961256,654035787796,127886144985,143763715992,94239641648,7716303726,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r280,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r310,lp51a946bd98r231,lp51a946bd98r257,lp51a946bd98r175,lp51a946bd98r306,lp51a946bd98r307,lp51a946bd98r221],[12,68258809716,25358187048,35524217268,418187882912,47696663580,166497197064,154428205252,248565716168,668534111244,24342245088,654035787796,127886144985,143763715992,135521879896,7716303726,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r257,lp51a946bd98r175,lp51a946bd98r308,lp51a946bd98r309,lp51a946bd98r221],[4,22752936572,8452729016,11841405756,25809390288,479387890384,15898887860,55499065688,466704300780,159558686872,444840966500,355190662172,68349727415,47921238664,59556106536,5144202484,2293891156]⟩]
private theorem lp51a946bd98k18:FQ.allOk 17 lp51a946bd98c18=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c19:List FQ.C:=[⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r254,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r310,lp51a946bd98r231,lp51a946bd98r311,lp51a946bd98r284,lp51a946bd98r221],[4,22752936572,8452729016,11841405756,17643265400,277175968204,15898887860,3249745728,30684521272,137067738064,74358175656,205112035204,24185029816,216534844444,42351761591,1894456756,2293891156]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r34,lp51a946bd98r164,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r273,lp51a946bd98r310,lp51a946bd98r231,lp51a946bd98r311,lp51a946bd98r175,lp51a946bd98r300,lp51a946bd98r302,lp51a946bd98r221],[12,68258809716,25358187048,35524217268,1649394220528,34100286848,47696663580,166497197064,391371678196,171402678908,272907961256,654035787796,127886144985,143763715992,94239641648,7716303726,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r280,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r310,lp51a946bd98r231,lp51a946bd98r311,lp51a946bd98r175,lp51a946bd98r306,lp51a946bd98r307,lp51a946bd98r221],[12,68258809716,25358187048,35524217268,418187882912,47696663580,166497197064,154428205252,248565716168,668534111244,24342245088,654035787796,127886144985,143763715992,135521879896,7716303726,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r166,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r231,lp51a946bd98r311,lp51a946bd98r175,lp51a946bd98r308,lp51a946bd98r309,lp51a946bd98r221],[4,22752936572,8452729016,11841405756,25809390288,479387890384,15898887860,55499065688,466704300780,159558686872,444840966500,355190662172,68349727415,47921238664,59556106536,5144202484,2293891156]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r312,lp51a946bd98r223,lp51a946bd98r313],[12,25358187048,35524217268,163367257076,641952163549,106222173413,101446215450,101446215450,47696663580,15432607452,22733481072,110998131376,87118401561,47593263737,-74440513578,-96282461840,-68258809716,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r224,lp51a946bd98r225,lp51a946bd98r313],[12,25358187048,35524217268,163367257076,641952163549,106222173413,101446215450,101446215450,47696663580,15432607452,22733481072,110998131376,87118401561,47593263737,-74440513578,-73529525268,22752936572,6881673468]⟩,⟨[lp51a946bd98r215,lp51a946bd98r170,lp51a946bd98r216,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r218,lp51a946bd98r282,lp51a946bd98r273,lp51a946bd98r226,lp51a946bd98r227,lp51a946bd98r313],[12,25358187048,35524217268,163367257076,641952163549,106222173413,101446215450,101446215450,47696663580,15432607452,22733481072,110998131376,87118401561,47593263737,-74440513578,28023652124,68258809716,6881673468]⟩]
private theorem lp51a946bd98k19:FQ.allOk 17 lp51a946bd98c19=true:=by decide +kernel
@[reducible] private noncomputable def lp51a946bd98c20:List FQ.C:=[⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r159,lp51a946bd98r258,lp51a946bd98r314,lp51a946bd98r315,lp51a946bd98r248],[60,341294048580,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,901610480412,578371799016,571119164844,126790935240,177621086340,307220328789,307220328789,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r232,lp51a946bd98r160,lp51a946bd98r314,lp51a946bd98r316,lp51a946bd98r243],[60,341294048580,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,901610480412,578371799016,571119164844,126790935240,177621086340,307220328789,307220328789,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r232,lp51a946bd98r233,lp51a946bd98r314,lp51a946bd98r317,lp51a946bd98r234],[60,341294048580,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,901610480412,578371799016,571119164844,126790935240,177621086340,307220328789,307220328789,34408367340]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r280,lp51a946bd98r34,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r165,lp51a946bd98r251,lp51a946bd98r230,lp51a946bd98r231,lp51a946bd98r232,lp51a946bd98r233,lp51a946bd98r318,lp51a946bd98r319,lp51a946bd98r234,lp51a946bd98r263,lp51a946bd98r264,lp51a946bd98r284],[1,5688234143,15180464488,5538968346,3974721965,812436432,15909178119,2368070945,11722758936,25935869165,2113182254,2960351439,26366742036,26366742036,573472789,47575029071,34456235008,473614189]⟩,⟨[lp51a946bd98r215,lp51a946bd98r149,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r150,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r161,lp51a946bd98r218,lp51a946bd98r320,lp51a946bd98r321,lp51a946bd98r322,lp51a946bd98r314,lp51a946bd98r241],[6,34129404858,44732340432,431879168688,66265742944,1872204806,46978698113,46978698113,23848331790,7716303726,11366740536,55499065688,87914402274,56713857018,28181517281,12679093524,17762108634,30441202158,3440836734]⟩,⟨[lp51a946bd98r215,lp51a946bd98r173,lp51a946bd98r34,lp51a946bd98r250,lp51a946bd98r39,lp51a946bd98r174,lp51a946bd98r158,lp51a946bd98r152,lp51a946bd98r153,lp51a946bd98r251,lp51a946bd98r217,lp51a946bd98r218,lp51a946bd98r230,lp51a946bd98r159,lp51a946bd98r321,lp51a946bd98r322,lp51a946bd98r222,lp51a946bd98r323,lp51a946bd98r314],[60,436090175484,4494778938644,673890658276,792790659672,792790659672,238483317900,77163037260,113667405360,554990656880,341294048580,578371799016,571119164844,66008427471,60782507769,177621086340,1242904528992,34408367340,307220328789]⟩]
private theorem lp51a946bd98k20:FQ.allOk 18 lp51a946bd98c20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x419:MixRules62 .aux 256 ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp51a946bd98k10 0 ζ h.q.hc h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur ue ezr kwz z0x1 z0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp51a946bd98k10 1 ζ h.q.hc h.q.hv.1 h.q.hr h.q.hs h.pay.pos h.pay.pole.1 ur ue ezr kwz z0x1 z0x2 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp51a946bd98k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz av ezr erz z0x0 d1x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.pay.floor av ezr erz z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz av ezr erz z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr av ezr erz z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.limit ut ez erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut hz.hw z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut hz.hw z0x0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr ut erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp51a946bd98k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp51a946bd98k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp51a946bd98k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz av ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp51a946bd98k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz av ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp51a946bd98k10 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pos um ut uk ez kwz z0x0 d0x1 d0x2
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp51a946bd98k4 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp51a946bd98k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut kwz d0x1 d0x2 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp51a946bd98k4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp51a946bd98k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos kwz d0x1 d0x2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.pay.pos uk ez kwz z0x0 d0x1 d0x2 d1x1 d2x0 d2x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp51a946bd98k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.pos um ut uk ez kwz d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 9 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut uk cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 10 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp51a946bd98k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 11 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 12 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 13 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 1 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp51a946bd98k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp51a946bd98k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 14 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut cm hg gr z0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp51a946bd98k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp51a946bd98k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor um ut av cm hg ie gr hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor um ut av cm hg ie gr hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor um ut av cm hg ie gr hw z0x0 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp51a946bd98k20 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk hL hX d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 8 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg ie hk hL hX d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp51a946bd98k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp51a946bd98k20 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg ie hk wax1 wax2 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp51a946bd98k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp51a946bd98k20 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      rcases step53 k (41) with d4x0|d4x0
      ·exact False.elim (FQ.f8 lp51a946bd98k6 3 h.q.hv.1 h.q.hv.2 h.b0 h.so hk d0x0 d1x0 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 10 ζ h.q.hc h.q.hv.1 h.cz h.pay.pos ut ie hk g0x0 wax1 wax2 d0x0 d1x0 d3x3 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp51a946bd98k20 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz h.pay.pos um av hk g0x0 wax1 wax2 d0x0 d1x0 d3x3 d4x0 d5x0 d6x1
       ·rcases step53 k (42) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k14 15 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax2 d3x3 d5x0 d6x0
        ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k15 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pos ut hk g0x0 wax1 wax2 d3x3 d5x0 d6x0 d7x0
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d7x0 d8x0)
          ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.cz um av hk g0x0 wax1 wax2 d3x3 d5x0 d6x0 d7x2 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k15 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pos um hk g0x0 wax1 wax2 d3x3 d5x0 d6x0 d9x0
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp51a946bd98k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp51a946bd98k20 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs lmu xmu d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k15 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur ie hk g0x0 wax0 wax1 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp51a946bd98k20 5 ζ h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk hL lmu2 xmu2 g0x0 y2 d0x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 12 ζ h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut cm ie hk lmu2 xmu2 g0x0 y2 d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp51a946bd98k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 13 ζ h.q.he.1 h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur ie hk xmu2 g0x0 y2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 14 ζ h.q.he.1 h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur ie hk xmu2 y2 d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k16 15 ζ h.q.he.1 h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur cm ie hk xmu2 y2 d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lp51a946bd98k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp51a946bd98k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp51a946bd98k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lp51a946bd98k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 d0x1 d2x1 d2x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp51a946bd98k6 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp51a946bd98k7 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d0x2 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lp51a946bd98k1 3 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp51a946bd98k15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 d0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x2 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 d0x2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax1 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp51a946bd98k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz av lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0
        ·rcases step53 p (283) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp51a946bd98k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (355) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (88) with d9x0|d9x0
             ·exact False.elim (FQ.f11 lp51a946bd98k9 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d6x0 d9x0)
             ·exact False.elim (FQ.f2 lp51a946bd98k1 4 un d8x0 d9x0)
            ·rcases step53 k (212) with d9x0|d9x0
             ·exact False.elim (FQ.f8 lp51a946bd98k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0)
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lp51a946bd98k6 8 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d9x0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 9 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d6x0 d7x0 d9x0 d10x0
           ·exact False.elim (FQ.f6 lp51a946bd98k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp51a946bd98k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (352) with d8x0|d8x0
            ·rcases step53 p (286) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lp51a946bd98k6 9 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d6x0 d9x0 d10x0)
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp51a946bd98k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact False.elim (FQ.f10 lp51a946bd98k8 0 h.q.he.2 un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0 d11x0)
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 10 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d6x0 d7x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 11 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d6x0 d7x0 d9x0 d10x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 12 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 13 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d5x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f6 lp51a946bd98k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 p (304) with d5x0|d5x0
         ·rcases step53 T (340) with d6x0|d6x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact False.elim (FQ.f11 lp51a946bd98k9 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d5x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 14 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k17 15 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 0 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 1 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d6x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp51a946bd98k7 3 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0)
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lp51a946bd98k5 0 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 3 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.floor um high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x2 d5x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp51a946bd98k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f5 lp51a946bd98k3 0 h.q.ha hg high.eq d0x1 d2x0 d3x0)
       ·rcases step53 p (825) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·rcases step53 p (798) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp51a946bd98k7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d5x0 d6x0)
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 5 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d1x2 d3x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.cz ut g0x0 wax1 d0x0 d0x3 d1x0 d1x2 d3x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 8 ζ h.q.hX h.q.hv.1 h.cz ut cm high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d4x0 d5x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 10 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
       ·exact False.elim (FQ.f3 lp51a946bd98k2 4 h.q.he.2 d0x1 d2x0 d3x0)
      ·exact False.elim (FQ.f6 lp51a946bd98k4 4 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k18 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp51a946bd98k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie lm high.eq g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie lm high.eq g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp51a946bd98k19 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie lm high.eq g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x419

section ProofsLocalPay71PriceProofG25663x145
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp28ea37dfcer0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp28ea37dfcer1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp28ea37dfcer2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp28ea37dfcer3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp28ea37dfcer4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lp28ea37dfcer5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp28ea37dfcer6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lp28ea37dfcer7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lp28ea37dfcer8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lp28ea37dfcer9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp28ea37dfcer10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp28ea37dfcer11:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp28ea37dfcer12:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp28ea37dfcer13:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp28ea37dfcer14:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lp28ea37dfcer15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lp28ea37dfcer16:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp28ea37dfcer17:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp28ea37dfcer18:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp28ea37dfcer19:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp28ea37dfcer20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp28ea37dfcer21:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp28ea37dfcer22:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp28ea37dfcer23:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp28ea37dfcer24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp28ea37dfcer25:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp28ea37dfcer26:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp28ea37dfcer27:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp28ea37dfcer28:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp28ea37dfcer29:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp28ea37dfcer30:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp28ea37dfcer31:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp28ea37dfcer32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lp28ea37dfcer33:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp28ea37dfcer34:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp28ea37dfcer35:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lp28ea37dfcer36:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp28ea37dfcer37:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp28ea37dfcer38:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp28ea37dfcer39:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp28ea37dfcer40:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp28ea37dfcer41:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp28ea37dfcer42:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp28ea37dfcer43:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp28ea37dfcer44:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp28ea37dfcer45:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp28ea37dfcer46:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp28ea37dfcer47:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp28ea37dfcer48:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp28ea37dfcer49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lp28ea37dfcer50:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp28ea37dfcer51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lp28ea37dfcer52:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp28ea37dfcer53:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp28ea37dfcer54:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp28ea37dfcer55:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp28ea37dfcer56:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp28ea37dfcer57:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp28ea37dfcer58:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp28ea37dfcer59:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp28ea37dfcer60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp28ea37dfcer61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp28ea37dfcer62:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lp28ea37dfcer63:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp28ea37dfcer64:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp28ea37dfcer65:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lp28ea37dfcer66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lp28ea37dfcer67:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lp28ea37dfcer68:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp28ea37dfcer69:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lp28ea37dfcer70:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp28ea37dfcer71:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp28ea37dfcer72:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lp28ea37dfcer73:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp28ea37dfcer74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lp28ea37dfcer75:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lp28ea37dfcer76:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp28ea37dfcer77:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp28ea37dfcer78:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp28ea37dfcer79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lp28ea37dfcer80:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lp28ea37dfcer81:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp28ea37dfcer82:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp28ea37dfcer83:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp28ea37dfcer84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lp28ea37dfcer85:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp28ea37dfcer86:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp28ea37dfcer87:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp28ea37dfcer88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lp28ea37dfcer89:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp28ea37dfcer90:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp28ea37dfcer91:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp28ea37dfcer92:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lp28ea37dfcer93:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29193516806) (.sub (.v 0) (.v 1))) (.mul (26897773430) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5606015307) (.v 3))) (.mul (18855862764) (.sub (.v 4) (.v 5)))) (.mul (-24461862071) (.v 6))) (.mul (-4393040352) (.sub (.v 7) (.v 5)))) (.mul (601955569) (.v 8))) (.mul (545120589) (.v 9))) (.mul (1217960179) (.v 10))) (.mul (100) (.v 11))) (.mul (1024314306) (.v 12))) (.mul (56661004) (.v 13))) (.mul (928193603) (.v 14))) (.k 0)
private noncomputable def lp28ea37dfcer94:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp28ea37dfcer95:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp28ea37dfcer96:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp28ea37dfcer97:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp28ea37dfcer98:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp28ea37dfcer99:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp28ea37dfcer100:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp28ea37dfcer101:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp28ea37dfcer102:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp28ea37dfcer103:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp28ea37dfcer104:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp28ea37dfcer105:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp28ea37dfcer106:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp28ea37dfcer107:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp28ea37dfcer108:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp28ea37dfcer109:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer110:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp28ea37dfcer111:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp28ea37dfcer112:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp28ea37dfcer113:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp28ea37dfcer114:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp28ea37dfcer115:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp28ea37dfcer116:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp28ea37dfcer117:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp28ea37dfcer118:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp28ea37dfcer119:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer120:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lp28ea37dfcer121:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp28ea37dfcer122:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp28ea37dfcer123:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp28ea37dfcer124:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp28ea37dfcer125:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp28ea37dfcer126:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lp28ea37dfcer127:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer128:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp28ea37dfcer129:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer130:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp28ea37dfcer131:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp28ea37dfcer132:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp28ea37dfcer133:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp28ea37dfcer134:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp28ea37dfcer135:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp28ea37dfcer136:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp28ea37dfcer137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp28ea37dfcer138:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp28ea37dfcer139:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp28ea37dfcer140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp28ea37dfcer141:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp28ea37dfcer142:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp28ea37dfcer143:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp28ea37dfcer144:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp28ea37dfcer145:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp28ea37dfcer146:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp28ea37dfcer147:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp28ea37dfcer148:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp28ea37dfcer149:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp28ea37dfcer150:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp28ea37dfcer151:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp28ea37dfcer152:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp28ea37dfcer153:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp28ea37dfcer154:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp28ea37dfcer155:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp28ea37dfcer156:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp28ea37dfcer157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp28ea37dfcer158:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp28ea37dfcer159:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp28ea37dfcer160:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer161:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer162:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp28ea37dfcer163:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer164:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29193516806) (.sub (.v 0) (.v 1))) (.mul (26897773430) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5606015307) (.v 3))) (.mul (18855862764) (.sub (.v 4) (.v 5)))) (.mul (-24461862071) (.v 6))) (.mul (-4393040352) (.sub (.v 7) (.v 5)))) (.mul (601955569) (.v 8))) (.mul (22025958712) (.v 6))) (.mul (545120589) (.v 9))) (.mul (1217960179) (.v 10))) (.mul (-10176361884) (.v 11))) (.mul (100) (.v 12))) (.mul (1024314306) (.v 13))) (.mul (56661004) (.v 14))) (.mul (928193603) (.v 15))) (.k 0)
private noncomputable def lp28ea37dfcer165:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer166:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp28ea37dfcer167:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp28ea37dfcer168:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp28ea37dfcer169:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp28ea37dfcer170:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp28ea37dfcer171:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp28ea37dfcer172:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer173:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp28ea37dfcer174:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp28ea37dfcer175:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp28ea37dfcer176:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp28ea37dfcer177:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp28ea37dfcer178:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp28ea37dfcer179:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp28ea37dfcer180:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp28ea37dfcer181:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp28ea37dfcer182:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lp28ea37dfcer183:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp28ea37dfcer184:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 14)
private noncomputable def lp28ea37dfcer185:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp28ea37dfcer186:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp28ea37dfcer187:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp28ea37dfcer188:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer189:FQ.R:=.le (.mul (9) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer190:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lp28ea37dfcer191:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp28ea37dfcer192:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lp28ea37dfcer193:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lp28ea37dfcer194:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp28ea37dfcer195:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp28ea37dfcer196:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp28ea37dfcer197:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp28ea37dfcer198:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp28ea37dfcer199:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp28ea37dfcer200:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp28ea37dfcer201:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp28ea37dfcer202:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp28ea37dfcer203:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp28ea37dfcer204:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp28ea37dfcer205:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp28ea37dfcer206:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp28ea37dfcer207:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer208:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp28ea37dfcer209:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer210:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp28ea37dfcer211:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lp28ea37dfcer212:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer213:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer214:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lp28ea37dfcer215:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp28ea37dfcer216:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp28ea37dfcer217:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp28ea37dfcer218:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp28ea37dfcer219:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer220:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp28ea37dfcer221:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp28ea37dfcer222:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp28ea37dfcer223:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp28ea37dfcer224:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp28ea37dfcer225:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp28ea37dfcer226:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp28ea37dfcer227:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lp28ea37dfcer228:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp28ea37dfcer229:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp28ea37dfcer230:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp28ea37dfcer231:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp28ea37dfcer232:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp28ea37dfcer233:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp28ea37dfcer234:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp28ea37dfcer235:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp28ea37dfcer236:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp28ea37dfcer237:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp28ea37dfcer238:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp28ea37dfcer239:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp28ea37dfcer240:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lp28ea37dfcer241:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp28ea37dfcer242:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lp28ea37dfcer243:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp28ea37dfcer244:FQ.R:=.le (.v 9) (.k 825)
private noncomputable def lp28ea37dfcer245:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp28ea37dfcer246:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp28ea37dfcer247:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp28ea37dfcer248:FQ.R:=.le (.add (.k 825) (.k 1)) (.v 9)
private noncomputable def lp28ea37dfcer249:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp28ea37dfcer250:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp28ea37dfcer251:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp28ea37dfcer252:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def lp28ea37dfcer253:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp28ea37dfcer254:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp28ea37dfcer255:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp28ea37dfcer256:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lp28ea37dfcer257:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lp28ea37dfcer258:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp28ea37dfcer259:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lp28ea37dfcer260:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lp28ea37dfcer261:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp28ea37dfcer262:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp28ea37dfcer263:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp28ea37dfcer264:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp28ea37dfcer265:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lp28ea37dfcer266:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer267:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer268:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp28ea37dfcer269:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lp28ea37dfcer270:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp28ea37dfcer271:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp28ea37dfcer272:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp28ea37dfcer273:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp28ea37dfcer274:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lp28ea37dfcer275:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp28ea37dfcer276:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def lp28ea37dfcer277:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp28ea37dfcer278:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lp28ea37dfcer279:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 256))
@[reducible] private noncomputable def lp28ea37dfcec0:List FQ.C:=[⟨[lp28ea37dfcer0,lp28ea37dfcer1],[1,1]⟩,⟨[lp28ea37dfcer1,lp28ea37dfcer0],[1,1]⟩,⟨[lp28ea37dfcer2,lp28ea37dfcer3],[1,1]⟩]
private theorem lp28ea37dfcek0:FQ.allOk 1 lp28ea37dfcec0=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec1:List FQ.C:=[⟨[lp28ea37dfcer4,lp28ea37dfcer5,lp28ea37dfcer6],[4,1,1]⟩,⟨[lp28ea37dfcer4,lp28ea37dfcer5,lp28ea37dfcer7],[4,1,1]⟩,⟨[lp28ea37dfcer4,lp28ea37dfcer5,lp28ea37dfcer8],[4,1,1]⟩,⟨[lp28ea37dfcer1,lp28ea37dfcer9,lp28ea37dfcer10],[2,1,1]⟩]
private theorem lp28ea37dfcek1:FQ.allOk 2 lp28ea37dfcec1=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec2:List FQ.C:=[⟨[lp28ea37dfcer11,lp28ea37dfcer12],[1,1]⟩,⟨[lp28ea37dfcer13,lp28ea37dfcer14],[1,1]⟩,⟨[lp28ea37dfcer15,lp28ea37dfcer16],[1,1]⟩,⟨[lp28ea37dfcer16,lp28ea37dfcer15],[1,1]⟩,⟨[lp28ea37dfcer17,lp28ea37dfcer18,lp28ea37dfcer19,lp28ea37dfcer20],[3,1,1,2]⟩]
private theorem lp28ea37dfcek2:FQ.allOk 3 lp28ea37dfcec2=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec3:List FQ.C:=[⟨[lp28ea37dfcer17,lp28ea37dfcer21,lp28ea37dfcer22,lp28ea37dfcer23,lp28ea37dfcer24],[3,2,1,1,2]⟩]
private theorem lp28ea37dfcek3:FQ.allOk 4 lp28ea37dfcec3=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec4:List FQ.C:=[⟨[lp28ea37dfcer25,lp28ea37dfcer26,lp28ea37dfcer27,lp28ea37dfcer28,lp28ea37dfcer29,lp28ea37dfcer30],[2,2,-1,1,1,4]⟩]
private theorem lp28ea37dfcek4:FQ.allOk 5 lp28ea37dfcec4=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec5:List FQ.C:=[⟨[lp28ea37dfcer17,lp28ea37dfcer26,lp28ea37dfcer31,lp28ea37dfcer32,lp28ea37dfcer33,lp28ea37dfcer34,lp28ea37dfcer35],[10,12,-6,1,-6,2,10]⟩,⟨[lp28ea37dfcer17,lp28ea37dfcer36,lp28ea37dfcer37,lp28ea37dfcer38,lp28ea37dfcer39,lp28ea37dfcer40,lp28ea37dfcer41],[5,3,3,3,4,1,6]⟩,⟨[lp28ea37dfcer17,lp28ea37dfcer36,lp28ea37dfcer42,lp28ea37dfcer43,lp28ea37dfcer44,lp28ea37dfcer45],[2,1,1,1,-3,1]⟩]
private theorem lp28ea37dfcek5:FQ.allOk 6 lp28ea37dfcec5=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec6:List FQ.C:=[⟨[lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer37,lp28ea37dfcer38,lp28ea37dfcer46,lp28ea37dfcer47,lp28ea37dfcer48,lp28ea37dfcer49,lp28ea37dfcer50],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer37,lp28ea37dfcer38,lp28ea37dfcer46,lp28ea37dfcer47,lp28ea37dfcer48,lp28ea37dfcer51,lp28ea37dfcer50],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer37,lp28ea37dfcer38,lp28ea37dfcer46,lp28ea37dfcer47,lp28ea37dfcer48,lp28ea37dfcer52,lp28ea37dfcer50],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp28ea37dfcer25,lp28ea37dfcer53,lp28ea37dfcer54,lp28ea37dfcer38,lp28ea37dfcer55,lp28ea37dfcer56,lp28ea37dfcer57,lp28ea37dfcer58,lp28ea37dfcer59],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp28ea37dfcer25,lp28ea37dfcer53,lp28ea37dfcer54,lp28ea37dfcer38,lp28ea37dfcer55,lp28ea37dfcer56,lp28ea37dfcer57,lp28ea37dfcer58,lp28ea37dfcer60],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp28ea37dfcer25,lp28ea37dfcer53,lp28ea37dfcer54,lp28ea37dfcer38,lp28ea37dfcer55,lp28ea37dfcer56,lp28ea37dfcer58,lp28ea37dfcer61,lp28ea37dfcer62],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lp28ea37dfcer63,lp28ea37dfcer64,lp28ea37dfcer65,lp28ea37dfcer66,lp28ea37dfcer67,lp28ea37dfcer68,lp28ea37dfcer23,lp28ea37dfcer69],[12,36,24,-9,4,4,28,36]⟩]
private theorem lp28ea37dfcek6:FQ.allOk 8 lp28ea37dfcec6=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec7:List FQ.C:=[⟨[lp28ea37dfcer17,lp28ea37dfcer36,lp28ea37dfcer37,lp28ea37dfcer38,lp28ea37dfcer70,lp28ea37dfcer71,lp28ea37dfcer72,lp28ea37dfcer73,lp28ea37dfcer74,lp28ea37dfcer75],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer54,lp28ea37dfcer76,lp28ea37dfcer56,lp28ea37dfcer77,lp28ea37dfcer78,lp28ea37dfcer79,lp28ea37dfcer80,lp28ea37dfcer81],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp28ea37dfcer17,lp28ea37dfcer36,lp28ea37dfcer54,lp28ea37dfcer38,lp28ea37dfcer39,lp28ea37dfcer82,lp28ea37dfcer83,lp28ea37dfcer84,lp28ea37dfcer85,lp28ea37dfcer68],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp28ea37dfcer17,lp28ea37dfcer36,lp28ea37dfcer37,lp28ea37dfcer86,lp28ea37dfcer87,lp28ea37dfcer88,lp28ea37dfcer89,lp28ea37dfcer90,lp28ea37dfcer91,lp28ea37dfcer92],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp28ea37dfcek7:FQ.allOk 9 lp28ea37dfcec7=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec8:List FQ.C:=[⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer25,lp28ea37dfcer95,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer101,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer104,lp28ea37dfcer105,lp28ea37dfcer106,lp28ea37dfcer107],[1,601955569,7436854200,3200,2295743376,100,545120589,1217960179,5000965241,9461863571,5000962041,9999036459,-5606002507,1024314306,56661004,928193603]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer25,lp28ea37dfcer95,lp28ea37dfcer96,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer101,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer104,lp28ea37dfcer105,lp28ea37dfcer106,lp28ea37dfcer108,lp28ea37dfcer109],[1,601955569,7436854200,3200,2295743376,545120589,1217960179,5000965241,9461863571,5000962041,9999036459,-5606002507,1024314306,56661004,100,928193603]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer113,lp28ea37dfcer114,lp28ea37dfcer115,lp28ea37dfcer116,lp28ea37dfcer117,lp28ea37dfcer118,lp28ea37dfcer119],[1,601955569,1024314306,26897757430,2295743376,100,545120589,1217960179,3197942573,8828959481,24461862071,1170096178,14462822412,4543982679,56661004,928193603]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer113,lp28ea37dfcer114,lp28ea37dfcer115,lp28ea37dfcer116,lp28ea37dfcer117,lp28ea37dfcer118,lp28ea37dfcer108,lp28ea37dfcer109],[1,601955569,1024314306,26897757430,2295743376,545120589,1217960179,3197942573,8828959481,24461862071,1170096178,14462822412,4543982679,56661004,100,928193603]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer113,lp28ea37dfcer114,lp28ea37dfcer115,lp28ea37dfcer116,lp28ea37dfcer118,lp28ea37dfcer120,lp28ea37dfcer121],[1,601955569,1024314306,26897757430,2295743376,100,545120589,1217960179,3197942573,8828959481,24461862071,1170096178,14462822412,56661004,3615789076,928193603]⟩]
private theorem lp28ea37dfcek8:FQ.allOk 15 lp28ea37dfcec8=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec9:List FQ.C:=[⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer122,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer128,lp28ea37dfcer129],[4,2407822276,4097257224,61590262424,20910799575,9182973504,400,962522177,11590895325,11244948604,79550176608,7052323072,30969276748,-19710661451,226644016,1217960179,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer122,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer128,lp28ea37dfcer108,lp28ea37dfcer109],[4,2407822276,4097257224,61590262424,20910799575,9182973504,962522177,11590895325,11244948604,79550176608,7052323072,30969276748,-19710661451,226644016,1217960179,400,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer130,lp28ea37dfcer128,lp28ea37dfcer129],[12,7223466828,12291771672,180920698564,39631866477,27548920512,1200,11672153727,56835378060,213624953222,32707235340,117933406846,-62982073061,679932048,962522177,3653880537,11138323236]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer130,lp28ea37dfcer128,lp28ea37dfcer108,lp28ea37dfcer109],[12,7223466828,12291771672,180920698564,39631866477,27548920512,11672153727,56835378060,213624953222,32707235340,117933406846,-62982073061,679932048,962522177,3653880537,1200,11138323236]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer130,lp28ea37dfcer133,lp28ea37dfcer129],[2,1203911138,2048628612,5129894556,7599869266,4591486752,200,36351728988,2435920358,7120821264,23953527912,18023233044,-16887878633,113322008,363413726,41802934878,1856387206]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer130,lp28ea37dfcer133,lp28ea37dfcer108,lp28ea37dfcer109],[2,1203911138,2048628612,5129894556,7599869266,4591486752,36351728988,2435920358,7120821264,23953527912,18023233044,-16887878633,113322008,363413726,41802934878,200,1856387206]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer136,lp28ea37dfcer137,lp28ea37dfcer129,lp28ea37dfcer138],[4,2407822276,4097257224,13014368970,69016411168,36046589016,9182973504,400,28925644824,105410611364,-16508427087,226644016,24053804108,40976,1090241178,3712774412,10902493732]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer139],[4,2407822276,4097257224,72977797664,79919068804,14241642528,9182973504,400,10902411780,28925644824,10902493732,105410693316,-16508427087,226644016,24053804108,3712774412,1090241178]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer111,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer129,lp28ea37dfcer140,lp28ea37dfcer141],[20,12039111380,20486286120,51402189440,109024028040,45914867520,2000,109024527560,5451750520,18907453060,125720771060,199980293660,-82542135435,1133220080,18563872060,2725623433,2725582457]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer136,lp28ea37dfcer129,lp28ea37dfcer143],[4,2407822276,4097257224,29368068592,36309421684,10902493732,19692848418,9182973504,400,28925644824,72703457976,-16508427087,226644016,24053804108,16353617670,3712774412,1090241178]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer144],[4,2407822276,4097257224,294970512,14504598124,10902493732,36046466088,9182973504,400,7268274520,28925644824,61801046196,-16508427087,226644016,24053804108,3712774412,181706863]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer145],[8,4815644552,8194514448,15126490064,58082294328,21804987464,72092932176,18365947008,800,7268274520,57851289648,138138641432,-33016854174,453288032,48107608216,7425548824,181706863]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer137,lp28ea37dfcer108,lp28ea37dfcer109],[4,2407822276,4097257224,13014450922,79919068804,10902493732,14241642528,9182973504,10902411780,28925644824,105410693316,-16508427087,226644016,24053804108,1090241178,400,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer147,lp28ea37dfcer138],[20,12039111380,20486286120,137834518560,180233149960,45914867520,2000,144628224120,354511926460,172540720600,-82542135435,1133220080,120269020540,10244,18563872060,5451195646,54512263780]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer139],[4,2407822276,4097257224,22115769530,10902493732,14241642528,9182973504,400,10902411780,28925644824,65451158914,39959534402,-16508427087,226644016,24053804108,3712774412,1090241178]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer140,lp28ea37dfcer141],[20,12039111380,20486286120,134725122760,45914867520,2000,109024527560,44608547780,100019676340,199980293660,-82542135435,1133220080,20249344200,18563872060,25701094720,2725623433,2725582457]⟩]
private theorem lp28ea37dfcek9:FQ.allOk 16 lp28ea37dfcec9=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec10:List FQ.C:=[⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer143],[4,2407822276,4097257224,3602186344,81952,46948877868,9182973504,400,28925644824,61801046196,-16508427087,226644016,24053804108,545120589,3712774412,6064769693,545120589]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer149,lp28ea37dfcer138],[20,12039111380,20486286120,18009702440,289257062880,45914867520,2000,144628224120,309004821220,-82542135435,1133220080,120269020540,10244,18563872060,16696499600,5451195646,54512263780]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer139],[4,2407822276,4097257224,62075303932,79919068804,10902493732,14241642528,9182973504,400,10902411780,28925644824,105410693316,-16508427087,226644016,24053804108,3712774412,1090241178]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer140,lp28ea37dfcer141],[100,60195556900,102431430600,200039352680,973684642820,229574337600,10000,345083285120,723141120600,1399980173660,-412710677175,5666100400,601345102700,92819360300,228525149940,3626149531,23629879919]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer150],[4,2407822276,4097257224,3602186344,81952,46948877868,9182973504,400,28925644824,61801046196,-16508427087,226644016,24053804108,545120589,3712774412,6064769693,545120589]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer151,lp28ea37dfcer138],[20,12039111380,20486286120,273102549580,45914867520,2000,136860165660,7768058460,292231911540,-82542135435,1133220080,112500962080,419332986,18563872060,19411509690,838645484,46125808940]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer152,lp28ea37dfcer138],[140,84273779660,143404002840,126067917080,1915775527240,321404072640,14000,1012397568840,2163033748540,-577794948045,7932540560,841883143780,5451267354,129947104420,144131475430,2725597823,272561933540]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer148,lp28ea37dfcer141],[4,2407822276,4097257224,14504598124,10902493732,36046466088,9182973504,400,10902411780,28925644824,61801046196,-16508427087,226644016,24053804108,3712774412,3339166748,1090241178]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer153,lp28ea37dfcer147],[20,12039111380,20486286120,310375239160,345081441200,71208622400,45914867520,2000,144628224120,527052647060,-82542135435,1133220080,120269020540,10244,18563872060,54512263780,5451195646]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer129,lp28ea37dfcer153,lp28ea37dfcer154,lp28ea37dfcer149],[20,12039111380,20486286120,163536291820,378474773080,45914867520,2000,24359203580,71208622400,180232535320,309004821220,-82542135435,1133220080,18563872060,54512263780,10244,5451195646]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer153,lp28ea37dfcer150],[20,12039111380,20486286120,18009702440,204420003065,45914867520,2000,30324488715,144628224120,309004821220,-82542135435,1133220080,120269020540,2725608067,18563872060,307320,2725597823]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer146,lp28ea37dfcer129,lp28ea37dfcer153,lp28ea37dfcer151],[20,12039111380,20486286120,161439422010,361701863400,45914867520,2000,24359203580,87981532080,188618990160,292231911540,-82542135435,1133220080,419332986,18563872060,46125808940,838645484]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer136,lp28ea37dfcer129,lp28ea37dfcer153,lp28ea37dfcer152],[8,4815644552,8194514448,589777120,7203880976,64824575704,18365947008,800,57851289648,123601928488,-33016854174,453288032,48107608216,7268356472,7425548824,21804987464,181706863]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer146,lp28ea37dfcer108,lp28ea37dfcer109],[4,2407822276,4097257224,16353553670,10902329828,32085389448,9182973504,32707235340,4871840716,57851289648,57851289648,18191399076,-16508427087,226644016,1090241178,400,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer136,lp28ea37dfcer156,lp28ea37dfcer129],[4,2407822276,4097257224,53890003056,10902557732,9182973504,400,20135354138,10902493732,8790290686,72703457976,-16508427087,226644016,15263513422,16353617670,1090241178,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer136,lp28ea37dfcer156,lp28ea37dfcer108,lp28ea37dfcer109],[4,2407822276,4097257224,53890003056,10902557732,9182973504,20135354138,10902493732,8790290686,72703457976,-16508427087,226644016,15263513422,16353617670,1090241178,400,3712774412]⟩]
private theorem lp28ea37dfcek10:FQ.allOk 16 lp28ea37dfcec10=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec11:List FQ.C:=[⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer147,lp28ea37dfcer138],[20,12039111380,20486286120,310375674530,345081748520,180233149960,45914867520,2000,144628224120,527052851940,-82542135435,1133220080,120269020540,5122,18563872060,5451200768,54512417440]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer143],[44,26486045036,45069829464,230379155854,301281932504,396511126968,101012708544,4400,318182093064,87220195712,767030802396,-181592697957,2493084176,264591845188,3270723534,40840518532,8721929424]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer144],[4,2407822276,4097257224,11197464244,14504598124,36046466088,9182973504,400,7268274520,28925644824,10902493732,61801046196,-16508427087,226644016,24053804108,3712774412,181706863]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer145],[8,4815644552,8194514448,36931477528,58082294328,72092932176,18365947008,800,7268274520,57851289648,21804987464,138138641432,-33016854174,453288032,48107608216,7425548824,181706863]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer149,lp28ea37dfcer138],[20,12039111380,20486286120,18009702440,272560793770,45914867520,2000,16696371550,144628224120,309004821220,-82542135435,1133220080,120269020540,5122,18563872060,5451200768,54512417440]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer140,lp28ea37dfcer141],[60,36117334140,61458858360,28485797260,578513626240,137744602560,6000,201352811620,433884672360,125720771060,851382423100,-247626406305,3399660240,360807061620,55691616180,1890831746,14462785924]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer143],[44,26486045036,45069829464,143158960142,301281932504,87220195712,396511126968,101012708544,4400,318182093064,767030802396,-181592697957,2493084176,264591845188,3270723534,40840518532,8721929424]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer150],[44,26486045036,45069829464,14964012220,87220195712,396511126968,101012708544,4400,318182093064,623871842254,143158960142,-181592697957,2493084176,264591845188,3270723534,40840518532,8721929424]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer151,lp28ea37dfcer138],[500,300977784500,512157153000,6568715809690,1147871688000,50000,342714527010,3404730822060,210974780940,7289024469060,-2063553385875,28330502000,2795750732560,5451328818,464096801500,21804803072,1308298428320]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer143],[44,26486045036,45069829464,14964012220,87220195712,396511126968,101012708544,4400,318182093064,623871842254,143158960142,-181592697957,2493084176,264591845188,3270723534,40840518532,8721929424]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer125,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer144],[4,2407822276,4097257224,13914657100,10902493732,36046466088,9182973504,400,7268274520,28925644824,61506075684,294970512,-16508427087,226644016,24053804108,3712774412,181706863]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer157,lp28ea37dfcer129,lp28ea37dfcer152,lp28ea37dfcer138],[20,12039111380,20486286120,18009702440,270464178090,45914867520,2000,10406524510,144628224120,309004821220,-82542135435,1133220080,120269020540,419328258,18563872060,419323136,50319186080]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer140,lp28ea37dfcer141],[100,60195556900,102431430600,945198845560,229574337600,10000,345083285120,28485797260,723141120600,200039352680,1399980173660,-412710677175,5666100400,601345102700,92819360300,3626149531,23629879919]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer130,lp28ea37dfcer157,lp28ea37dfcer108,lp28ea37dfcer109],[100,60195556900,102431430600,221658948735,1007037486470,229574337600,1608571775010,121796017900,356041063200,1197676395600,901161652200,-391528803805,5666100400,4236374674,20901467439,10000,92819360300]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer158,lp28ea37dfcer129,lp28ea37dfcer147,lp28ea37dfcer138],[60,36117334140,61458858360,931126588220,1035244938240,540699859640,137744602560,6000,433884672360,1581158350940,-247626406305,3399660240,360807061620,20488,55691616180,16353597182,163537405980]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer158,lp28ea37dfcer129,lp28ea37dfcer143],[20,12039111380,20486286120,127761532105,181547108420,180232330440,45914867520,2000,144628224120,54512468660,363517289880,-82542135435,1133220080,120269020540,1635361767,18563872060,3815844123]⟩]
private theorem lp28ea37dfcek11:FQ.allOk 16 lp28ea37dfcec11=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec12:List FQ.C:=[⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer158,lp28ea37dfcer129,lp28ea37dfcer149,lp28ea37dfcer138],[60,36117334140,61458858360,54029107320,817682560580,137744602560,6000,50089242700,433884672360,927014463660,-247626406305,3399660240,360807061620,20488,55691616180,16353597182,163537405980]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer129,lp28ea37dfcer141],[4,2407822276,4097257224,14504598124,7563326984,36046466088,9182973504,400,10902411780,28925644824,3339166748,61801046196,-16508427087,226644016,24053804108,3712774412,1090241178]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer158,lp28ea37dfcer129,lp28ea37dfcer143],[20,12039111380,20486286120,73249063445,181547108420,54512468660,180232330440,45914867520,2000,144628224120,363517289880,-82542135435,1133220080,120269020540,1635361767,18563872060,3815844123]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer158,lp28ea37dfcer129,lp28ea37dfcer150],[20,12039111380,20486286120,73249063445,181547108420,54512468660,180232330440,45914867520,2000,144628224120,363517289880,-82542135435,1133220080,120269020540,1635361767,18563872060,3815844123]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer158,lp28ea37dfcer129,lp28ea37dfcer151,lp28ea37dfcer138],[380,228743116220,389239436280,5042376240490,872382482880,38000,297532076490,2591956487820,155979770460,5544019659540,-1568300573265,21531181520,2129131619800,5451328818,352713569140,16353597182,1035736904540]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer135,lp28ea37dfcer158,lp28ea37dfcer129,lp28ea37dfcer152,lp28ea37dfcer138],[400,240782227600,409725722400,360194048800,5505729061140,918297350400,40000,279416294060,2892564482400,6180096424400,-1650842708700,22664401600,2405380410800,10902534708,371277441200,8176798591,1090249373200]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer126,lp28ea37dfcer127,lp28ea37dfcer130,lp28ea37dfcer158,lp28ea37dfcer108,lp28ea37dfcer109],[80,48156445520,81945144480,170360003175,722024119420,183659470080,1454069159520,97436814320,284832850560,958141116480,720929321760,-327157354670,4532880320,602237414,20901467439,8000,74255488240]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer122,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer128,lp28ea37dfcer161],[4,2407822276,4097257224,61590262424,20910799575,9182973504,400,962522177,11590895325,11244948604,79550176608,7052323072,30969276748,-19710661451,226644016,1217960179,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer130,lp28ea37dfcer128,lp28ea37dfcer161],[12,7223466828,12291771672,180920698564,39631866477,27548920512,1200,11672153727,56835378060,213624953222,32707235340,117933406846,-62982073061,679932048,962522177,3653880537,11138323236]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer130,lp28ea37dfcer133,lp28ea37dfcer161],[2,1203911138,2048628612,5129894556,7599869266,4591486752,200,36351728988,2435920358,7120821264,23953527912,18023233044,-16887878633,113322008,363413726,41802934878,1856387206]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer135,lp28ea37dfcer137,lp28ea37dfcer161],[4,2407822276,4097257224,13014450922,79919068804,10902493732,14241642528,9182973504,400,10902411780,28925644824,105410693316,-16508427087,226644016,24053804108,1090241178,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer146,lp28ea37dfcer161],[4,2407822276,4097257224,16353553670,10902329828,32085389448,9182973504,400,32707235340,4871840716,57851289648,57851289648,18191399076,-16508427087,226644016,1090241178,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer135,lp28ea37dfcer136,lp28ea37dfcer156,lp28ea37dfcer161],[4,2407822276,4097257224,53890003056,10902557732,9182973504,400,20135354138,10902493732,8790290686,72703457976,-16508427087,226644016,15263513422,16353617670,1090241178,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer130,lp28ea37dfcer157,lp28ea37dfcer161],[100,60195556900,102431430600,221658948735,1007037486470,229574337600,10000,1608571775010,121796017900,356041063200,1197676395600,901161652200,-391528803805,5666100400,4236374674,20901467439,92819360300]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer159,lp28ea37dfcer160,lp28ea37dfcer130,lp28ea37dfcer158,lp28ea37dfcer161],[80,48156445520,81945144480,170360003175,722024119420,183659470080,8000,1454069159520,97436814320,284832850560,958141116480,720929321760,-327157354670,4532880320,602237414,20901467439,74255488240]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer122,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer128,lp28ea37dfcer161],[4,2407822276,4097257224,61590262424,20910799575,9182973504,400,962522177,11590895325,11244948604,79550176608,7052323072,30969276748,19710661451,226644016,1217960179,3712774412]⟩]
private theorem lp28ea37dfcek12:FQ.allOk 16 lp28ea37dfcec12=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec13:List FQ.C:=[⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer123,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer124,lp28ea37dfcer125,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer130,lp28ea37dfcer128,lp28ea37dfcer161],[12,7223466828,12291771672,180920698564,39631866477,27548920512,1200,11672153727,56835378060,213624953222,32707235340,117933406846,62982073061,679932048,962522177,3653880537,11138323236]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer130,lp28ea37dfcer133,lp28ea37dfcer161],[2,1203911138,2048628612,5129894556,7599869266,4591486752,200,36351728988,2435920358,7120821264,23953527912,18023233044,16887878633,113322008,363413726,41802934878,1856387206]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer111,lp28ea37dfcer103,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer135,lp28ea37dfcer137,lp28ea37dfcer161],[4,2407822276,4097257224,13014450922,79919068804,10902493732,14241642528,9182973504,400,10902411780,28925644824,105410693316,16508427087,226644016,24053804108,1090241178,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer102,lp28ea37dfcer103,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer146,lp28ea37dfcer161],[4,2407822276,4097257224,16353553670,10902329828,32085389448,9182973504,400,32707235340,4871840716,57851289648,57851289648,18191399076,16508427087,226644016,1090241178,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer54,lp28ea37dfcer70,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer155,lp28ea37dfcer111,lp28ea37dfcer114,lp28ea37dfcer103,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer135,lp28ea37dfcer136,lp28ea37dfcer156,lp28ea37dfcer161],[4,2407822276,4097257224,36309421684,10902557732,9182973504,400,8790290686,28925644824,10902493732,72703457976,16508427087,226644016,24053804108,16353617670,1090241178,3712774412]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer130,lp28ea37dfcer157,lp28ea37dfcer161],[100,60195556900,102431430600,221658948735,1007037486470,229574337600,10000,1608571775010,121796017900,356041063200,1197676395600,901161652200,391528803805,5666100400,4236374674,20901467439,92819360300]⟩,⟨[lp28ea37dfcer93,lp28ea37dfcer94,lp28ea37dfcer110,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer97,lp28ea37dfcer132,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer114,lp28ea37dfcer102,lp28ea37dfcer162,lp28ea37dfcer163,lp28ea37dfcer130,lp28ea37dfcer158,lp28ea37dfcer161],[80,48156445520,81945144480,170360003175,722024119420,183659470080,8000,1454069159520,97436814320,284832850560,958141116480,720929321760,327157354670,4532880320,602237414,20901467439,74255488240]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer112,lp28ea37dfcer113,lp28ea37dfcer167,lp28ea37dfcer108,lp28ea37dfcer168,lp28ea37dfcer169,lp28ea37dfcer170],[1,1024314306,2435903359,2435895359,2295409484,333892,100,545120589,1217960179,25533893003,29998661432,9998053983,601955569,19351906293,56661004,14463156304,928193603]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer167,lp28ea37dfcer108,lp28ea37dfcer171,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer169,lp28ea37dfcer173],[4,4097257224,28307696372,24158563664,4149100708,13332074212,400,2180482356,4871840716,48107608216,2407822276,104069102460,18564082936,1060021799,226644016,71183363860,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer142,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer169,lp28ea37dfcer174,lp28ea37dfcer175,lp28ea37dfcer173],[4,4097257224,9743613436,24158563664,18564082936,4149100708,13332074212,400,2180482356,4871840716,48107608216,1060021799,226644016,71183363860,104069102460,-2407822276,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer142,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer169,lp28ea37dfcer176,lp28ea37dfcer177,lp28ea37dfcer173],[12,12291771672,29230840308,72475690992,55692248808,12447302124,39996222636,1200,6541447068,14615522148,144322824648,3180065397,679932048,213550091580,-309799485104,2407822276,11138323236]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer171,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer169,lp28ea37dfcer178,lp28ea37dfcer179,lp28ea37dfcer173],[4,4097257224,28307696372,24158563664,4149100708,13332074212,400,2180482356,4871840716,48107608216,18564082936,1060021799,226644016,71183363860,101661280184,2407822276,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer167,lp28ea37dfcer171,lp28ea37dfcer180,lp28ea37dfcer181,lp28ea37dfcer182,lp28ea37dfcer183,lp28ea37dfcer184,lp28ea37dfcer106,lp28ea37dfcer173],[2,52249005990,930039797,2087994878,200,1090241178,2435920358,24053804108,1203911138,13860083696,3433531671,19148812630,15298358743,382210403,113322008,2048628612,1856387206]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer113,lp28ea37dfcer123,lp28ea37dfcer101,lp28ea37dfcer185,lp28ea37dfcer186,lp28ea37dfcer187,lp28ea37dfcer188,lp28ea37dfcer189,lp28ea37dfcer190],[3,1805866707,37410968154,5169637761,1717592367,300,1635361767,3653880537,13382861187,7695067449,7307710077,3820509563,33923791640,30529085652,3072942918,169983012,2784580809]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer187,lp28ea37dfcer191,lp28ea37dfcer161,lp28ea37dfcer192,lp28ea37dfcer193,lp28ea37dfcer194,lp28ea37dfcer195],[4,2407822276,4097257224,9743613436,76777844588,4149100708,13332074212,400,2180482356,4871840716,40705447536,1060021799,226644016,3712774412,71183363860,66671691152,57851289648]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer187,lp28ea37dfcer196,lp28ea37dfcer109,lp28ea37dfcer197,lp28ea37dfcer198,lp28ea37dfcer195,lp28ea37dfcer194,lp28ea37dfcer199],[4,2407822276,4097257224,61439750424,76777844588,4149100708,13332074212,400,2180482356,40705447536,1060021799,226644016,3712774412,71183363860,48107608216,66671691152,4871840716]⟩]
private theorem lp28ea37dfcek13:FQ.allOk 16 lp28ea37dfcec13=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec14:List FQ.C:=[⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer108,lp28ea37dfcer202,lp28ea37dfcer168,lp28ea37dfcer203,lp28ea37dfcer170],[4,4097257224,9743613436,34067826272,9558763152,23426255100,18385773480,27568746984,400,2180482356,4871840716,19283763216,2407822276,47122411372,3785651725,226644016,42710018316,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer108,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer203,lp28ea37dfcer173],[4,4097257224,9743613436,34067826272,9558763152,23426255100,18385773480,27568746984,400,2180482356,4871840716,19283763216,2407822276,47122411372,8178358185,226644016,42710018316,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer203,lp28ea37dfcer174,lp28ea37dfcer175,lp28ea37dfcer173],[4,4097257224,9743613436,34067826272,9558763152,23426255100,18385773480,27568746984,400,2180482356,4871840716,19283763216,8178358185,226644016,42710018316,47122411372,-2407822276,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer203,lp28ea37dfcer176,lp28ea37dfcer177,lp28ea37dfcer173],[12,12291771672,29230840308,102203478816,28676289456,70278765300,55157320440,82706240952,1200,6541447068,14615522148,57851289648,24535074555,679932048,128130054948,-138959411840,2407822276,11138323236]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer126,lp28ea37dfcer172,lp28ea37dfcer203,lp28ea37dfcer178,lp28ea37dfcer179,lp28ea37dfcer173],[4,4097257224,9743613436,34067826272,9558763152,23426255100,18385773480,27568746984,400,2180482356,4871840716,19283763216,8178358185,226644016,42710018316,44714589096,2407822276,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer142,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer204,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer171,lp28ea37dfcer181,lp28ea37dfcer182,lp28ea37dfcer205,lp28ea37dfcer184,lp28ea37dfcer162,lp28ea37dfcer173],[4,4097257224,116249485180,72984740612,9182973504,400,2180482356,4871840716,41566161148,2180482356,2407822276,3268603884,38297625260,10831734964,66162010908,226644016,10646912067,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer142,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer204,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer171,lp28ea37dfcer181,lp28ea37dfcer182,lp28ea37dfcer205,lp28ea37dfcer206,lp28ea37dfcer207,lp28ea37dfcer173],[4,4097257224,116249485180,72984740612,9182973504,400,2180482356,4871840716,41566161148,2180482356,2407822276,3268603884,38297625260,10831734964,66162010908,9966980019,226644016,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer142,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer204,lp28ea37dfcer111,lp28ea37dfcer112,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer171,lp28ea37dfcer181,lp28ea37dfcer182,lp28ea37dfcer205,lp28ea37dfcer208,lp28ea37dfcer172,lp28ea37dfcer173],[4,4097257224,116249485180,72984740612,9182973504,400,2180482356,4871840716,41566161148,2180482356,2407822276,3268603884,38297625260,10831734964,66162010908,9966980019,226644016,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer112,lp28ea37dfcer108,lp28ea37dfcer185,lp28ea37dfcer106,lp28ea37dfcer209,lp28ea37dfcer210,lp28ea37dfcer211,lp28ea37dfcer192],[2,1203911138,4871806718,2797240364,1014528555,5606015307,200,1090241178,2435920358,4410200752,33335845576,50830640092,1060021799,2048628612,113322008,17795840965,17795840965,1856387206]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer112,lp28ea37dfcer108,lp28ea37dfcer185,lp28ea37dfcer212,lp28ea37dfcer213,lp28ea37dfcer210,lp28ea37dfcer214,lp28ea37dfcer197],[2,1203911138,4871806718,2797240364,1014528555,5606015307,200,1090241178,2435920358,4410200752,33335845576,50830640092,1060021799,2048628612,113322008,17795840965,17795840965,1856387206]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer112,lp28ea37dfcer185,lp28ea37dfcer187,lp28ea37dfcer212,lp28ea37dfcer189,lp28ea37dfcer210,lp28ea37dfcer215,lp28ea37dfcer197],[2,1203911138,4871806718,2797240364,1014528555,5606015307,200,1090241178,2435920358,4410200752,33335845576,1060021799,20352723768,2048628612,113322008,17795840965,17795840965,1856387206]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer54,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer201,lp28ea37dfcer108,lp28ea37dfcer171,lp28ea37dfcer216,lp28ea37dfcer217,lp28ea37dfcer218,lp28ea37dfcer159,lp28ea37dfcer106,lp28ea37dfcer219,lp28ea37dfcer173],[12,7223466828,179183172210,171666086426,14845900638,1200,6541447068,14615522148,48107608216,158467980124,62953712842,92184553150,60810532090,-140292161366,36697180973,12291771672,679932048,11138323236]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer220,lp28ea37dfcer108,lp28ea37dfcer218,lp28ea37dfcer191,lp28ea37dfcer161,lp28ea37dfcer192,lp28ea37dfcer194,lp28ea37dfcer221,lp28ea37dfcer222],[4,2407822276,4097257224,9743613436,34067826272,18385773480,27568746984,400,2180482356,57851289648,44714589096,-42710018316,8178358185,226644016,3712774412,9725000064,4871840716,42710018316]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer99,lp28ea37dfcer204,lp28ea37dfcer171,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer191,lp28ea37dfcer161,lp28ea37dfcer192,lp28ea37dfcer223,lp28ea37dfcer224,lp28ea37dfcer195,lp28ea37dfcer225],[4,2407822276,4097257224,213886391644,9182973504,400,4871840716,2180482356,173890250960,66162010908,173029469352,-9966980019,226644016,3712774412,-53890262960,63981528552,57851289648,181453382040]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer201,lp28ea37dfcer108,lp28ea37dfcer216,lp28ea37dfcer218,lp28ea37dfcer226,lp28ea37dfcer106,lp28ea37dfcer129,lp28ea37dfcer227],[12,7223466828,50791606424,22181032084,18932608024,135179767172,2683794220,1200,6541447068,14615522148,48107608216,134143767288,80022446732,-128130054948,24535074555,12291771672,679932048,11138323236]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer142,lp28ea37dfcer200,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer201,lp28ea37dfcer108,lp28ea37dfcer218,lp28ea37dfcer196,lp28ea37dfcer109,lp28ea37dfcer197,lp28ea37dfcer228,lp28ea37dfcer229],[6,3611733414,6145885836,14615420154,155946177892,19334663128,13774460256,600,3270723534,7307761074,24053804108,25718763168,-43388467236,17436677337,339966024,5569161618,103382801190,317332818472]⟩]
private theorem lp28ea37dfcek14:FQ.allOk 17 lp28ea37dfcec14=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec15:List FQ.C:=[⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer196,lp28ea37dfcer109,lp28ea37dfcer197,lp28ea37dfcer198,lp28ea37dfcer195,lp28ea37dfcer194,lp28ea37dfcer230],[4,2407822276,4097257224,128100121484,107591093720,9182973504,400,2180482356,4871840716,39996222636,120697892808,-5606015307,226644016,3712774412,137843734920,57851289648,119999988000,39996222636]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer108,lp28ea37dfcer218,lp28ea37dfcer196,lp28ea37dfcer109,lp28ea37dfcer197,lp28ea37dfcer198,lp28ea37dfcer195,lp28ea37dfcer194,lp28ea37dfcer231],[20,12039111380,20486286120,199569971668,82185253964,128100121484,2000,10902411780,24359203580,165111264864,-184319251272,36019984207,1133220080,18563872060,48718067180,289256448240,87599454064,184319251272]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer54,lp28ea37dfcer142,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer99,lp28ea37dfcer204,lp28ea37dfcer108,lp28ea37dfcer218,lp28ea37dfcer196,lp28ea37dfcer109,lp28ea37dfcer197,lp28ea37dfcer195,lp28ea37dfcer232],[4,2407822276,4097257224,456468137800,354198636700,14802414364,161779204920,170962178424,400,4871840716,2180482356,403838594472,-222272021004,75514109193,226644016,3712774412,57851289648,224452503360]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer171,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer196,lp28ea37dfcer109,lp28ea37dfcer197,lp28ea37dfcer198,lp28ea37dfcer195,lp28ea37dfcer223,lp28ea37dfcer224],[4,2407822276,4097257224,235691215204,9182973504,400,2180482356,4871840716,128100121484,39996222636,120697892808,-5606015307,226644016,3712774412,137843734920,57851289648,-8100133484,39996222636]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer220,lp28ea37dfcer112,lp28ea37dfcer108,lp28ea37dfcer218,lp28ea37dfcer196,lp28ea37dfcer109,lp28ea37dfcer197,lp28ea37dfcer221,lp28ea37dfcer222],[4,2407822276,4097257224,9743613436,34067826272,18385773480,27568746984,400,2180482356,48126289584,9725000064,44714589096,-42710018316,8178358185,226644016,3712774412,4871840716,42710018316]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer204,lp28ea37dfcer112,lp28ea37dfcer201,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer236,lp28ea37dfcer237],[108,65011201452,1095128253207,247940284608,10800,25988098779,129957321804,367726083454,959487439942,1032152279770,2919143478800,445707207700,2808724921992,-532187859177,110625945048,6119388432,32884924833,100244909124]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer135,lp28ea37dfcer238,lp28ea37dfcer237,lp28ea37dfcer239,lp28ea37dfcer194,lp28ea37dfcer240,lp28ea37dfcer241,lp28ea37dfcer242],[2,1203911138,4591486752,200,14462822412,26897773430,74148270628,-11252366539,2048628612,113322008,12026902054,26897773430,1856387206,104747158396,33102220570,48923740142,1090241178,33797435542]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer200,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer187,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer135,lp28ea37dfcer243,lp28ea37dfcer235,lp28ea37dfcer237,lp28ea37dfcer194,lp28ea37dfcer244,lp28ea37dfcer240,lp28ea37dfcer245],[21,12641066949,285390168487,134488867150,48210610896,2100,151859635326,213703599564,21510600426,1189881084,126282471567,13448886715,23063461848,19492065663,629999937000,15450241061,234236197948,747935637439]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer135,lp28ea37dfcer246,lp28ea37dfcer243,lp28ea37dfcer237,lp28ea37dfcer194,lp28ea37dfcer247],[4,2407822276,26302852652,61800964244,9182973504,400,28925644824,47254140768,135213729072,-16508427087,4097257224,226644016,24053804108,36351728988,1090241178,3712774412,119999988000,72398195076]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer135,lp28ea37dfcer238,lp28ea37dfcer243,lp28ea37dfcer237,lp28ea37dfcer239,lp28ea37dfcer194,lp28ea37dfcer248,lp28ea37dfcer240],[72,43340800968,165293523072,7200,520661606832,782433947999,2297565951646,-269895453236,73750630032,4079592288,432968473944,613446770289,16898717771,66829939416,2368304127263,1546553013711,5451246866,1051508498730]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer135,lp28ea37dfcer246,lp28ea37dfcer237,lp28ea37dfcer194,lp28ea37dfcer248,lp28ea37dfcer247],[4,2407822276,48107676212,107591093720,9182973504,400,28925644824,19998111318,80701670172,-5606015307,4097257224,226644016,24053804108,19998111318,3712774412,119999988000,2180482356,77849400966]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer99,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer243,lp28ea37dfcer237,lp28ea37dfcer223,lp28ea37dfcer224,lp28ea37dfcer195],[4,2407822276,9743613436,1316503564,9182973504,400,4871840716,23121409076,60484460680,86948265688,-16508427087,4097257224,226644016,1090241178,3712774412,-121937854720,12218997296,57851289648]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer200,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer135,lp28ea37dfcer249,lp28ea37dfcer194,lp28ea37dfcer237,lp28ea37dfcer19,lp28ea37dfcer245],[4,2407822276,53353260556,114593584868,7120821264,400,28925644824,-18023233044,4658981448,14350054503,4097257224,226644016,24053804108,1090241178,141804811560,3712774412,9182973504,123433926360]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer235,lp28ea37dfcer106,lp28ea37dfcer207,lp28ea37dfcer135,lp28ea37dfcer250,lp28ea37dfcer251,lp28ea37dfcer237],[4,2407822276,20645988208,50214732148,9182973504,400,28925644824,170214720148,77338561464,206871630084,145094461848,-27410838867,4097257224,226644016,24053804108,36046466088,2180482356,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer204,lp28ea37dfcer112,lp28ea37dfcer201,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer187,lp28ea37dfcer208,lp28ea37dfcer252,lp28ea37dfcer236,lp28ea37dfcer173],[108,65011201452,110625945048,1095128253207,247940284608,10800,25988098779,129957321804,367726083454,959487439942,1032152279770,2919143478800,445707207700,2808724921992,532187859177,6119388432,32884924833,100244909124]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer171,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer187,lp28ea37dfcer208,lp28ea37dfcer252,lp28ea37dfcer135,lp28ea37dfcer246,lp28ea37dfcer238,lp28ea37dfcer243,lp28ea37dfcer173],[4,2407822276,4097257224,84807694292,9182973504,400,28925644824,3318718884,23121409076,48265463384,86948265688,16508427087,226644016,24053804108,3791887424,8427109872,1090241178,3712774412]⟩]
private theorem lp28ea37dfcek15:FQ.allOk 17 lp28ea37dfcec15=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec16:List FQ.C:=[⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer200,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer208,lp28ea37dfcer252,lp28ea37dfcer135,lp28ea37dfcer253,lp28ea37dfcer249,lp28ea37dfcer194,lp28ea37dfcer173],[4,2407822276,4097257224,39243590930,7120821264,9182973504,400,28925644824,41144642120,105410693316,86948265688,16508427087,226644016,24053804108,9011657498,1090241178,150816469058,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer208,lp28ea37dfcer252,lp28ea37dfcer135,lp28ea37dfcer250,lp28ea37dfcer251,lp28ea37dfcer173],[4,2407822276,4097257224,20645988208,50214732148,9182973504,400,28925644824,170214720148,77338561464,206871630084,145094461848,27410838867,226644016,24053804108,36046466088,2180482356,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer204,lp28ea37dfcer112,lp28ea37dfcer201,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer187,lp28ea37dfcer172,lp28ea37dfcer254,lp28ea37dfcer236,lp28ea37dfcer173],[108,65011201452,110625945048,1095128253207,247940284608,10800,25988098779,129957321804,367726083454,959487439942,1032152279770,2919143478800,445707207700,2808724921992,6119388432,532187859177,32884924833,100244909124]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer171,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer187,lp28ea37dfcer172,lp28ea37dfcer254,lp28ea37dfcer135,lp28ea37dfcer246,lp28ea37dfcer238,lp28ea37dfcer243,lp28ea37dfcer173],[4,2407822276,4097257224,84807694292,9182973504,400,28925644824,3318718884,23121409076,48265463384,86948265688,226644016,16508427087,24053804108,3791887424,8427109872,1090241178,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer200,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer172,lp28ea37dfcer254,lp28ea37dfcer135,lp28ea37dfcer253,lp28ea37dfcer249,lp28ea37dfcer194,lp28ea37dfcer173],[4,2407822276,4097257224,39243590930,7120821264,9182973504,400,28925644824,41144642120,105410693316,86948265688,226644016,16508427087,24053804108,9011657498,1090241178,150816469058,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer187,lp28ea37dfcer172,lp28ea37dfcer254,lp28ea37dfcer135,lp28ea37dfcer250,lp28ea37dfcer251,lp28ea37dfcer173],[4,2407822276,4097257224,20645988208,50214732148,9182973504,400,28925644824,170214720148,77338561464,206871630084,145094461848,226644016,27410838867,24053804108,36046466088,2180482356,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer201,lp28ea37dfcer216,lp28ea37dfcer218,lp28ea37dfcer255,lp28ea37dfcer175,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer256],[12,12291771672,50791606424,22181032084,18932608024,135179767172,2683794220,1200,6541447068,14615522148,48107608216,80022446732,-128130054948,-141367234116,-7223466828,679932048,11138323236,24535074555]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer201,lp28ea37dfcer216,lp28ea37dfcer218,lp28ea37dfcer255,lp28ea37dfcer175,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer257,lp28ea37dfcer106],[12,50791606424,22181032084,18932608024,135179767172,2683794220,1200,6541447068,14615522148,48107608216,80022446732,-128130054948,-141367234116,-7223466828,679932048,11138323236,24535074555,12291771672]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer25,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer204,lp28ea37dfcer112,lp28ea37dfcer201,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer255,lp28ea37dfcer175,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer258,lp28ea37dfcer236],[108,110625945048,1095128253207,247940284608,10800,25988098779,129957321804,367726083454,959487439942,1032152279770,2919143478800,445707207700,2743713720540,-65011201452,6119388432,100244909124,532187859177,32884924833]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer171,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer255,lp28ea37dfcer175,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer258,lp28ea37dfcer135,lp28ea37dfcer246,lp28ea37dfcer238,lp28ea37dfcer243],[4,4097257224,84807694292,9182973504,400,28925644824,3318718884,23121409076,48265463384,84540443412,-2407822276,226644016,3712774412,16508427087,24053804108,3791887424,8427109872,1090241178]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer131,lp28ea37dfcer200,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer255,lp28ea37dfcer175,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer258,lp28ea37dfcer135,lp28ea37dfcer253,lp28ea37dfcer249,lp28ea37dfcer194],[4,4097257224,39243590930,7120821264,9182973504,400,28925644824,41144642120,105410693316,84540443412,-2407822276,226644016,3712774412,16508427087,24053804108,9011657498,1090241178,150816469058]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer54,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer111,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer255,lp28ea37dfcer175,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer258,lp28ea37dfcer135,lp28ea37dfcer250,lp28ea37dfcer251],[4,4097257224,20645988208,50214732148,9182973504,400,28925644824,170214720148,77338561464,206871630084,142686639572,-2407822276,226644016,3712774412,27410838867,24053804108,36046466088,2180482356]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer111,lp28ea37dfcer201,lp28ea37dfcer216,lp28ea37dfcer218,lp28ea37dfcer176,lp28ea37dfcer177,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer259],[12,12291771672,50791606424,22181032084,18932608024,135179767172,2683794220,1200,6541447068,14615522148,48107608216,80022446732,-128130054948,-138959411840,2407822276,679932048,11138323236,24535074555]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer201,lp28ea37dfcer233,lp28ea37dfcer216,lp28ea37dfcer234,lp28ea37dfcer176,lp28ea37dfcer177,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer260,lp28ea37dfcer106],[96,1213113008856,5252090994,153658548954,9600,52331576544,116924177184,284280113808,557570355120,197854269396,35992453068,390956337198,146988506864,19262578208,5439456384,89106585888,-39718866357,98334173376]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer142,lp28ea37dfcer200,lp28ea37dfcer96,lp28ea37dfcer105,lp28ea37dfcer99,lp28ea37dfcer204,lp28ea37dfcer201,lp28ea37dfcer171,lp28ea37dfcer233,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer176,lp28ea37dfcer177,lp28ea37dfcer129,lp28ea37dfcer227,lp28ea37dfcer261],[84,86042401704,589080472596,6732360948,192842443584,8400,102308655036,45790129476,404959027536,326304061116,485129813796,1089488182380,299914046688,1059561995968,16854755932,4759524336,77968262652,209306580399]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer165,lp28ea37dfcer134,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer233,lp28ea37dfcer216,lp28ea37dfcer218,lp28ea37dfcer234,lp28ea37dfcer178,lp28ea37dfcer179,lp28ea37dfcer129,lp28ea37dfcer227],[2,2048628612,2583927436,20482656562,5146720617,1473823245,200,1090241178,2435920358,9641881608,3323542092,4132192062,-3803447394,6983512791,548339388,1203911138,113322008,1856387206]⟩]
private theorem lp28ea37dfcek16:FQ.allOk 17 lp28ea37dfcec16=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec17:List FQ.C:=[⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer108,lp28ea37dfcer185,lp28ea37dfcer106,lp28ea37dfcer209,lp28ea37dfcer262,lp28ea37dfcer263,lp28ea37dfcer192],[4,2407822276,9743613436,34067826272,9558763152,23426255100,2029057110,11212030614,400,2180482356,4871840716,19283763216,44714589096,16356716370,4097257224,226644016,10677504579,10677504579,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer108,lp28ea37dfcer185,lp28ea37dfcer212,lp28ea37dfcer213,lp28ea37dfcer262,lp28ea37dfcer264,lp28ea37dfcer197],[4,2407822276,9743613436,34067826272,9558763152,23426255100,2029057110,11212030614,400,2180482356,4871840716,19283763216,44714589096,16356716370,4097257224,226644016,10677504579,10677504579,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer108,lp28ea37dfcer185,lp28ea37dfcer212,lp28ea37dfcer189,lp28ea37dfcer262,lp28ea37dfcer265,lp28ea37dfcer197],[4,2407822276,9743613436,34067826272,9558763152,23426255100,2029057110,11212030614,400,2180482356,4871840716,19283763216,44714589096,16356716370,4097257224,226644016,10677504579,10677504579,3712774412]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer94,lp28ea37dfcer25,lp28ea37dfcer95,lp28ea37dfcer96,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer155,lp28ea37dfcer201,lp28ea37dfcer101,lp28ea37dfcer185,lp28ea37dfcer186,lp28ea37dfcer266,lp28ea37dfcer187,lp28ea37dfcer189,lp28ea37dfcer262,lp28ea37dfcer190],[2,1203911138,22884956841,1990939040,2967349525,1624137227,200,1090241178,2435920358,529705238,8194514448,4342101480,3791526615,15071412092,2048628612,3963694872,113322008,2048628612,1856387206]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer100,lp28ea37dfcer112,lp28ea37dfcer167,lp28ea37dfcer185,lp28ea37dfcer267,lp28ea37dfcer174,lp28ea37dfcer268,lp28ea37dfcer269,lp28ea37dfcer210,lp28ea37dfcer215,lp28ea37dfcer270],[2,4871806718,2797240364,1014528555,5606015307,200,1090241178,2435920358,4410200752,33335845576,1203911138,1060021799,2048628612,5256663562,1856387206,113322008,17455874941,11694471917,339966024]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer25,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer101,lp28ea37dfcer167,lp28ea37dfcer171,lp28ea37dfcer185,lp28ea37dfcer186,lp28ea37dfcer174,lp28ea37dfcer268,lp28ea37dfcer269,lp28ea37dfcer210,lp28ea37dfcer271,lp28ea37dfcer272,lp28ea37dfcer270],[4,62984164410,2029057110,11212030614,400,2180482356,4871840716,57851289648,2407822276,48107676212,2120043598,9282007470,10513327124,3712774412,226644016,1345101323,4097257224,6080447501,679932048]⟩]
private theorem lp28ea37dfcek17:FQ.allOk 18 lp28ea37dfcec17=true:=by decide +kernel
@[reducible] private noncomputable def lp28ea37dfcec18:List FQ.C:=[⟨[lp28ea37dfcer164,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer185,lp28ea37dfcer106,lp28ea37dfcer266,lp28ea37dfcer174,lp28ea37dfcer273,lp28ea37dfcer274,lp28ea37dfcer262,lp28ea37dfcer275],[4,9743613436,34067826272,9558763152,23426255100,2029057110,11212030614,400,2180482356,4871840716,19283763216,2407822276,16356716370,1525233517,2572023707,47122411372,3712774412,226644016,9997572531,679932048]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer54,lp28ea37dfcer200,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer185,lp28ea37dfcer266,lp28ea37dfcer276,lp28ea37dfcer174,lp28ea37dfcer273,lp28ea37dfcer274,lp28ea37dfcer262,lp28ea37dfcer277],[14,34102647026,113136457884,21253802896,72840491748,7101699885,39242107149,1400,7631688246,17051442506,67493171256,8427377966,54198040261,9093994867,5246405417,177130307938,12994710442,793254056,35083415751,7626167585]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer131,lp28ea37dfcer25,lp28ea37dfcer142,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer111,lp28ea37dfcer201,lp28ea37dfcer167,lp28ea37dfcer185,lp28ea37dfcer266,lp28ea37dfcer174,lp28ea37dfcer278,lp28ea37dfcer269,lp28ea37dfcer277,lp28ea37dfcer279,lp28ea37dfcer262],[2,4871806718,20209121700,11042295640,1014528555,5606015307,200,1090241178,2304665762,131254596,9554378544,1203911138,4244814647,2048628612,14811042106,1856387206,113322008,9833858845,6121084433,2388594636]⟩,⟨[lp28ea37dfcer164,lp28ea37dfcer25,lp28ea37dfcer200,lp28ea37dfcer95,lp28ea37dfcer36,lp28ea37dfcer166,lp28ea37dfcer105,lp28ea37dfcer98,lp28ea37dfcer99,lp28ea37dfcer201,lp28ea37dfcer101,lp28ea37dfcer167,lp28ea37dfcer185,lp28ea37dfcer186,lp28ea37dfcer266,lp28ea37dfcer174,lp28ea37dfcer278,lp28ea37dfcer269,lp28ea37dfcer277,lp28ea37dfcer262],[30,248057823120,23046487630,3242994221,8731939883,77604241163,3000,16353617670,36538805370,120269190530,73077100770,18058667070,63672219705,107312437999,30729429180,222165631590,27845808090,1699830120,55691616180,35828919540]⟩]
private theorem lp28ea37dfcek18:FQ.allOk 19 lp28ea37dfcec18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x145:MixRules62 .psi 256 ⟨29193516806,26897773430,-29999997000,5606015307,18855862764,-24461862071,-4393040352,0,601955569,22025958712,545120589,1217960179,-10176361884,100,1024314306,0,56661004⟩ 928193603:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp28ea37dfcek8 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp28ea37dfcek8 1 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp28ea37dfcek6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 15 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 3 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 5 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 3 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi ut ez ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 8 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 12 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 4 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp28ea37dfcek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp28ea37dfcek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp28ea37dfcek6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp28ea37dfcek6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp28ea37dfcek8 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp28ea37dfcek8 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp28ea37dfcek8 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv uk cm hg z0x1 d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp28ea37dfcek0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 11 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp28ea37dfcek0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp28ea37dfcek2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 12 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie ef gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp28ea37dfcek2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp28ea37dfcek2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 5 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 6 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 7 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp28ea37dfcek17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp28ea37dfcek1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp28ea37dfcek17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp28ea37dfcek1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp28ea37dfcek17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp28ea37dfcek1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp28ea37dfcek17 3 ζ h.q.hc h.q.hi h.q.hs h.bi h.so h.cz h.pay.pos h.pay.pole.1 re av ue hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 13 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos ut uk ur ue hs rv g0x0 wax0 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp28ea37dfcek18 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp28ea37dfcek18 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp28ea37dfcek18 2 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp28ea37dfcek17 4 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp28ea37dfcek18 3 ζ h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs rv lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp28ea37dfcek17 5 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ue cm ie hs rv g0x0 y2 y d0x0 d1x0 d1x1 d2x0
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
   ·exact False.elim (FQ.f8 lp28ea37dfcek6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp28ea37dfcek6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 11 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp28ea37dfcek7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lp28ea37dfcek7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d2x0 d3x1 d3x2
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp28ea37dfcek5 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x1 d2x0 d2x1 d2x5 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp28ea37dfcek6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp28ea37dfcek7 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek14 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos ut av hg high.eq wax0 wax2 d0x2 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lp28ea37dfcek1 3 d2x0 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp28ea37dfcek13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax2 d0x2 d2x0 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp28ea37dfcek5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f5 lp28ea37dfcek4 0 h.q.ha hg high.eq d0x1 d2x0 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (825) with d5x0|d5x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·rcases step53 p (798) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lp28ea37dfcek7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d6x0 d7x0)
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 6 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d3x0 d4x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 7 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x3 d1x0 d1x2 d4x0 d5x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d4x0 d6x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 9 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d4x0 d4x1 d4x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact False.elim (FQ.f8 lp28ea37dfcek6 6 lm high.eq g0x0 wax0 d0x1 d1x0 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d3x0 d5x0
        ·exact False.elim (FQ.f3 lp28ea37dfcek2 4 h.q.he.2 d0x1 d1x0 d4x0)
       ·exact False.elim (FQ.f4 lp28ea37dfcek3 0 h.q.he.2 h.bi d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lp28ea37dfcek5 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek15 15 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp28ea37dfcek5 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 3 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp28ea37dfcek5 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp28ea37dfcek0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 8 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 9 ζ h.q.hL h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 10 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lp28ea37dfcek5 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 11 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 11 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 13 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 14 ζ h.q.hL h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp28ea37dfcek16 15 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x145

section ProofsLocalPay72PriceProofG25663x262tr1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpcfe5df6746r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpcfe5df6746r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpcfe5df6746r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lpcfe5df6746r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lpcfe5df6746r4:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lpcfe5df6746r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpcfe5df6746r6:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def lpcfe5df6746r7:FQ.R:=.le (.v 1) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r8:FQ.R:=.le (.v 1) (.mul (3) (.k 512))
private noncomputable def lpcfe5df6746r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpcfe5df6746r10:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpcfe5df6746r11:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpcfe5df6746r12:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpcfe5df6746r13:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lpcfe5df6746r14:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcfe5df6746r15:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpcfe5df6746r16:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpcfe5df6746r17:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpcfe5df6746r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def lpcfe5df6746r19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r20:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpcfe5df6746r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpcfe5df6746r22:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpcfe5df6746r23:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpcfe5df6746r24:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpcfe5df6746r25:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpcfe5df6746r26:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpcfe5df6746r27:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpcfe5df6746r28:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lpcfe5df6746r29:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpcfe5df6746r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lpcfe5df6746r31:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpcfe5df6746r32:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpcfe5df6746r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lpcfe5df6746r34:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpcfe5df6746r35:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpcfe5df6746r36:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpcfe5df6746r37:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpcfe5df6746r38:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpcfe5df6746r39:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpcfe5df6746r40:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpcfe5df6746r41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpcfe5df6746r42:FQ.R:=.eq (.v 5) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lpcfe5df6746r44:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpcfe5df6746r45:FQ.R:=.eq (.v 4) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r46:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpcfe5df6746r47:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lpcfe5df6746r48:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcfe5df6746r49:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpcfe5df6746r50:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpcfe5df6746r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lpcfe5df6746r52:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpcfe5df6746r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r54:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpcfe5df6746r55:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpcfe5df6746r56:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpcfe5df6746r57:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcfe5df6746r58:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lpcfe5df6746r59:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpcfe5df6746r60:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpcfe5df6746r61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lpcfe5df6746r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lpcfe5df6746r63:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 0)) (.v 5)
private noncomputable def lpcfe5df6746r64:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 7)))) (.add (.mul (3) (.sub (.v 4) (.v 3))) (.v 0))
private noncomputable def lpcfe5df6746r65:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 7)) (.v 4)) (.v 6))
private noncomputable def lpcfe5df6746r66:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 7)) (.mul (4) (.v 6))) (.mul (2) (.v 0))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lpcfe5df6746r67:FQ.R:=.eq (.v 7) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r68:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 1) (.v 6)) (.v 2)))
private noncomputable def lpcfe5df6746r69:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lpcfe5df6746r70:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpcfe5df6746r71:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpcfe5df6746r72:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpcfe5df6746r73:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def lpcfe5df6746r74:FQ.R:=.le (.v 7) (.k 724)
private noncomputable def lpcfe5df6746r75:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpcfe5df6746r76:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpcfe5df6746r77:FQ.R:=.eq (.v 1) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r78:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5)))
private noncomputable def lpcfe5df6746r79:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lpcfe5df6746r80:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpcfe5df6746r81:FQ.R:=.le (.v 6) (.k 725)
private noncomputable def lpcfe5df6746r82:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpcfe5df6746r83:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpcfe5df6746r84:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lpcfe5df6746r85:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpcfe5df6746r86:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lpcfe5df6746r87:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lpcfe5df6746r88:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcfe5df6746r89:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpcfe5df6746r90:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpcfe5df6746r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lpcfe5df6746r92:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lpcfe5df6746r93:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpcfe5df6746r94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (36480065633) (.sub (.v 0) (.v 1))) (.mul (32301767353) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (6728575764) (.v 3))) (.mul (25641875379) (.sub (.v 4) (.v 5)))) (.mul (-32370450744) (.v 6))) (.mul (-5376913569) (.sub (.v 7) (.v 5)))) (.mul (698020635) (.v 8))) (.mul (794500052) (.v 9))) (.mul (1182670270) (.v 10))) (.mul (10) (.v 11))) (.mul (1403691385) (.v 12))) (.mul (71441665) (.v 13))) (.mul (1344228392) (.v 14))) (.k 0)
private noncomputable def lpcfe5df6746r95:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpcfe5df6746r96:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpcfe5df6746r97:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpcfe5df6746r98:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpcfe5df6746r99:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpcfe5df6746r100:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpcfe5df6746r101:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpcfe5df6746r102:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcfe5df6746r103:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpcfe5df6746r104:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpcfe5df6746r105:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpcfe5df6746r106:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpcfe5df6746r107:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpcfe5df6746r108:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpcfe5df6746r109:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lpcfe5df6746r110:FQ.R:=.le (.mul (0) (.k 512)) (.v 14)
private noncomputable def lpcfe5df6746r111:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lpcfe5df6746r112:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpcfe5df6746r113:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpcfe5df6746r114:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpcfe5df6746r115:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpcfe5df6746r116:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpcfe5df6746r117:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpcfe5df6746r118:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lpcfe5df6746r119:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lpcfe5df6746r120:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lpcfe5df6746r121:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lpcfe5df6746r122:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lpcfe5df6746r123:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpcfe5df6746r124:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpcfe5df6746r125:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpcfe5df6746r126:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpcfe5df6746r127:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lpcfe5df6746r128:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcfe5df6746r129:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def lpcfe5df6746r130:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 258))
private noncomputable def lpcfe5df6746r131:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpcfe5df6746r132:FQ.R:=.le (.mul (4) (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcfe5df6746r133:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpcfe5df6746r134:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpcfe5df6746r135:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpcfe5df6746r136:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpcfe5df6746r137:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpcfe5df6746r138:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpcfe5df6746r139:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpcfe5df6746r140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcfe5df6746r141:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpcfe5df6746r142:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcfe5df6746r143:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpcfe5df6746r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpcfe5df6746r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcfe5df6746r146:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcfe5df6746r147:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcfe5df6746r148:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpcfe5df6746r149:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcfe5df6746r150:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpcfe5df6746r151:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcfe5df6746r152:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcfe5df6746r153:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcfe5df6746r154:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcfe5df6746r155:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcfe5df6746r156:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lpcfe5df6746r157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcfe5df6746r158:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcfe5df6746r159:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpcfe5df6746r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpcfe5df6746r161:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpcfe5df6746r162:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r163:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def lpcfe5df6746r164:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcfe5df6746r165:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (36480065633) (.sub (.v 0) (.v 1))) (.mul (32301767353) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (6728575764) (.v 3))) (.mul (25641875379) (.sub (.v 4) (.v 5)))) (.mul (-32370450744) (.v 6))) (.mul (-5376913569) (.sub (.v 7) (.v 5)))) (.mul (698020635) (.v 8))) (.mul (120) (.v 6))) (.mul (794500052) (.v 9))) (.mul (1182670270) (.v 10))) (.mul (-13894460690) (.v 11))) (.mul (10) (.v 12))) (.mul (1403691385) (.v 13))) (.mul (71441665) (.v 14))) (.mul (1344228392) (.v 15))) (.k 0)
private noncomputable def lpcfe5df6746r166:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcfe5df6746r167:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lpcfe5df6746r168:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpcfe5df6746r169:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lpcfe5df6746r170:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lpcfe5df6746r171:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpcfe5df6746r172:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lpcfe5df6746r173:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpcfe5df6746r174:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lpcfe5df6746r175:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lpcfe5df6746r176:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpcfe5df6746r177:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lpcfe5df6746r178:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpcfe5df6746r179:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lpcfe5df6746r180:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lpcfe5df6746r181:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lpcfe5df6746r182:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lpcfe5df6746r183:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpcfe5df6746r184:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpcfe5df6746r185:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpcfe5df6746r186:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpcfe5df6746r187:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcfe5df6746r188:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpcfe5df6746r189:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpcfe5df6746r190:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpcfe5df6746r191:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcfe5df6746r192:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lpcfe5df6746r193:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lpcfe5df6746r194:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lpcfe5df6746r195:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpcfe5df6746r196:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpcfe5df6746r197:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpcfe5df6746r198:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpcfe5df6746r199:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpcfe5df6746r200:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpcfe5df6746r201:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpcfe5df6746r202:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpcfe5df6746r203:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcfe5df6746r204:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcfe5df6746r205:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpcfe5df6746r206:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lpcfe5df6746r207:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpcfe5df6746r208:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lpcfe5df6746r209:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def lpcfe5df6746r210:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lpcfe5df6746r211:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r212:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lpcfe5df6746r213:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lpcfe5df6746r214:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpcfe5df6746r215:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpcfe5df6746r216:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lpcfe5df6746r217:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lpcfe5df6746r218:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpcfe5df6746r219:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpcfe5df6746r220:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpcfe5df6746r221:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpcfe5df6746r222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lpcfe5df6746r223:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpcfe5df6746r224:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lpcfe5df6746r225:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lpcfe5df6746r226:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpcfe5df6746r227:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcfe5df6746r228:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpcfe5df6746r229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lpcfe5df6746r230:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcfe5df6746r231:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lpcfe5df6746r232:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 174))
private noncomputable def lpcfe5df6746r233:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpcfe5df6746r234:FQ.R:=.le (.mul (4) (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcfe5df6746r235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpcfe5df6746r236:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpcfe5df6746r237:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpcfe5df6746r238:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lpcfe5df6746r239:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lpcfe5df6746r240:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lpcfe5df6746r241:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lpcfe5df6746r242:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcfe5df6746r243:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcfe5df6746r244:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpcfe5df6746r245:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpcfe5df6746r246:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpcfe5df6746r247:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcfe5df6746r248:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r249:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 512))
private noncomputable def lpcfe5df6746r250:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 512))
private noncomputable def lpcfe5df6746r251:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcfe5df6746r252:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcfe5df6746r253:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 88))
private noncomputable def lpcfe5df6746r254:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpcfe5df6746r255:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 86))
private noncomputable def lpcfe5df6746r256:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lpcfe5df6746r257:FQ.R:=.le (.v 3) (.k 725)
private noncomputable def lpcfe5df6746r258:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 3)
private noncomputable def lpcfe5df6746r259:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 10)
private noncomputable def lpcfe5df6746r260:FQ.R:=.le (.add (.k 724) (.k 1)) (.v 3)
private noncomputable def lpcfe5df6746r261:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcfe5df6746r262:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lpcfe5df6746r263:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lpcfe5df6746r264:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lpcfe5df6746r265:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpcfe5df6746r266:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 512))
private noncomputable def lpcfe5df6746r267:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 512))
private noncomputable def lpcfe5df6746r268:FQ.R:=.le (.mul (17) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcfe5df6746r269:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpcfe5df6746r270:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lpcfe5df6746r271:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lpcfe5df6746r272:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lpcfe5df6746r273:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lpcfe5df6746r274:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lpcfe5df6746r275:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpcfe5df6746c0:List FQ.C:=[⟨[lpcfe5df6746r0,lpcfe5df6746r1],[1,1]⟩,⟨[lpcfe5df6746r1,lpcfe5df6746r0],[1,1]⟩,⟨[lpcfe5df6746r2,lpcfe5df6746r3],[1,1]⟩]
private theorem lpcfe5df6746k0:FQ.allOk 1 lpcfe5df6746c0=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c1:List FQ.C:=[⟨[lpcfe5df6746r4,lpcfe5df6746r5,lpcfe5df6746r6],[4,1,1]⟩,⟨[lpcfe5df6746r4,lpcfe5df6746r5,lpcfe5df6746r7],[4,1,1]⟩,⟨[lpcfe5df6746r4,lpcfe5df6746r5,lpcfe5df6746r8],[4,1,1]⟩,⟨[lpcfe5df6746r9,lpcfe5df6746r10,lpcfe5df6746r11],[1,1,1]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r13,lpcfe5df6746r14],[2,1,1]⟩]
private theorem lpcfe5df6746k1:FQ.allOk 2 lpcfe5df6746c1=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c2:List FQ.C:=[⟨[lpcfe5df6746r15,lpcfe5df6746r16],[1,1]⟩,⟨[lpcfe5df6746r17,lpcfe5df6746r18],[1,1]⟩,⟨[lpcfe5df6746r19,lpcfe5df6746r20],[1,1]⟩,⟨[lpcfe5df6746r20,lpcfe5df6746r19],[1,1]⟩,⟨[lpcfe5df6746r9,lpcfe5df6746r21,lpcfe5df6746r22,lpcfe5df6746r23],[3,1,1,2]⟩]
private theorem lpcfe5df6746k2:FQ.allOk 3 lpcfe5df6746c2=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c3:List FQ.C:=[⟨[lpcfe5df6746r9,lpcfe5df6746r24,lpcfe5df6746r25,lpcfe5df6746r26,lpcfe5df6746r27],[3,2,1,1,2]⟩]
private theorem lpcfe5df6746k3:FQ.allOk 4 lpcfe5df6746c3=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c4:List FQ.C:=[⟨[lpcfe5df6746r9,lpcfe5df6746r28,lpcfe5df6746r29,lpcfe5df6746r30,lpcfe5df6746r31,lpcfe5df6746r32,lpcfe5df6746r33],[10,12,-6,1,-6,2,10]⟩,⟨[lpcfe5df6746r9,lpcfe5df6746r34,lpcfe5df6746r35,lpcfe5df6746r36,lpcfe5df6746r37,lpcfe5df6746r38],[2,1,1,1,-3,1]⟩,⟨[lpcfe5df6746r9,lpcfe5df6746r34,lpcfe5df6746r39,lpcfe5df6746r40,lpcfe5df6746r41,lpcfe5df6746r42,lpcfe5df6746r43],[5,3,3,3,1,-4,6]⟩,⟨[lpcfe5df6746r9,lpcfe5df6746r34,lpcfe5df6746r39,lpcfe5df6746r44,lpcfe5df6746r45,lpcfe5df6746r46,lpcfe5df6746r47],[5,3,3,1,-4,3,6]⟩]
private theorem lpcfe5df6746k4:FQ.allOk 6 lpcfe5df6746c4=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c5:List FQ.C:=[⟨[lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r39,lpcfe5df6746r40,lpcfe5df6746r48,lpcfe5df6746r49,lpcfe5df6746r50,lpcfe5df6746r51,lpcfe5df6746r52],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r39,lpcfe5df6746r40,lpcfe5df6746r48,lpcfe5df6746r49,lpcfe5df6746r50,lpcfe5df6746r53,lpcfe5df6746r52],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r39,lpcfe5df6746r40,lpcfe5df6746r48,lpcfe5df6746r49,lpcfe5df6746r50,lpcfe5df6746r54,lpcfe5df6746r52],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r55,lpcfe5df6746r56,lpcfe5df6746r40,lpcfe5df6746r57,lpcfe5df6746r58,lpcfe5df6746r59,lpcfe5df6746r60,lpcfe5df6746r61],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r55,lpcfe5df6746r56,lpcfe5df6746r40,lpcfe5df6746r57,lpcfe5df6746r58,lpcfe5df6746r59,lpcfe5df6746r60,lpcfe5df6746r62],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r63,lpcfe5df6746r64,lpcfe5df6746r65,lpcfe5df6746r66,lpcfe5df6746r67,lpcfe5df6746r68,lpcfe5df6746r69,lpcfe5df6746r26],[16,3,1,6,6,32,6,3,126]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r55,lpcfe5df6746r70,lpcfe5df6746r71,lpcfe5df6746r72,lpcfe5df6746r45,lpcfe5df6746r73,lpcfe5df6746r74],[12,8,4,4,12,8,3,12]⟩,⟨[lpcfe5df6746r75,lpcfe5df6746r76,lpcfe5df6746r77,lpcfe5df6746r78,lpcfe5df6746r79,lpcfe5df6746r80,lpcfe5df6746r26,lpcfe5df6746r81],[12,36,24,9,4,4,28,36]⟩]
private theorem lpcfe5df6746k5:FQ.allOk 8 lpcfe5df6746c5=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c6:List FQ.C:=[⟨[lpcfe5df6746r9,lpcfe5df6746r34,lpcfe5df6746r39,lpcfe5df6746r40,lpcfe5df6746r82,lpcfe5df6746r83,lpcfe5df6746r84,lpcfe5df6746r85,lpcfe5df6746r86,lpcfe5df6746r87],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r56,lpcfe5df6746r88,lpcfe5df6746r58,lpcfe5df6746r89,lpcfe5df6746r90,lpcfe5df6746r91,lpcfe5df6746r92,lpcfe5df6746r93],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem lpcfe5df6746k6:FQ.allOk 9 lpcfe5df6746c6=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c7:List FQ.C:=[⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r12,lpcfe5df6746r96,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r102,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r105,lpcfe5df6746r106,lpcfe5df6746r107,lpcfe5df6746r108],[5,3490103175,39129128880,399,20891491400,50,3972500260,5913351350,39472548628,61852261220,39472548229,60527444271,-33642877224,7018456925,357208325,6721141960]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r12,lpcfe5df6746r96,lpcfe5df6746r97,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r102,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r105,lpcfe5df6746r106,lpcfe5df6746r107,lpcfe5df6746r109,lpcfe5df6746r110],[5,3490103175,39129128880,399,20891491400,3972500260,5913351350,39472548628,61852261220,39472548229,60527444271,-33642877224,7018456925,357208325,50,6721141960]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r114,lpcfe5df6746r115,lpcfe5df6746r116,lpcfe5df6746r117,lpcfe5df6746r118,lpcfe5df6746r119,lpcfe5df6746r120],[4,2792082540,5614765540,129207067816,16713193120,40,3178000208,4730681080,25623746840,45974738240,129481802976,2447219092,81059847240,25641875379,285766660,5376913568]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r114,lpcfe5df6746r115,lpcfe5df6746r116,lpcfe5df6746r117,lpcfe5df6746r118,lpcfe5df6746r109,lpcfe5df6746r110],[4,2792082540,5614765540,285766660,129207067816,16713193120,3178000208,4730681080,25623746840,45974738240,129481802976,2447219092,81059847240,25641875379,40,5376913568]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r114,lpcfe5df6746r115,lpcfe5df6746r116,lpcfe5df6746r117,lpcfe5df6746r122,lpcfe5df6746r123],[4,2792082540,5614765540,285766660,129207067816,16713193120,40,3178000208,4730681080,25623746840,45974738240,129481802976,2447219092,81059847240,20264961811,5376913568]⟩]
private theorem lpcfe5df6746k7:FQ.allOk 15 lpcfe5df6746c7=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c8:List FQ.C:=[⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r124,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r128,lpcfe5df6746r129,lpcfe5df6746r130],[31,21638639685,43514432935,2214691615,605971242176,203740113689,129527246680,310,10662277396,263476905469,659508669119,80498398476,520745484964,-213143259123,13967224216,41671080152,19206118494]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r131,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r124,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r129,lpcfe5df6746r132],[1,698020635,1403691385,71441665,9184680168,8137150967,794500052,4178298280,10,794500052,13967224216,8949810635,8658915841,12980574116,-3271144045,1344228392,1182670270]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r124,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r128,lpcfe5df6746r109,lpcfe5df6746r110],[2,1396041270,2807382770,142883330,31970068441,15312956197,8356596560,997664969,9603059247,17308286135,33875215462,3954340644,29879169644,-11272969170,591335135,20,2688456784]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r133,lpcfe5df6746r128,lpcfe5df6746r129],[6,4188123810,8422148310,428649990,67975586191,21994909335,25069789680,60,52753136997,51924858405,75686357192,23835001560,115576798126,-37809567386,997664969,1774005405,8065370352]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r133,lpcfe5df6746r128,lpcfe5df6746r109,lpcfe5df6746r110],[6,4188123810,8422148310,428649990,67975586191,21994909335,25069789680,52753136997,51924858405,75686357192,23835001560,115576798126,-37809567386,997664969,1774005405,60,8065370352]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r127,lpcfe5df6746r133,lpcfe5df6746r136,lpcfe5df6746r129],[12,8376247620,16844296620,857299980,28507179944,11887799424,50139579360,120,288275881356,14192043240,52499529240,196208692464,147839535480,-135952200491,3178000208,335945884476,16130740704]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r127,lpcfe5df6746r133,lpcfe5df6746r136,lpcfe5df6746r109,lpcfe5df6746r110],[12,8376247620,16844296620,857299980,28507179944,11887799424,50139579360,288275881356,14192043240,52499529240,196208692464,147839535480,-135952200491,3178000208,335945884476,120,16130740704]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r139,lpcfe5df6746r140,lpcfe5df6746r129,lpcfe5df6746r141],[1,698020635,1403691385,71441665,1123066687,15069537082,18969796678,4178298280,10,10132480905,31507267301,-5654644201,8949810635,2216611796,397250026,1344228392,8405723852]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r142],[1,698020635,1403691385,71441665,31838265301,32341708118,4374960770,4178298280,10,3972500260,10132480905,8405723852,35940490893,-5654644201,8949810635,1344228392,397250026]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r129,lpcfe5df6746r144],[1,698020635,1403691385,71441665,1366626260,460723332,3972500659,4178298280,10,11917500780,1182670270,12319960492,16292461151,4160488813,-5654644201,1344228392,397250026]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r139,lpcfe5df6746r129,lpcfe5df6746r145],[1,698020635,1403691385,71441665,11515040669,16451707078,8405723852,6361210900,4178298280,10,10132480905,24022990113,-5654644201,8949810635,5958750390,1344228392,397250026]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r146],[3,2094061905,4211074155,214324995,2765119927,25520119674,25217171556,36959883870,12534894840,30,7945000520,30397442715,60151469559,-16963932603,26849431905,4032685176,198625013]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r147],[6,4188123810,8422148310,428649990,21420240894,82820241428,50434343112,73919767740,25069789680,60,7945000520,60794885430,136192940158,-33927865206,53698863810,8065370352,198625013]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r140,lpcfe5df6746r109,lpcfe5df6746r110],[1,698020635,1403691385,71441665,5556290279,32341708118,8405723852,4374960770,4178298280,3972500260,10132480905,35940490893,-5654644201,8949810635,397250026,10,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r148,lpcfe5df6746r129,lpcfe5df6746r141,lpcfe5df6746r149],[5,3490103175,7018456925,357208325,26844334385,105932042370,20891491400,50,50662404525,114320964310,21049254235,-28273221005,44749053175,554152949,6721141960,30945560280,1432097181]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r148,lpcfe5df6746r129,lpcfe5df6746r150,lpcfe5df6746r141,lpcfe5df6746r151],[5,3490103175,7018456925,357208325,112660324795,20891491400,50,28748743330,21913661195,78086331305,-28273221005,22835391980,554152949,6721141960,16118581045,30945560280,1432097181]⟩]
private theorem lpcfe5df6746k8:FQ.allOk 16 lpcfe5df6746c8=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c9:List FQ.C:=[⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r148,lpcfe5df6746r129,lpcfe5df6746r150,lpcfe5df6746r141,lpcfe5df6746r152],[10,6980206350,14036913850,714416650,196678705970,41782982800,100,57497486660,43827322390,156172662610,-56546442010,45670783960,2540403079,13442283920,39397647995,33249176940,1432097181]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r148,lpcfe5df6746r129,lpcfe5df6746r150,lpcfe5df6746r141,lpcfe5df6746r153],[65,45371341275,91239940025,4643708225,1378658391475,271589388200,650,316449776050,342161482775,957838419725,-367551873065,239576208500,8636085518,87374845480,188060095870,373650340020,2864194362]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r148,lpcfe5df6746r129,lpcfe5df6746r150,lpcfe5df6746r141,lpcfe5df6746r154],[70,48861444450,98258396950,5000916550,1519960659890,292480879600,700,402482406620,306791256730,1093208638270,-395825094070,319695487720,10622335648,94095987440,239981106440,375953956680,1432097181]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r142],[1,698020635,1403691385,71441665,23432541449,32341708118,8405723852,4374960770,4178298280,10,3972500260,10132480905,35940490893,-5654644201,8949810635,1344228392,397250026]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r150,lpcfe5df6746r144,lpcfe5df6746r155],[50,34901031750,70184569250,3572083250,335219127020,701065130080,208914914000,500,283692078580,506624045250,832390361490,-282732210050,447490531750,67211419600,190257136710,4253353279,15609148021]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r148,lpcfe5df6746r129,lpcfe5df6746r150,lpcfe5df6746r145],[1,698020635,1403691385,71441665,4534206298,4433223592,16292461550,4178298280,10,10132480905,20050489853,-5654644201,8949810635,198625013,1344228392,1395585176,198625013]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r148,lpcfe5df6746r129,lpcfe5df6746r156],[1,698020635,1403691385,71441665,5958749991,11456777448,8850904246,4178298280,10,1182670270,20264961810,20264961810,4160488813,-5654644201,397250026,1344228392,11917500780]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r148,lpcfe5df6746r109,lpcfe5df6746r110],[1,698020635,1403691385,71441665,5498026659,9311627578,4178298280,11917500780,1182670270,20264961810,460723332,20264961810,4160488813,-5654644201,397250026,10,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r139,lpcfe5df6746r157,lpcfe5df6746r129],[1,698020635,1403691385,71441665,16451707078,2044513351,6361210900,4178298280,10,10132480905,6361210501,24022990113,-5654644201,8949810635,5958750390,397250026,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r139,lpcfe5df6746r157,lpcfe5df6746r109,lpcfe5df6746r110],[1,698020635,1403691385,71441665,16451707078,2044513351,6361210900,4178298280,10132480905,6361210501,24022990113,-5654644201,8949810635,5958750390,397250026,10,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r158,lpcfe5df6746r129,lpcfe5df6746r149,lpcfe5df6746r141],[10,6980206350,14036913850,714416650,142890177905,117446193880,211864084740,41782982800,100,101324809050,292906555050,-56546442010,89498106350,554152949,13442283920,3418347311,78515709030]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r155],[1,698020635,1403691385,71441665,8003263741,8506706558,12319961290,4178298280,10,3972500260,10132480905,8405723852,20050489853,-5654644201,8949810635,1344228392,397250026]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r158,lpcfe5df6746r129,lpcfe5df6746r145],[11,7678226985,15440605235,785858315,141664654661,145216275518,135519574190,45961281080,110,111457289955,80545461592,252335390463,-62201086211,98447916985,1191750078,14786512312,3178000208]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r146],[3,2094061905,4211074155,214324995,27982291483,25520119674,36959883870,12534894840,30,7945000520,30397442715,25217171556,60151469559,-16963932603,26849431905,4032685176,198625013]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r129,lpcfe5df6746r147],[6,4188123810,8422148310,428649990,145774351746,230659776908,25069789680,60,7945000520,7096021620,26249764620,50434343112,73919767740,136192940158,-33927865206,8065370352,198625013]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r159,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r160,lpcfe5df6746r151,lpcfe5df6746r141],[5,3490103175,7018456925,357208325,110395567475,20891491400,50,2264757320,28748743330,21913661195,78086331305,-28273221005,22835391980,6721141960,554152949,1432097181,30945560280]⟩]
private theorem lpcfe5df6746k9:FQ.allOk 16 lpcfe5df6746c9=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c10:List FQ.C:=[⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r155],[1,698020635,1403691385,71441665,8506706558,8003263741,12319961290,4178298280,10,3972500260,10132480905,402460111,20050489853,-5654644201,8949810635,1344228392,397250026]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r158,lpcfe5df6746r129,lpcfe5df6746r145],[11,7678226985,15440605235,785858315,61119193069,145216275518,80545461592,135519574190,45961281080,110,111457289955,252335390463,-62201086211,98447916985,1191750078,14786512312,3178000208]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r158,lpcfe5df6746r129,lpcfe5df6746r152],[11,7678226985,15440605235,785858315,22977889380,80545461592,135519574190,45961281080,110,111457289955,191216197394,61119193069,-62201086211,98447916985,1191750078,14786512312,3178000208]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r159,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r158,lpcfe5df6746r129,lpcfe5df6746r153,lpcfe5df6746r141],[125,87252579375,175461423125,8930208125,2648341813065,522287285000,1250,135787178510,581984690810,684575422315,1815424390185,-706830525125,434150907060,8636085518,168028549000,6836694622,964354626320]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r158,lpcfe5df6746r129,lpcfe5df6746r145],[11,7678226985,15440605235,785858315,22977889380,80545461592,135519574190,45961281080,110,111457289955,191216197394,61119193069,-62201086211,98447916985,1191750078,14786512312,3178000208]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r126,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r146],[3,2094061905,4211074155,214324995,19989879820,25217171556,36959883870,12534894840,30,7945000520,30397442715,57386349632,2765119927,-16963932603,26849431905,4032685176,198625013]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r159,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r158,lpcfe5df6746r129,lpcfe5df6746r154,lpcfe5df6746r141],[130,90742682550,182479880050,9287416450,2817173076110,543178776400,1300,187708189080,747467326580,569755191070,2030244613930,-735103746130,593720191480,10622335648,174749690960,3418347311,986520744280]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r129,lpcfe5df6746r142],[1,698020635,1403691385,71441665,36213226071,41091629658,4178298280,10,3972500260,5757520135,8405723852,4374960770,35940490893,-5654644201,4574849865,1344228392,397250026]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r127,lpcfe5df6746r133,lpcfe5df6746r158,lpcfe5df6746r109,lpcfe5df6746r110],[100,69802063500,140369138500,7144166500,289965677445,740799715990,417829828000,2122344107570,118267027000,437496077000,1536007442000,1231996129000,-526366046010,7819674818,27995490373,1000,134422839200]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r161,lpcfe5df6746r129,lpcfe5df6746r149,lpcfe5df6746r141],[15,10470309525,21055370775,1071624975,190783766525,159544702350,339962245070,62674474200,150,151987213575,428276773595,-84819663015,134247159525,1108305898,20163425880,4850444492,126085857780]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r161,lpcfe5df6746r129,lpcfe5df6746r145],[5,3490103175,7018456925,357208325,72789445850,82258535390,61599806450,20891491400,50,50662404525,42028619260,120114950565,-28273221005,44749053175,595875039,6721141960,1390375091]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r159,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r161,lpcfe5df6746r129,lpcfe5df6746r151,lpcfe5df6746r141],[15,10470309525,21055370775,1071624975,336728231915,62674474200,150,34501919410,86246229990,65740983585,234258993915,-84819663015,68506175940,1108305898,20163425880,4850444492,126085857780]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r161,lpcfe5df6746r129,lpcfe5df6746r145],[5,3490103175,7018456925,357208325,30760826590,82258535390,42028619260,61599806450,20891491400,50,50662404525,120114950565,-28273221005,44749053175,595875039,6721141960,1390375091]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r161,lpcfe5df6746r129,lpcfe5df6746r152],[5,3490103175,7018456925,357208325,30760826590,82258535390,42028619260,61599806450,20891491400,50,50662404525,120114950565,-28273221005,44749053175,595875039,6721141960,1390375091]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r159,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r161,lpcfe5df6746r129,lpcfe5df6746r153,lpcfe5df6746r141],[95,66311960325,133350681575,6786958175,2092191764695,396938336600,950,161923637190,449217233430,513368452545,1386631404955,-537191199095,336863557780,8636085518,127701697240,4850444492,798543765940]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r159,lpcfe5df6746r112,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r127,lpcfe5df6746r138,lpcfe5df6746r161,lpcfe5df6746r129,lpcfe5df6746r154,lpcfe5df6746r141],[50,34901031750,70184569250,3572083250,1130511513870,208914914000,500,106922323880,287487433300,219136611950,780863313050,-282732210050,228353919800,5311167824,67211419600,1212611123,420286192600]⟩]
private theorem lpcfe5df6746k10:FQ.allOk 16 lpcfe5df6746c10=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c11:List FQ.C:=[⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r127,lpcfe5df6746r133,lpcfe5df6746r161,lpcfe5df6746r109,lpcfe5df6746r110],[240,167524952400,336885932400,17145999600,667922135495,1441973433900,1002791587200,5765517627120,283840864800,1049990584800,3686417860800,2956790709600,-1319269491170,7569023414,83986471119,2400,322614814080]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r124,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r162,lpcfe5df6746r128,lpcfe5df6746r163],[2,1396041270,2807382770,142883330,31970068441,15312956197,8356596560,20,997664969,9603059247,17308286135,33875215462,3954340644,29879169644,-11272969170,591335135,2688456784]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r162,lpcfe5df6746r133,lpcfe5df6746r128,lpcfe5df6746r163],[6,4188123810,8422148310,428649990,67975586191,21994909335,25069789680,60,52753136997,51924858405,75686357192,23835001560,115576798126,-37809567386,997664969,1774005405,8065370352]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r162,lpcfe5df6746r133,lpcfe5df6746r136,lpcfe5df6746r163],[12,8376247620,16844296620,857299980,28507179944,11887799424,50139579360,120,288275881356,14192043240,52499529240,196208692464,147839535480,-135952200491,3178000208,335945884476,16130740704]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r162,lpcfe5df6746r138,lpcfe5df6746r140,lpcfe5df6746r163],[1,698020635,1403691385,71441665,5556290279,32341708118,8405723852,4374960770,4178298280,10,3972500260,10132480905,35940490893,-5654644201,8949810635,397250026,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r162,lpcfe5df6746r148,lpcfe5df6746r163],[1,698020635,1403691385,71441665,5498026659,9311627578,4178298280,10,11917500780,1182670270,20264961810,460723332,20264961810,4160488813,-5654644201,397250026,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r162,lpcfe5df6746r138,lpcfe5df6746r139,lpcfe5df6746r157,lpcfe5df6746r163],[1,698020635,1403691385,71441665,16451707078,2044513351,6361210900,4178298280,10,10132480905,6361210501,24022990113,-5654644201,8949810635,5958750390,397250026,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r162,lpcfe5df6746r133,lpcfe5df6746r158,lpcfe5df6746r163],[100,69802063500,140369138500,7144166500,289965677445,740799715990,417829828000,1000,2122344107570,118267027000,437496077000,1536007442000,1231996129000,-526366046010,7819674818,27995490373,134422839200]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r162,lpcfe5df6746r133,lpcfe5df6746r161,lpcfe5df6746r163],[240,167524952400,336885932400,17145999600,667922135495,1441973433900,1002791587200,2400,5765517627120,283840864800,1049990584800,3686417860800,2956790709600,-1319269491170,7569023414,83986471119,322614814080]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r124,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r164,lpcfe5df6746r128,lpcfe5df6746r163],[2,1396041270,2807382770,142883330,31970068441,15312956197,8356596560,20,997664969,9603059247,17308286135,33875215462,3954340644,29879169644,11272969170,591335135,2688456784]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r125,lpcfe5df6746r126,lpcfe5df6746r164,lpcfe5df6746r133,lpcfe5df6746r128,lpcfe5df6746r163],[6,4188123810,8422148310,428649990,67975586191,21994909335,25069789680,60,52753136997,51924858405,75686357192,23835001560,115576798126,37809567386,997664969,1774005405,8065370352]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r164,lpcfe5df6746r133,lpcfe5df6746r136,lpcfe5df6746r163],[12,8376247620,16844296620,857299980,28507179944,11887799424,50139579360,120,288275881356,14192043240,52499529240,196208692464,147839535480,135952200491,3178000208,335945884476,16130740704]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r137,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r112,lpcfe5df6746r104,lpcfe5df6746r164,lpcfe5df6746r138,lpcfe5df6746r140,lpcfe5df6746r163],[1,698020635,1403691385,71441665,5556290279,32341708118,8405723852,4374960770,4178298280,10,3972500260,10132480905,35940490893,5654644201,8949810635,397250026,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r104,lpcfe5df6746r164,lpcfe5df6746r148,lpcfe5df6746r163],[1,698020635,1403691385,71441665,5498026659,9311627578,4178298280,10,11917500780,1182670270,20264961810,460723332,20264961810,4160488813,5654644201,397250026,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r82,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r112,lpcfe5df6746r115,lpcfe5df6746r104,lpcfe5df6746r164,lpcfe5df6746r138,lpcfe5df6746r139,lpcfe5df6746r157,lpcfe5df6746r163],[1,698020635,1403691385,71441665,16451707078,2044513351,6361210900,4178298280,10,10132480905,6361210501,24022990113,5654644201,8949810635,5958750390,397250026,1344228392]⟩,⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r164,lpcfe5df6746r133,lpcfe5df6746r158,lpcfe5df6746r163],[100,69802063500,140369138500,7144166500,289965677445,740799715990,417829828000,1000,2122344107570,118267027000,437496077000,1536007442000,1231996129000,526366046010,7819674818,27995490373,134422839200]⟩]
private theorem lpcfe5df6746k11:FQ.allOk 16 lpcfe5df6746c11=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c12:List FQ.C:=[⟨[lpcfe5df6746r94,lpcfe5df6746r95,lpcfe5df6746r111,lpcfe5df6746r121,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r98,lpcfe5df6746r135,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r115,lpcfe5df6746r103,lpcfe5df6746r164,lpcfe5df6746r133,lpcfe5df6746r161,lpcfe5df6746r163],[240,167524952400,336885932400,17145999600,667922135495,1441973433900,1002791587200,2400,5765517627120,283840864800,1049990584800,3686417860800,2956790709600,1319269491170,7569023414,83986471119,322614814080]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r167,lpcfe5df6746r109,lpcfe5df6746r127,lpcfe5df6746r168,lpcfe5df6746r108,lpcfe5df6746r169],[2,2807382770,64740901248,11782078992,11919446572,286270338,8070326222,20,1589000104,2365340540,35799242540,1396041270,70807619574,670875229,48600249842,142883330,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r127,lpcfe5df6746r168,lpcfe5df6746r170,lpcfe5df6746r171,lpcfe5df6746r169],[2,2807382770,142883330,64740901248,11782078992,11919446572,286270338,8070326222,20,1589000104,2365340540,35799242540,670875229,48600249842,70807619574,-1396041270,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r127,lpcfe5df6746r168,lpcfe5df6746r172,lpcfe5df6746r173,lpcfe5df6746r169],[2,2807382770,142883330,64740901248,11782078992,11919446572,286270338,8070326222,20,1589000104,2365340540,35799242540,670875229,48600249842,-70342272484,465347090,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r127,lpcfe5df6746r168,lpcfe5df6746r174,lpcfe5df6746r175,lpcfe5df6746r169],[2,2807382770,142883330,64740901248,11782078992,11919446572,286270338,8070326222,20,1589000104,2365340540,35799242540,670875229,48600249842,69411578304,1396041270,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r167,lpcfe5df6746r176,lpcfe5df6746r177,lpcfe5df6746r162,lpcfe5df6746r107,lpcfe5df6746r169],[2,142883330,42533531516,60382328834,11919446572,286270338,8070326222,20,1589000104,2365340540,35799242540,1396041270,26392880110,22207369732,670875229,2807382770,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r159,lpcfe5df6746r114,lpcfe5df6746r102,lpcfe5df6746r178,lpcfe5df6746r179,lpcfe5df6746r180,lpcfe5df6746r181,lpcfe5df6746r182,lpcfe5df6746r183,lpcfe5df6746r80],[1,698020635,12036805543,4178298280,10,794500052,1182670270,12105489333,519,20264961291,-6728575245,13894460690,1403691385,71441665,1344228392,39999997000,12105488814]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r159,lpcfe5df6746r178,lpcfe5df6746r184,lpcfe5df6746r179,lpcfe5df6746r180,lpcfe5df6746r181,lpcfe5df6746r182,lpcfe5df6746r185,lpcfe5df6746r186],[3,2094061905,72960129709,25920271532,12534894840,30,2383500156,3548010810,24151222163,4884062388,23945170793,41683382070,4211074155,214324995,4032685176,73123728900,60794885430]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r114,lpcfe5df6746r187,lpcfe5df6746r178,lpcfe5df6746r179,lpcfe5df6746r180,lpcfe5df6746r181,lpcfe5df6746r182,lpcfe5df6746r183,lpcfe5df6746r188,lpcfe5df6746r189],[1,698020635,32370450624,68683790,4178298280,10,794500052,12105489333,20264961810,5376913569,13894460690,1403691385,71441665,1344228392,39931313210,32370451143,1182670270]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r184,lpcfe5df6746r179,lpcfe5df6746r180,lpcfe5df6746r181,lpcfe5df6746r182,lpcfe5df6746r190,lpcfe5df6746r186,lpcfe5df6746r191],[1,698020635,8070325703,23560565902,814010398,3364287882,10,794500052,1182670270,670875229,13894460690,1403691385,71441665,1344228392,23859344556,20264961810,24300124921]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r179,lpcfe5df6746r192,lpcfe5df6746r108,lpcfe5df6746r193,lpcfe5df6746r186,lpcfe5df6746r194,lpcfe5df6746r183],[2,1396041270,2807382770,64740901248,48462882262,286270338,8070326222,20,1589000104,2365340540,27788921380,670875229,142883330,2688456784,40529923620,48600249842,47718689112]⟩]
private theorem lpcfe5df6746k12:FQ.allOk 16 lpcfe5df6746c12=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c13:List FQ.C:=[⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r196,lpcfe5df6746r114,lpcfe5df6746r167,lpcfe5df6746r109,lpcfe5df6746r168,lpcfe5df6746r197,lpcfe5df6746r198],[2,2807382770,142883330,59973900935,3125358274,65233729910,5178596351,20,1589000104,2365340540,465263150,1589000104,30566979078,1396041270,48310966716,37351923413,2688456784,3178000209]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r167,lpcfe5df6746r109,lpcfe5df6746r200,lpcfe5df6746r201,lpcfe5df6746r197],[5,7018456925,357208325,161852253120,48972506737,11678713254,39125438413,23584449076,44475940476,50,3972500260,5913351350,33774936350,3490103175,79818549251,7106108573,72900374763,6721141960]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r167,lpcfe5df6746r109,lpcfe5df6746r127,lpcfe5df6746r201,lpcfe5df6746r108,lpcfe5df6746r169],[5,7018456925,161852253120,48972506737,11678713254,39125438413,23584449076,44475940476,50,3972500260,5913351350,33774936350,3490103175,79818549251,13827250533,72900374763,357208325,6721141960]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r127,lpcfe5df6746r201,lpcfe5df6746r170,lpcfe5df6746r171,lpcfe5df6746r169],[5,7018456925,357208325,161852253120,48972506737,11678713254,39125438413,23584449076,44475940476,50,3972500260,5913351350,33774936350,13827250533,72900374763,79818549251,-3490103175,6721141960]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r127,lpcfe5df6746r201,lpcfe5df6746r172,lpcfe5df6746r173,lpcfe5df6746r169],[5,7018456925,357208325,161852253120,48972506737,11678713254,39125438413,23584449076,44475940476,50,3972500260,5913351350,33774936350,13827250533,72900374763,-78655181526,1163367725,6721141960]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r127,lpcfe5df6746r201,lpcfe5df6746r174,lpcfe5df6746r175,lpcfe5df6746r169],[5,7018456925,357208325,161852253120,48972506737,11678713254,39125438413,23584449076,44475940476,50,3972500260,5913351350,33774936350,13827250533,72900374763,76328446076,3490103175,6721141960]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r196,lpcfe5df6746r167,lpcfe5df6746r176,lpcfe5df6746r177,lpcfe5df6746r202,lpcfe5df6746r164,lpcfe5df6746r169],[1,1403691385,71441665,27685429025,31361641575,23689375834,4178298280,10,794500052,1182670270,15516121114,794500052,698020635,13196440055,3890521547,21639489957,3271144045,1344228392]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r196,lpcfe5df6746r167,lpcfe5df6746r176,lpcfe5df6746r177,lpcfe5df6746r202,lpcfe5df6746r203,lpcfe5df6746r169],[1,1403691385,71441665,27685429025,31361641575,23689375834,4178298280,10,794500052,1182670270,15516121114,794500052,698020635,13196440055,3890521547,21639489957,3271144045,1344228392]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r196,lpcfe5df6746r167,lpcfe5df6746r176,lpcfe5df6746r177,lpcfe5df6746r202,lpcfe5df6746r204,lpcfe5df6746r169],[1,1403691385,71441665,27685429025,31361641575,23689375834,4178298280,10,794500052,1182670270,15516121114,794500052,698020635,13196440055,3890521547,21639489957,3271144045,1344228392]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r109,lpcfe5df6746r205,lpcfe5df6746r184,lpcfe5df6746r107,lpcfe5df6746r206,lpcfe5df6746r207,lpcfe5df6746r208,lpcfe5df6746r209],[2,1396041270,76660347820,10440328534,1628020796,6728575764,20,1589000104,2365340540,35799242540,69411578304,11919446572,1341750458,2807382770,142883330,24300124921,24300124921,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r109,lpcfe5df6746r205,lpcfe5df6746r184,lpcfe5df6746r210,lpcfe5df6746r108,lpcfe5df6746r207,lpcfe5df6746r211,lpcfe5df6746r193],[2,1396041270,76660347820,10440328534,1628020796,6728575764,20,1589000104,2365340540,35799242540,69411578304,11919446572,1341750458,2807382770,142883330,24300124921,24300124921,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r205,lpcfe5df6746r184,lpcfe5df6746r179,lpcfe5df6746r210,lpcfe5df6746r212,lpcfe5df6746r207,lpcfe5df6746r213,lpcfe5df6746r193],[2,1396041270,76660347820,10440328534,1628020796,6728575764,20,1589000104,2365340540,35799242540,11919446572,1341750458,27788921380,2807382770,142883330,24300124921,24300124921,2688456784]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r214,lpcfe5df6746r112,lpcfe5df6746r178,lpcfe5df6746r179,lpcfe5df6746r180,lpcfe5df6746r181,lpcfe5df6746r207,lpcfe5df6746r182,lpcfe5df6746r183,lpcfe5df6746r213],[2,1396041270,64740901248,137367580,286270338,8070326222,20,1589000104,35799242540,2365340540,2683500916,27788921380,2807382770,142883330,24300124921,2688456784,47581321532,24300124921]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r184,lpcfe5df6746r179,lpcfe5df6746r180,lpcfe5df6746r181,lpcfe5df6746r207,lpcfe5df6746r182,lpcfe5df6746r190,lpcfe5df6746r186,lpcfe5df6746r213],[2,1396041270,64740901248,1479118038,1628020796,6728575764,20,1589000104,2365340540,1341750458,27788921380,2807382770,142883330,24300124921,2688456784,46239571074,40529923620,24300124921]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r113,lpcfe5df6746r102,lpcfe5df6746r167,lpcfe5df6746r184,lpcfe5df6746r215,lpcfe5df6746r216,lpcfe5df6746r217,lpcfe5df6746r170,lpcfe5df6746r218,lpcfe5df6746r207],[1,23708394884,6571330494,814010398,3364287882,10,794500052,1182670270,9237565530,8662055740,698020635,670875229,7310889513,1403691385,71441665,3457919281,1344228392,4163589834]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r196,lpcfe5df6746r109,lpcfe5df6746r219,lpcfe5df6746r220,lpcfe5df6746r221,lpcfe5df6746r162,lpcfe5df6746r107,lpcfe5df6746r169],[21,14658433335,1500274965,495352337535,60836415522,290567612597,9457625339,210,16684501092,24836075670,125297348890,327665274428,184427125569,17714502272,-309724474459,61617352693,29477519085,28228796232]⟩]
private theorem lpcfe5df6746k13:FQ.allOk 17 lpcfe5df6746c13=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c14:List FQ.C:=[⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r199,lpcfe5df6746r34,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r109,lpcfe5df6746r219,lpcfe5df6746r221,lpcfe5df6746r222,lpcfe5df6746r209,lpcfe5df6746r186],[5,3490103175,7018456925,357208325,117376312644,4496566261,6328211191,68060389552,50,3972500260,5913351350,22096223096,76328446076,44475940476,-72900374763,13827250533,6721141960,35036139762]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r214,lpcfe5df6746r113,lpcfe5df6746r109,lpcfe5df6746r221,lpcfe5df6746r222,lpcfe5df6746r209,lpcfe5df6746r189,lpcfe5df6746r223],[5,3490103175,7018456925,357208325,161852253120,48972506737,23584449076,44475940476,50,3972500260,79228585954,22096223096,76328446076,-72900374763,13827250533,6721141960,5913351350,72900374763]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r196,lpcfe5df6746r109,lpcfe5df6746r219,lpcfe5df6746r221,lpcfe5df6746r224,lpcfe5df6746r107,lpcfe5df6746r206,lpcfe5df6746r225],[15,10470309525,356353741421,17714502272,23209437062,199956365167,4224803489,150,11917500780,17740054050,89498106350,228985338228,129203017939,-218701124289,41481751599,21055370775,1071624975,20163425880]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r100,lpcfe5df6746r195,lpcfe5df6746r205,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r192,lpcfe5df6746r108,lpcfe5df6746r193,lpcfe5df6746r186,lpcfe5df6746r190,lpcfe5df6746r226,lpcfe5df6746r227],[1,698020635,1403691385,36462256685,4178298280,10,1182670270,794500052,28789990944,21639489957,57173440604,-3271144045,71441665,1344228392,20264961810,11210006056,20844989905,60365941516]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r214,lpcfe5df6746r113,lpcfe5df6746r109,lpcfe5df6746r221,lpcfe5df6746r192,lpcfe5df6746r108,lpcfe5df6746r193,lpcfe5df6746r189,lpcfe5df6746r223],[5,3490103175,7018456925,161852253120,48972506737,23584449076,44475940476,50,3972500260,79228585954,22096223096,76328446076,-72900374763,13827250533,357208325,6721141960,5913351350,72900374763]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r196,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r230,lpcfe5df6746r231,lpcfe5df6746r183,lpcfe5df6746r232],[39,27222804765,2786224935,448897898826,56450493367,162953632920,390,8474797011,217687939832,692521353414,1924453949139,1620706451532,-307660257891,54743964015,22510705017,52424907288,1342311943168,43918679538]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r196,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r231,lpcfe5df6746r234],[3,2094061905,214324995,74659202247,36231994344,57417793762,12534894840,30,2383500156,17899621270,20068649469,44689827293,20228642578,50788438780,-9813432135,4211074155,4032685176,3548010810]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r138,lpcfe5df6746r235,lpcfe5df6746r236,lpcfe5df6746r237,lpcfe5df6746r231,lpcfe5df6746r238],[10,6980206350,714416650,2661432847696,2670178435296,41782982800,100,101324809050,1376412770490,2891770147880,-543175568940,14036913850,89498106350,458804258560,391254382400,52635412953,13442283920,97325825386]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r228,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r138,lpcfe5df6746r236,lpcfe5df6746r231,lpcfe5df6746r239,lpcfe5df6746r183,lpcfe5df6746r240],[36,25128742860,2571899940,68297847892,630800749956,150418738080,360,364769312580,32912625068,368550084568,-84623496567,50532889860,322193182860,532062874752,48392222112,28602001872,907937017248,96265258764]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r138,lpcfe5df6746r236,lpcfe5df6746r237,lpcfe5df6746r231,lpcfe5df6746r183,lpcfe5df6746r241],[16,11168330160,1143066640,268050949808,161028755364,66852772480,160,162119694480,27469378884,277250128808,-16594222967,22459062160,143196970160,124938130088,6356000416,21507654272,515061821912,295520336996]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r100,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r237,lpcfe5df6746r231,lpcfe5df6746r190,lpcfe5df6746r226,lpcfe5df6746r186],[3,2094061905,214324995,97111351872,13514142733,12534894840,30,3548010810,23620529603,60365941516,88924441276,-16963932603,4211074155,1191750078,4032685176,-134977917797,11703028823,60794885430]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r138,lpcfe5df6746r242,lpcfe5df6746r243,lpcfe5df6746r231,lpcfe5df6746r183],[6,4188123810,428649990,300700605041,13124882310,25069789680,60,60794885430,84200943076,215642945358,177848882552,-33927865206,8422148310,53698863810,31779612711,2383500156,8065370352,319449597831]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r229,lpcfe5df6746r107,lpcfe5df6746r138,lpcfe5df6746r244,lpcfe5df6746r245,lpcfe5df6746r231],[3,2094061905,214324995,78845492525,74476954536,12534894840,30,30397442715,194476945536,80442914773,216286361229,152484445436,-28881433383,4211074155,26849431905,36959883870,2383500156,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r113,lpcfe5df6746r196,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r179,lpcfe5df6746r204,lpcfe5df6746r230,lpcfe5df6746r169],[18,12564371430,25266444930,1285949970,351066328981,141588733628,75209369040,180,8978984721,39298351827,90750266201,196012716455,532876948960,112090648586,531803324520,101456722530,5322016215,24196111056]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r179,lpcfe5df6746r204,lpcfe5df6746r138,lpcfe5df6746r236,lpcfe5df6746r237,lpcfe5df6746r169],[3,2094061905,4211074155,214324995,73705294226,111571860151,25217171556,12534894840,30,30397442715,23620529603,48662912693,88924441276,16963932603,26849431905,11703028823,1191750078,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r246,lpcfe5df6746r179,lpcfe5df6746r204,lpcfe5df6746r138,lpcfe5df6746r243,lpcfe5df6746r169],[3,2094061905,4211074155,214324995,109243324609,25217171556,12534894840,30,30397442715,2478884501,-4480847277,29654455251,16529572941,88924441276,16963932603,26849431905,1191750078,4032685176]⟩]
private theorem lpcfe5df6746k14:FQ.allOk 17 lpcfe5df6746c14=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c15:List FQ.C:=[⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r204,lpcfe5df6746r138,lpcfe5df6746r244,lpcfe5df6746r245,lpcfe5df6746r169],[3,2094061905,4211074155,214324995,78845492525,74476954536,12534894840,30,30397442715,194476945536,80442914773,216286361229,152484445436,28881433383,26849431905,36959883870,2383500156,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r204,lpcfe5df6746r138,lpcfe5df6746r244,lpcfe5df6746r245,lpcfe5df6746r169],[3,2094061905,4211074155,214324995,74476954536,78845492525,12534894840,30,30397442715,115631453011,80442914773,216286361229,152484445436,28881433383,26849431905,36959883870,2383500156,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r113,lpcfe5df6746r196,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r179,lpcfe5df6746r247,lpcfe5df6746r230,lpcfe5df6746r169],[18,12564371430,25266444930,1285949970,351066328981,141588733628,75209369040,180,8978984721,39298351827,90750266201,196012716455,532876948960,112090648586,531803324520,101456722530,5322016215,24196111056]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r179,lpcfe5df6746r247,lpcfe5df6746r138,lpcfe5df6746r236,lpcfe5df6746r237,lpcfe5df6746r169],[3,2094061905,4211074155,214324995,73705294226,111571860151,25217171556,12534894840,30,30397442715,23620529603,48662912693,88924441276,16963932603,26849431905,11703028823,1191750078,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r246,lpcfe5df6746r179,lpcfe5df6746r247,lpcfe5df6746r138,lpcfe5df6746r243,lpcfe5df6746r169],[3,2094061905,4211074155,214324995,134460496165,12534894840,30,30397442715,25217171556,2478884501,-4480847277,29654455251,16529572941,88924441276,16963932603,26849431905,1191750078,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r179,lpcfe5df6746r247,lpcfe5df6746r138,lpcfe5df6746r244,lpcfe5df6746r245,lpcfe5df6746r169],[3,2094061905,4211074155,214324995,78845492525,74476954536,12534894840,30,30397442715,194476945536,80442914773,216286361229,152484445436,28881433383,26849431905,36959883870,2383500156,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r196,lpcfe5df6746r219,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r249],[15,21055370775,1071624975,356353741421,17714502272,23209437062,199956365167,4224803489,150,11917500780,17740054050,89498106350,129203017939,-218701124289,-239455647753,-10470309525,20163425880,41481751599]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r196,lpcfe5df6746r219,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r250,lpcfe5df6746r107],[15,1071624975,356353741421,17714502272,23209437062,199956365167,4224803489,150,11917500780,17740054050,89498106350,129203017939,-218701124289,-239455647753,-10470309525,20163425880,41481751599,21055370775]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r106,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r252,lpcfe5df6746r186,lpcfe5df6746r253,lpcfe5df6746r22,lpcfe5df6746r254],[3,4211074155,214324995,30,7569024971,55802992193,179326477359,175030306111,-2094061905,4032685176,28881433383,2383500156,112430966029,36959883870,48931863498,5985989814,12534894840,64008252779]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r252,lpcfe5df6746r186,lpcfe5df6746r253,lpcfe5df6746r27],[3,4211074155,214324995,64008252779,30,7569024971,55802992193,179326477359,175030306111,-2094061905,4032685176,28881433383,2383500156,112430966029,36959883870,48931863498,5985989814,51473357939]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r12,lpcfe5df6746r199,lpcfe5df6746r106,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r252,lpcfe5df6746r186,lpcfe5df6746r22,lpcfe5df6746r255],[5,7018456925,357208325,86496354709,7569024971,50,95527995312,298877462265,281625143557,-3490103175,6721141960,48135722305,3972500260,199999985000,46461756508,81553105830,20891491400,9976649690]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r252,lpcfe5df6746r186,lpcfe5df6746r256,lpcfe5df6746r22,lpcfe5df6746r257],[68,95451014180,4858033220,680,19841257837,943541470139,2950992641204,3025177325592,-47465403180,91407530656,525972398841,20105394590,2719999796000,1137280941506,1176963457180,14079351109,284124283040,683400597116]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r252,lpcfe5df6746r186,lpcfe5df6746r22,lpcfe5df6746r258],[2,2807382770,142883330,20626368582,47799754637,20,997664969,7538949690,26571189714,49379460778,-1396041270,2688456784,591335135,79999994000,32621242332,34616572270,8356596560,45091876680]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r252,lpcfe5df6746r186,lpcfe5df6746r256,lpcfe5df6746r27],[6,8422148310,428649990,24768548818,133829419965,60,56734411091,179073260298,210387516562,-4188123810,8065370352,27832917696,1774005405,239999982000,103849716810,103849716810,2992994907,108759630285]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r252,lpcfe5df6746r186,lpcfe5df6746r259,lpcfe5df6746r260],[67,94047322795,4786591555,690983347497,279945984760,670,53143355500,173668498461,574589590803,1338666671447,-46767382545,90063302264,88147984,2679999799000,1250584250430,1356870961430,78886316154,879487339548]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r195,lpcfe5df6746r214,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r246,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r230,lpcfe5df6746r183,lpcfe5df6746r261],[8,11229531080,571533320,33426386240,80,3990659876,138466289080,22594874412,34055992875,117985341201,33733384875,340251770842,-5584165080,10753827136,45091876680,2365340540,297405101588,164218354203]⟩]
private theorem lpcfe5df6746k15:FQ.allOk 17 lpcfe5df6746c15=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c16:List FQ.C:=[⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r138,lpcfe5df6746r237,lpcfe5df6746r252,lpcfe5df6746r183,lpcfe5df6746r262],[4,5614765540,285766660,16713193120,40,40529923620,18856307891,106081820121,5900141371,189524168898,-2792082540,5376913568,22618576804,35799242540,1589000104,110625494605,136399422516,33622895408]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r138,lpcfe5df6746r235,lpcfe5df6746r237,lpcfe5df6746r263],[10,14036913850,714416650,1173763147200,1487669700496,1887669670496,41782982800,100,101324809050,1376412770490,2884789941530,-6980206350,13442283920,543175568940,89498106350,850058640960,52635412953,97325825386]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r138,lpcfe5df6746r236,lpcfe5df6746r183,lpcfe5df6746r264,lpcfe5df6746r265,lpcfe5df6746r257],[16,22459062160,1143066640,1098932336,66852772480,160,162119694480,-32912625068,145317790744,-11168330160,21507654272,34867724163,143196970160,258414138824,381585813176,291326763892,12712000832,31813684428]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r138,lpcfe5df6746r236,lpcfe5df6746r237,lpcfe5df6746r183,lpcfe5df6746r264,lpcfe5df6746r258],[16,22459062160,1143066640,268050949808,66852772480,160,162119694480,27469378884,266081798648,-11168330160,21507654272,16594222967,143196970160,124938130088,6356000416,515061821912,161028755364,295520336996]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r100,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r237,lpcfe5df6746r190,lpcfe5df6746r226,lpcfe5df6746r186],[3,4211074155,214324995,97111351872,13514142733,12534894840,30,3548010810,23620529603,60365941516,86830379371,-2094061905,4032685176,16963932603,1191750078,-134977917797,11703028823,60794885430]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r199,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r138,lpcfe5df6746r243,lpcfe5df6746r183,lpcfe5df6746r22,lpcfe5df6746r258],[3,4211074155,214324995,125299460258,48611012541,6562441155,30,30397442715,19481894734,39965742267,41593225763,-2094061905,4032685176,26849431905,1191750078,143834992560,12534894840,67855730412]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r112,lpcfe5df6746r205,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r248,lpcfe5df6746r171,lpcfe5df6746r225,lpcfe5df6746r251,lpcfe5df6746r138,lpcfe5df6746r244,lpcfe5df6746r245],[3,4211074155,214324995,78845492525,74476954536,12534894840,30,30397442715,194476945536,80442914773,216286361229,150390383531,-2094061905,4032685176,28881433383,26849431905,36959883870,2383500156]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r196,lpcfe5df6746r219,lpcfe5df6746r221,lpcfe5df6746r172,lpcfe5df6746r173,lpcfe5df6746r225,lpcfe5df6746r266],[15,21055370775,1071624975,356353741421,17714502272,23209437062,199956365167,4224803489,150,11917500780,17740054050,89498106350,129203017939,-218701124289,-235965544578,3490103175,20163425880,41481751599]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r196,lpcfe5df6746r228,lpcfe5df6746r219,lpcfe5df6746r221,lpcfe5df6746r172,lpcfe5df6746r173,lpcfe5df6746r225,lpcfe5df6746r267,lpcfe5df6746r107,lpcfe5df6746r206],[36,850607091998,56440467690,459006783045,3176697255,360,28602001872,42576129720,214795455240,11604718531,303124411935,-483105711582,-529182207688,8376247620,48392222112,92593372719,50532889860,2571899940]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r56,lpcfe5df6746r143,lpcfe5df6746r97,lpcfe5df6746r106,lpcfe5df6746r100,lpcfe5df6746r195,lpcfe5df6746r196,lpcfe5df6746r228,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r172,lpcfe5df6746r173,lpcfe5df6746r225,lpcfe5df6746r268],[3,4211074155,214324995,72293861707,22039951104,59783134302,12534894840,30,3548010810,2383500156,20264961810,22433990009,49420508373,15497961498,49392397510,698020635,4032685176,9813432135]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r119,lpcfe5df6746r120,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r34,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r112,lpcfe5df6746r196,lpcfe5df6746r228,lpcfe5df6746r219,lpcfe5df6746r221,lpcfe5df6746r233,lpcfe5df6746r174,lpcfe5df6746r175,lpcfe5df6746r225],[12,16844296620,857299980,324688307430,142271319522,29544430723,1058899085,120,9534000624,14192043240,71598485080,24444544559,39312555499,-37577406902,61728915146,6199463760,8376247620,16130740704]⟩]
private theorem lpcfe5df6746k16:FQ.allOk 17 lpcfe5df6746c16=true:=by decide +kernel
@[reducible] private noncomputable def lpcfe5df6746c17:List FQ.C:=[⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r109,lpcfe5df6746r184,lpcfe5df6746r107,lpcfe5df6746r206,lpcfe5df6746r269,lpcfe5df6746r270,lpcfe5df6746r209],[20,13960412700,647409012480,179609818988,46714853016,156501753652,16280207960,67285757640,200,15890001040,23653405400,135099745400,305313784304,110618004264,28073827700,1428833300,72900374763,72900374763,26884567840]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r109,lpcfe5df6746r184,lpcfe5df6746r210,lpcfe5df6746r108,lpcfe5df6746r269,lpcfe5df6746r271,lpcfe5df6746r193],[20,13960412700,647409012480,179609818988,46714853016,156501753652,16280207960,67285757640,200,15890001040,23653405400,135099745400,305313784304,110618004264,28073827700,1428833300,72900374763,72900374763,26884567840]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r109,lpcfe5df6746r184,lpcfe5df6746r210,lpcfe5df6746r212,lpcfe5df6746r269,lpcfe5df6746r272,lpcfe5df6746r193],[20,13960412700,647409012480,179609818988,46714853016,156501753652,16280207960,67285757640,200,15890001040,23653405400,135099745400,305313784304,110618004264,28073827700,1428833300,72900374763,72900374763,26884567840]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r95,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r101,lpcfe5df6746r196,lpcfe5df6746r102,lpcfe5df6746r184,lpcfe5df6746r215,lpcfe5df6746r273,lpcfe5df6746r274,lpcfe5df6746r179,lpcfe5df6746r269,lpcfe5df6746r182],[3,2094061905,68850792243,24719541477,2442031194,10092863646,30,2383500156,3548010810,20570463999,17701596600,28260559629,7913157887,15137154134,4211074155,214324995,6280188870,4425399150,4032685176]⟩,⟨[lpcfe5df6746r165,lpcfe5df6746r134,lpcfe5df6746r12,lpcfe5df6746r56,lpcfe5df6746r199,lpcfe5df6746r97,lpcfe5df6746r166,lpcfe5df6746r106,lpcfe5df6746r99,lpcfe5df6746r100,lpcfe5df6746r196,lpcfe5df6746r167,lpcfe5df6746r184,lpcfe5df6746r107,lpcfe5df6746r206,lpcfe5df6746r273,lpcfe5df6746r170,lpcfe5df6746r275,lpcfe5df6746r269],[20,647409012480,179609818988,46714853016,156501753652,16280207960,67285757640,200,15890001040,23653405400,135099745400,13960412700,110618004264,8942588617,1428833300,19131239083,319274197004,26884567840,72900374763]⟩]
private theorem lpcfe5df6746k17:FQ.allOk 18 lpcfe5df6746c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x262tr1:MixRules62 .psi 512 ⟨36480065633,32301767353,-39999997000,6728575764,25641875379,-32370450744,-5376913569,0,698020635,120,794500052,1182670270,-13894460690,10,1403691385,71441665,0⟩ 1344228392:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcfe5df6746k7 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcfe5df6746k7 1 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcfe5df6746k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 d1x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ez ezr erz hz.hw z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez ezr erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez ezr erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcfe5df6746k5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcfe5df6746k5 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcfe5df6746k7 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcfe5df6746k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcfe5df6746k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av uk cm hg d0x0 d1x1 ef
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcfe5df6746k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcfe5df6746k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpcfe5df6746k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpcfe5df6746k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpcfe5df6746k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpcfe5df6746k17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv hg ie hs hL hX d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpcfe5df6746k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpcfe5df6746k17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax2 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpcfe5df6746k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpcfe5df6746k17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 wax2 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpcfe5df6746k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpcfe5df6746k17 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu xmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 d0x0 d2x2 d3x0 d4x0
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases step53 w (0) with d6x0|d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re uk ue hk g0x0 wax0 wax1 d2x2 d3x0 d6x0
       ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pos h.pay.pole.1 re hk hs g0x0 wax0 wax1 d2x2 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 d2x2 d3x0 d7x0 d7x1
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 d0x0 d2x2 d3x0 d3x5 d4x0
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
       ·exact False.elim (FQ.f2 lpcfe5df6746k1 3 h.q.he.2 vr d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 d2x2 d3x0 d3x5 d6x0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpcfe5df6746k17 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 14 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ue cm hs rv lmu2 xmu2 g0x0 y2 d0x0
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
   ·exact False.elim (FQ.f8 lpcfe5df6746k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpcfe5df6746k5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k13 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 d0x1 d1x1 d1x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 r (358) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lpcfe5df6746k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0)
       ·exact False.elim (FQ.f9 lpcfe5df6746k6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d2x0 d3x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcfe5df6746k12 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpcfe5df6746k4 0 h.q.he.2 hg high.eq wax0 d3x1 d3x3 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x2 d1x0 d3x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 d2x2 d4x0
       ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d0x0 d3x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 7 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (426) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm g0x0 wax0 wax1 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lpcfe5df6746k4 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k14 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 wax0 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 7 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpcfe5df6746k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d4x0)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (355) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
          ·rcases step53 p (286) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exact False.elim (FQ.f8 lpcfe5df6746k5 5 h.q.he.1 h.pay.floor lm high.eq high.w5 g0x0 d0x0 d8x0 d10x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 8 ζ h.q.hL h.q.hX h.cz ie lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d7x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 9 ζ h.q.hL h.q.hX h.bi h.cz ie lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d7x0 d9x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (86) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 10 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.cz lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d9x0 d10x0
             ·rcases step53 k (725) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 11 ζ h.q.hL h.q.hX h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d8x0 d9x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d2x1 d3x0 d4x0 d5x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 13 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d8x0 d9x0
          ·exact False.elim (FQ.f2 lpcfe5df6746k1 4 un d6x0 d7x0)
         ·rcases step53 k (724) with d7x0|d7x0
          ·exact False.elim (FQ.f8 lpcfe5df6746k5 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d0x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 14 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lpcfe5df6746k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d5x2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k15 15 ζ h.q.hL h.q.hX h.bi h.cz h.pay.floor um ie lm high.eq high.w5 g0x0 g0x1 y2 d0x0 d2x1 d3x0 d6x0
      ·exact False.elim (FQ.f1 lpcfe5df6746k0 0 d1x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpcfe5df6746k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 0 ζ h.q.hL h.q.hX h.bi h.cz ut lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (798) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3 d5x0
        ·rcases step53 k (725) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 2 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 3 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x2 d1x3 d3x0 d4x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (725) with d5x0|d5x0
        ·exact False.elim (FQ.f8 lpcfe5df6746k5 7 lm high.eq g0x0 d0x0 d1x1 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut lm high.eq g0x0 g0x1 y2 d1x0 d1x3 d2x0 d3x0 d5x0
       ·exact False.elim (FQ.f3 lpcfe5df6746k2 4 h.q.he.2 d1x1 d2x0 d4x0)
      ·exact False.elim (FQ.f4 lpcfe5df6746k3 0 h.q.he.2 h.bi d1x1 d2x0 d3x0)
     ·exact False.elim (FQ.f6 lpcfe5df6746k4 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq g0x0 g0x1 y2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpcfe5df6746k16 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x262tr1

section ProofsLocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp9aa0d74ffdr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp9aa0d74ffdr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp9aa0d74ffdr2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp9aa0d74ffdr3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp9aa0d74ffdr4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lp9aa0d74ffdr5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp9aa0d74ffdr6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lp9aa0d74ffdr7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lp9aa0d74ffdr8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lp9aa0d74ffdr9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp9aa0d74ffdr10:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp9aa0d74ffdr11:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp9aa0d74ffdr12:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 1)
private noncomputable def lp9aa0d74ffdr13:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp9aa0d74ffdr14:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp9aa0d74ffdr15:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp9aa0d74ffdr16:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp9aa0d74ffdr17:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp9aa0d74ffdr18:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp9aa0d74ffdr19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lp9aa0d74ffdr20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lp9aa0d74ffdr21:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp9aa0d74ffdr22:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp9aa0d74ffdr23:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp9aa0d74ffdr24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp9aa0d74ffdr25:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp9aa0d74ffdr26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 256))
private noncomputable def lp9aa0d74ffdr27:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp9aa0d74ffdr28:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 1))
private noncomputable def lp9aa0d74ffdr29:FQ.R:=.le (.v 3) (.k 180)
private noncomputable def lp9aa0d74ffdr30:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp9aa0d74ffdr31:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp9aa0d74ffdr32:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp9aa0d74ffdr33:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp9aa0d74ffdr34:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp9aa0d74ffdr35:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp9aa0d74ffdr36:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp9aa0d74ffdr37:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lp9aa0d74ffdr38:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (6) (.k 256))
private noncomputable def lp9aa0d74ffdr39:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp9aa0d74ffdr40:FQ.R:=.le (.v 4) (.k 213)
private noncomputable def lp9aa0d74ffdr41:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 3)
private noncomputable def lp9aa0d74ffdr42:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp9aa0d74ffdr43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lp9aa0d74ffdr44:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp9aa0d74ffdr45:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp9aa0d74ffdr46:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lp9aa0d74ffdr47:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp9aa0d74ffdr48:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp9aa0d74ffdr49:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp9aa0d74ffdr50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (5) (.k 256))
private noncomputable def lp9aa0d74ffdr51:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 5)
private noncomputable def lp9aa0d74ffdr52:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def lp9aa0d74ffdr53:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp9aa0d74ffdr54:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp9aa0d74ffdr55:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp9aa0d74ffdr56:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp9aa0d74ffdr57:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp9aa0d74ffdr58:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp9aa0d74ffdr59:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp9aa0d74ffdr60:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp9aa0d74ffdr61:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp9aa0d74ffdr62:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp9aa0d74ffdr63:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9aa0d74ffdr64:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp9aa0d74ffdr65:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp9aa0d74ffdr66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lp9aa0d74ffdr67:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp9aa0d74ffdr68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lp9aa0d74ffdr69:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp9aa0d74ffdr70:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9aa0d74ffdr71:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp9aa0d74ffdr72:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp9aa0d74ffdr73:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp9aa0d74ffdr74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp9aa0d74ffdr75:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp9aa0d74ffdr76:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9aa0d74ffdr77:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def lp9aa0d74ffdr78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp9aa0d74ffdr79:FQ.R:=.le (.v 7) (.k 179)
private noncomputable def lp9aa0d74ffdr80:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp9aa0d74ffdr81:FQ.R:=.le (.v 7) (.k 178)
private noncomputable def lp9aa0d74ffdr82:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def lp9aa0d74ffdr83:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp9aa0d74ffdr84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (5) (.k 256))
private noncomputable def lp9aa0d74ffdr85:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def lp9aa0d74ffdr86:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp9aa0d74ffdr87:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp9aa0d74ffdr88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lp9aa0d74ffdr89:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lp9aa0d74ffdr90:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp9aa0d74ffdr91:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lp9aa0d74ffdr92:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp9aa0d74ffdr93:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp9aa0d74ffdr94:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lp9aa0d74ffdr95:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp9aa0d74ffdr96:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lp9aa0d74ffdr97:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lp9aa0d74ffdr98:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp9aa0d74ffdr99:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp9aa0d74ffdr100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lp9aa0d74ffdr101:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lp9aa0d74ffdr102:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp9aa0d74ffdr103:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def lp9aa0d74ffdr104:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 5)) (.v 8))
private noncomputable def lp9aa0d74ffdr105:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 256))
private noncomputable def lp9aa0d74ffdr106:FQ.R:=.le (.v 8) (.k 179)
private noncomputable def lp9aa0d74ffdr107:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def lp9aa0d74ffdr108:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5415308308) (.v 3))) (.mul (19436078311) (.sub (.v 4) (.v 5)))) (.mul (-24851370619) (.v 6))) (.mul (-4303867928) (.sub (.v 7) (.v 5)))) (.mul (566291066) (.v 8))) (.mul (581792947) (.v 9))) (.mul (2285275428) (.v 10))) (.mul (100) (.v 11))) (.mul (1055723594) (.v 12))) (.mul (23712042) (.v 13))) (.mul (1004830867) (.v 14))) (.k 0)
private noncomputable def lp9aa0d74ffdr109:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp9aa0d74ffdr110:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp9aa0d74ffdr111:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp9aa0d74ffdr112:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp9aa0d74ffdr113:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp9aa0d74ffdr114:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp9aa0d74ffdr115:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp9aa0d74ffdr116:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp9aa0d74ffdr117:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp9aa0d74ffdr118:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp9aa0d74ffdr119:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp9aa0d74ffdr120:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp9aa0d74ffdr121:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp9aa0d74ffdr122:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp9aa0d74ffdr123:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr124:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp9aa0d74ffdr125:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp9aa0d74ffdr126:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp9aa0d74ffdr127:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp9aa0d74ffdr128:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp9aa0d74ffdr129:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp9aa0d74ffdr130:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp9aa0d74ffdr131:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp9aa0d74ffdr132:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr133:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lp9aa0d74ffdr134:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp9aa0d74ffdr135:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp9aa0d74ffdr136:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp9aa0d74ffdr137:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp9aa0d74ffdr138:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp9aa0d74ffdr139:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lp9aa0d74ffdr140:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp9aa0d74ffdr142:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr143:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp9aa0d74ffdr144:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp9aa0d74ffdr145:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp9aa0d74ffdr146:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp9aa0d74ffdr147:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp9aa0d74ffdr148:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9aa0d74ffdr149:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp9aa0d74ffdr150:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp9aa0d74ffdr151:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp9aa0d74ffdr152:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp9aa0d74ffdr153:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp9aa0d74ffdr154:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp9aa0d74ffdr155:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp9aa0d74ffdr156:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp9aa0d74ffdr157:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp9aa0d74ffdr158:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp9aa0d74ffdr159:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp9aa0d74ffdr160:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp9aa0d74ffdr161:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp9aa0d74ffdr162:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp9aa0d74ffdr163:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp9aa0d74ffdr164:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp9aa0d74ffdr165:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp9aa0d74ffdr166:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp9aa0d74ffdr167:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp9aa0d74ffdr168:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9aa0d74ffdr169:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9aa0d74ffdr170:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp9aa0d74ffdr171:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp9aa0d74ffdr172:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr173:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr174:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp9aa0d74ffdr175:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9aa0d74ffdr176:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr177:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5415308308) (.v 3))) (.mul (19436078311) (.sub (.v 4) (.v 5)))) (.mul (-24851370619) (.v 6))) (.mul (-4303867928) (.sub (.v 7) (.v 5)))) (.mul (566291066) (.v 8))) (.mul (5000) (.v 6))) (.mul (581792947) (.v 9))) (.mul (2285275428) (.v 10))) (.mul (-10465281951) (.v 11))) (.mul (100) (.v 12))) (.mul (1055723594) (.v 13))) (.mul (23712042) (.v 14))) (.mul (1004830867) (.v 15))) (.k 0)
private noncomputable def lp9aa0d74ffdr178:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr179:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp9aa0d74ffdr180:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp9aa0d74ffdr181:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr182:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp9aa0d74ffdr183:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp9aa0d74ffdr184:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp9aa0d74ffdr185:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp9aa0d74ffdr186:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp9aa0d74ffdr187:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp9aa0d74ffdr188:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp9aa0d74ffdr189:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp9aa0d74ffdr190:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp9aa0d74ffdr191:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lp9aa0d74ffdr192:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 14)
private noncomputable def lp9aa0d74ffdr193:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp9aa0d74ffdr194:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp9aa0d74ffdr195:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr196:FQ.R:=.le (.mul (9) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr197:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lp9aa0d74ffdr198:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp9aa0d74ffdr199:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp9aa0d74ffdr200:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp9aa0d74ffdr201:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp9aa0d74ffdr202:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp9aa0d74ffdr203:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9aa0d74ffdr204:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp9aa0d74ffdr205:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lp9aa0d74ffdr206:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lp9aa0d74ffdr207:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp9aa0d74ffdr208:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp9aa0d74ffdr209:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp9aa0d74ffdr210:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def lp9aa0d74ffdr211:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp9aa0d74ffdr212:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9aa0d74ffdr213:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def lp9aa0d74ffdr214:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp9aa0d74ffdr215:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp9aa0d74ffdr216:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp9aa0d74ffdr217:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp9aa0d74ffdr218:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp9aa0d74ffdr219:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp9aa0d74ffdr220:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp9aa0d74ffdr221:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp9aa0d74ffdr222:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp9aa0d74ffdr223:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9aa0d74ffdr224:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr225:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9aa0d74ffdr226:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr227:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp9aa0d74ffdr228:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lp9aa0d74ffdr229:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr230:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr231:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lp9aa0d74ffdr232:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp9aa0d74ffdr233:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp9aa0d74ffdr234:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp9aa0d74ffdr235:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp9aa0d74ffdr236:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr237:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp9aa0d74ffdr238:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp9aa0d74ffdr239:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9aa0d74ffdr240:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp9aa0d74ffdr241:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp9aa0d74ffdr242:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp9aa0d74ffdr243:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lp9aa0d74ffdr244:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp9aa0d74ffdr245:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp9aa0d74ffdr246:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp9aa0d74ffdr247:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp9aa0d74ffdr248:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp9aa0d74ffdr249:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp9aa0d74ffdr250:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp9aa0d74ffdr251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp9aa0d74ffdr252:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp9aa0d74ffdr253:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp9aa0d74ffdr254:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lp9aa0d74ffdr255:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp9aa0d74ffdr256:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp9aa0d74ffdr257:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9aa0d74ffdr258:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp9aa0d74ffdr259:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9aa0d74ffdr260:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp9aa0d74ffdr261:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp9aa0d74ffdr262:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def lp9aa0d74ffdr263:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp9aa0d74ffdr264:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9aa0d74ffdr265:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp9aa0d74ffdr266:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lp9aa0d74ffdr267:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lp9aa0d74ffdr268:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9aa0d74ffdr269:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp9aa0d74ffdr270:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp9aa0d74ffdr271:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lp9aa0d74ffdr272:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lp9aa0d74ffdr273:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9aa0d74ffdr274:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp9aa0d74ffdr275:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp9aa0d74ffdr276:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp9aa0d74ffdr277:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lp9aa0d74ffdr278:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp9aa0d74ffdr279:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr280:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr281:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp9aa0d74ffdr282:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lp9aa0d74ffdr283:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp9aa0d74ffdr284:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp9aa0d74ffdr285:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp9aa0d74ffdr286:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def lp9aa0d74ffdr287:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def lp9aa0d74ffdr288:FQ.R:=.le (.v 4) (.k 180)
private noncomputable def lp9aa0d74ffdr289:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp9aa0d74ffdr290:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lp9aa0d74ffdr291:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp9aa0d74ffdr292:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def lp9aa0d74ffdr293:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp9aa0d74ffdr294:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lp9aa0d74ffdr295:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp9aa0d74ffdr296:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
@[reducible] private noncomputable def lp9aa0d74ffdc0:List FQ.C:=[⟨[lp9aa0d74ffdr0,lp9aa0d74ffdr1],[1,1]⟩,⟨[lp9aa0d74ffdr1,lp9aa0d74ffdr0],[1,1]⟩,⟨[lp9aa0d74ffdr2,lp9aa0d74ffdr3],[1,1]⟩]
private theorem lp9aa0d74ffdk0:FQ.allOk 1 lp9aa0d74ffdc0=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc1:List FQ.C:=[⟨[lp9aa0d74ffdr4,lp9aa0d74ffdr5,lp9aa0d74ffdr6],[4,1,1]⟩,⟨[lp9aa0d74ffdr4,lp9aa0d74ffdr5,lp9aa0d74ffdr7],[4,1,1]⟩,⟨[lp9aa0d74ffdr4,lp9aa0d74ffdr5,lp9aa0d74ffdr8],[4,1,1]⟩,⟨[lp9aa0d74ffdr9,lp9aa0d74ffdr10,lp9aa0d74ffdr11],[1,1,1]⟩,⟨[lp9aa0d74ffdr9,lp9aa0d74ffdr12,lp9aa0d74ffdr13],[1,1,1]⟩,⟨[lp9aa0d74ffdr14,lp9aa0d74ffdr0,lp9aa0d74ffdr15],[1,1,1]⟩]
private theorem lp9aa0d74ffdk1:FQ.allOk 2 lp9aa0d74ffdc1=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc2:List FQ.C:=[⟨[lp9aa0d74ffdr16,lp9aa0d74ffdr17],[1,1]⟩,⟨[lp9aa0d74ffdr18,lp9aa0d74ffdr19],[1,1]⟩,⟨[lp9aa0d74ffdr20,lp9aa0d74ffdr21],[1,1]⟩,⟨[lp9aa0d74ffdr21,lp9aa0d74ffdr20],[1,1]⟩,⟨[lp9aa0d74ffdr9,lp9aa0d74ffdr22,lp9aa0d74ffdr23,lp9aa0d74ffdr24],[3,1,1,2]⟩]
private theorem lp9aa0d74ffdk2:FQ.allOk 3 lp9aa0d74ffdc2=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc3:List FQ.C:=[⟨[lp9aa0d74ffdr4,lp9aa0d74ffdr25,lp9aa0d74ffdr26,lp9aa0d74ffdr27,lp9aa0d74ffdr28,lp9aa0d74ffdr29],[12,-6,1,-6,2,10]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr31,lp9aa0d74ffdr32,lp9aa0d74ffdr33,lp9aa0d74ffdr34,lp9aa0d74ffdr35],[2,2,-1,1,1,4]⟩,⟨[lp9aa0d74ffdr36,lp9aa0d74ffdr37,lp9aa0d74ffdr38,lp9aa0d74ffdr39,lp9aa0d74ffdr40,lp9aa0d74ffdr41],[4,8,-1,4,4,8]⟩]
private theorem lp9aa0d74ffdk3:FQ.allOk 5 lp9aa0d74ffdc3=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc4:List FQ.C:=[⟨[lp9aa0d74ffdr9,lp9aa0d74ffdr31,lp9aa0d74ffdr42,lp9aa0d74ffdr43,lp9aa0d74ffdr44,lp9aa0d74ffdr45,lp9aa0d74ffdr46],[10,12,-6,1,-6,2,10]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr47,lp9aa0d74ffdr48,lp9aa0d74ffdr49,lp9aa0d74ffdr50,lp9aa0d74ffdr51,lp9aa0d74ffdr52],[28,12,4,4,-1,4,12]⟩,⟨[lp9aa0d74ffdr9,lp9aa0d74ffdr53,lp9aa0d74ffdr54,lp9aa0d74ffdr55,lp9aa0d74ffdr56,lp9aa0d74ffdr57,lp9aa0d74ffdr58],[5,3,3,3,4,1,6]⟩,⟨[lp9aa0d74ffdr9,lp9aa0d74ffdr53,lp9aa0d74ffdr59,lp9aa0d74ffdr60,lp9aa0d74ffdr61,lp9aa0d74ffdr62],[2,1,1,1,-3,1]⟩]
private theorem lp9aa0d74ffdk4:FQ.allOk 6 lp9aa0d74ffdc4=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc5:List FQ.C:=[⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr54,lp9aa0d74ffdr55,lp9aa0d74ffdr63,lp9aa0d74ffdr64,lp9aa0d74ffdr65,lp9aa0d74ffdr66,lp9aa0d74ffdr67],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr54,lp9aa0d74ffdr55,lp9aa0d74ffdr63,lp9aa0d74ffdr64,lp9aa0d74ffdr65,lp9aa0d74ffdr68,lp9aa0d74ffdr67],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr54,lp9aa0d74ffdr55,lp9aa0d74ffdr63,lp9aa0d74ffdr64,lp9aa0d74ffdr65,lp9aa0d74ffdr69,lp9aa0d74ffdr67],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr47,lp9aa0d74ffdr48,lp9aa0d74ffdr55,lp9aa0d74ffdr70,lp9aa0d74ffdr71,lp9aa0d74ffdr72,lp9aa0d74ffdr73,lp9aa0d74ffdr74],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr47,lp9aa0d74ffdr48,lp9aa0d74ffdr55,lp9aa0d74ffdr70,lp9aa0d74ffdr71,lp9aa0d74ffdr72,lp9aa0d74ffdr73,lp9aa0d74ffdr75],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr48,lp9aa0d74ffdr76,lp9aa0d74ffdr71,lp9aa0d74ffdr77,lp9aa0d74ffdr78,lp9aa0d74ffdr79,lp9aa0d74ffdr80],[8,6,2,2,12,-6,1,10,6]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr47,lp9aa0d74ffdr48,lp9aa0d74ffdr55,lp9aa0d74ffdr70,lp9aa0d74ffdr71,lp9aa0d74ffdr73,lp9aa0d74ffdr78,lp9aa0d74ffdr81],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr47,lp9aa0d74ffdr48,lp9aa0d74ffdr49,lp9aa0d74ffdr82,lp9aa0d74ffdr83,lp9aa0d74ffdr84,lp9aa0d74ffdr79,lp9aa0d74ffdr85],[14,6,2,2,12,-6,1,10,6]⟩,⟨[lp9aa0d74ffdr86,lp9aa0d74ffdr87,lp9aa0d74ffdr37,lp9aa0d74ffdr88,lp9aa0d74ffdr89,lp9aa0d74ffdr90,lp9aa0d74ffdr80,lp9aa0d74ffdr91],[12,36,24,-9,4,4,28,36]⟩]
private theorem lp9aa0d74ffdk5:FQ.allOk 8 lp9aa0d74ffdc5=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc6:List FQ.C:=[⟨[lp9aa0d74ffdr9,lp9aa0d74ffdr53,lp9aa0d74ffdr54,lp9aa0d74ffdr55,lp9aa0d74ffdr92,lp9aa0d74ffdr93,lp9aa0d74ffdr94,lp9aa0d74ffdr95,lp9aa0d74ffdr96,lp9aa0d74ffdr97],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr48,lp9aa0d74ffdr76,lp9aa0d74ffdr71,lp9aa0d74ffdr98,lp9aa0d74ffdr99,lp9aa0d74ffdr100,lp9aa0d74ffdr101,lp9aa0d74ffdr102],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp9aa0d74ffdr30,lp9aa0d74ffdr47,lp9aa0d74ffdr48,lp9aa0d74ffdr49,lp9aa0d74ffdr103,lp9aa0d74ffdr94,lp9aa0d74ffdr104,lp9aa0d74ffdr105,lp9aa0d74ffdr106,lp9aa0d74ffdr107],[14,6,2,2,6,12,-6,1,10,6]⟩]
private theorem lp9aa0d74ffdk6:FQ.allOk 9 lp9aa0d74ffdc6=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc7:List FQ.C:=[⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr114,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr117,lp9aa0d74ffdr118,lp9aa0d74ffdr119,lp9aa0d74ffdr120,lp9aa0d74ffdr121],[1,566291066,10429438645,100,581792947,2285275428,5280806264,9851372119,5280822264,9719176236,16000,-5415292308,1055723594,23712042,1004830867]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr30,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr114,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr117,lp9aa0d74ffdr118,lp9aa0d74ffdr119,lp9aa0d74ffdr120,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[1,566291066,10429438645,581792947,2285275428,5280806264,9851372119,5280822264,9719176236,16000,-5415292308,1055723594,23712042,100,1004830867]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr111,lp9aa0d74ffdr125,lp9aa0d74ffdr126,lp9aa0d74ffdr127,lp9aa0d74ffdr128,lp9aa0d74ffdr129,lp9aa0d74ffdr117,lp9aa0d74ffdr130,lp9aa0d74ffdr131,lp9aa0d74ffdr132],[4,2265164264,4222894376,119999948000,400,2327171788,9141101712,9111457284,33135180824,99405482476,5741524120,60528841532,19151533807,94848168,4019323468]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr30,lp9aa0d74ffdr111,lp9aa0d74ffdr125,lp9aa0d74ffdr126,lp9aa0d74ffdr127,lp9aa0d74ffdr128,lp9aa0d74ffdr129,lp9aa0d74ffdr117,lp9aa0d74ffdr130,lp9aa0d74ffdr131,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[4,2265164264,4222894376,119999948000,2327171788,9141101712,9111457284,33135180824,99405482476,5741524120,60528841532,19151533807,94848168,400,4019323468]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr111,lp9aa0d74ffdr125,lp9aa0d74ffdr126,lp9aa0d74ffdr127,lp9aa0d74ffdr128,lp9aa0d74ffdr129,lp9aa0d74ffdr117,lp9aa0d74ffdr131,lp9aa0d74ffdr133,lp9aa0d74ffdr134],[4,2265164264,4222894376,119999948000,400,2327171788,9141101712,9111457284,33135180824,99405482476,5741524120,60528841532,94848168,15132210339,4019323468]⟩]
private theorem lp9aa0d74ffdk7:FQ.allOk 15 lp9aa0d74ffdc7=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc8:List FQ.C:=[⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr136,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr141,lp9aa0d74ffdr142],[1,566291066,1055723594,22139694492,12565706266,61115064847,3255028539,100,10474090,2867068375,408908344,44123996736,-7087963827,23712042,571318857,1004830867]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr136,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr141,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[1,566291066,1055723594,22139694492,12565706266,61115064847,3255028539,10474090,2867068375,408908344,44123996736,-7087963827,23712042,571318857,100,1004830867]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr143,lp9aa0d74ffdr141,lp9aa0d74ffdr142],[3,1698873198,3167170782,66691409816,37634274258,183973639941,9450862917,300,8726894205,1038191412,132623368368,-21305787841,71136126,10474090,1713956571,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr143,lp9aa0d74ffdr141,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[3,1698873198,3167170782,66691409816,37634274258,183973639941,9450862917,8726894205,1038191412,132623368368,-21305787841,71136126,10474090,1713956571,300,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr143,lp9aa0d74ffdr146,lp9aa0d74ffdr142],[3,1698873198,3167170782,9587998861,14669359128,300,55338211323,6855826284,10489054329,34114305522,27942842739,-25895687083,71136126,581792947,64065105528,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr143,lp9aa0d74ffdr146,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[3,1698873198,3167170782,9587998861,14669359128,55338211323,6855826284,10489054329,34114305522,27942842739,-25895687083,71136126,581792947,64065105528,300,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr148,lp9aa0d74ffdr142,lp9aa0d74ffdr149],[2,1132582132,2111447188,7552152789,4490490814,37056005644,18628561826,200,15132210383,54345929292,-8525583624,47424084,10561659527,581792947,2009661734,5817929470]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr150],[2,1132582132,2111447188,35060274060,38383444300,6992702886,200,5817929470,15132210383,1327438656,54345929292,-8525583624,47424084,10561659527,2009661734,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr142,lp9aa0d74ffdr151,lp9aa0d74ffdr152],[10,5662910660,10557235940,80631908770,183753375820,1000,35726840630,22852754280,48237900990,99780002410,142096670500,-42627918120,237120420,10048308670,331859664,2577105071]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr155,lp9aa0d74ffdr142,lp9aa0d74ffdr156],[2,1132582132,2111447188,8723183784,1327438656,9901667621,200,15132210383,29336277672,7555863210,-8525583624,47424084,10561659527,8726894205,2009661734,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr142,lp9aa0d74ffdr157],[12,6795492792,12668683128,116358781400,244397946792,7964631936,1200,23271717880,27423305136,41956217316,111771370956,186445268472,-51153501744,284544504,12057970404,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr158],[24,13590985584,25337366256,55718256648,134797281280,15929263872,223542741912,2400,23271717880,181586524596,419433972704,-102307003488,569089008,126739914324,24115940808,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr148,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[2,1132582132,2111447188,14544855675,52368850072,1327438656,5817929470,8139507497,6992702886,54345929292,-8525583624,47424084,3568956641,581792947,200,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr159,lp9aa0d74ffdr149],[2,1132582132,2111447188,15204832582,4490490814,18628561826,200,15132210383,35817926470,18528002822,-8525583624,47424084,10561659527,2009661734,581792947,5817929470]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr150],[2,1132582132,2111447188,14541113254,1327438656,6992702886,200,5817929470,15132210383,35154207142,19191722150,-8525583624,47424084,10561659527,2009661734,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr160,lp9aa0d74ffdr151,lp9aa0d74ffdr152],[10,5662910660,10557235940,91876687910,1000,35726840630,67757737415,7903314500,142096670500,-42627918120,237120420,44904983135,10048308670,11244779140,331859664,2577105071]⟩]
private theorem lp9aa0d74ffdk8:FQ.allOk 16 lp9aa0d74ffdc8=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc9:List FQ.C:=[⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr155,lp9aa0d74ffdr161,lp9aa0d74ffdr142,lp9aa0d74ffdr156],[10,5662910660,10557235940,59824356810,55647052260,66101321305,1000,75661051915,177823511130,-42627918120,237120420,52808297635,33678681105,331859664,10048308670,2577105071]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr157],[12,6795492792,12668683128,4587410444,20855204880,7964631936,111771370956,1200,23271717880,90793262298,186445268472,-51153501744,284544504,63369957162,12057970404,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr160,lp9aa0d74ffdr162,lp9aa0d74ffdr149],[2,1132582132,2111447188,4490490814,2148428824,30264420766,200,15132210383,31074211412,-8525583624,47424084,10561659527,2009661734,1174741416,581792947,5817929470]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr160,lp9aa0d74ffdr151,lp9aa0d74ffdr152],[10,5662910660,10557235940,3161325800,96618676610,1000,32565514830,75661051915,148419322100,-42627918120,237120420,52808297635,10048308670,12825442040,173793374,2735171361]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr161,lp9aa0d74ffdr142,lp9aa0d74ffdr160,lp9aa0d74ffdr163],[4,2265164264,4222894376,8980981628,4296857648,48892982592,400,30264420766,62148422824,-17051167248,94848168,21123319054,581792947,4019323468,5258447567,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr164],[12,6795492792,12668683128,4587410444,20855204880,7964631936,111771370956,1200,23271717880,90793262298,186445268472,-51153501744,284544504,63369957162,12057970404,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr165],[24,13590985584,25337366256,55718256648,134797281280,15929263872,223542741912,2400,23271717880,181586524596,419433972704,-102307003488,569089008,126739914324,24115940808,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr166,lp9aa0d74ffdr159],[2,1132582132,2111447188,15204832582,4490490814,200,8139507497,6992702886,28825223584,25520705708,-8525583624,47424084,3568956641,2009661734,5817929470,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr110,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr142,lp9aa0d74ffdr166,lp9aa0d74ffdr162],[2,1132582132,2111447188,17453820410,4490490814,39405552476,200,4570550856,6992702886,18628561826,31074211412,-8525583624,47424084,2009661734,5817929470,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr110,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr161,lp9aa0d74ffdr142,lp9aa0d74ffdr163],[4,2265164264,4222894376,8980981628,14813752782,400,9141101712,37257123652,48892982592,18513887799,43634535025,-17051167248,94848168,581792947,4019323468,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr110,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr142,lp9aa0d74ffdr166,lp9aa0d74ffdr164],[12,6795492792,12668683128,116358781400,15307085944,236433314856,1200,27423305136,41956217316,111771370956,186445268472,-51153501744,284544504,12057970404,23271717880,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr166,lp9aa0d74ffdr165],[24,13590985584,25337366256,55718256648,7342454008,118868017408,223542741912,2400,181586524596,419433972704,-102307003488,569089008,126739914324,24115940808,23271717880,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr161,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[2,1132582132,2111447188,8726862205,10308420284,16133834596,17453788410,4570550856,30264420766,30264420766,7802493532,-8525583624,47424084,581792947,200,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr167,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr155,lp9aa0d74ffdr168,lp9aa0d74ffdr142],[2,1132582132,2111447188,15111726420,1327470656,200,8574196965,15132210383,1327438656,36892140882,-8525583624,47424084,10561659527,8726894205,581792947,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr167,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr155,lp9aa0d74ffdr168,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[2,1132582132,2111447188,15111726420,1327470656,8574196965,15132210383,1327438656,36892140882,-8525583624,47424084,10561659527,8726894205,581792947,200,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr159,lp9aa0d74ffdr149],[2,1132582132,2111447188,33732835404,4490490814,37056005644,18628561826,200,15132210383,54345929292,-8525583624,47424084,10561659527,2009661734,581792947,5817929470]⟩]
private theorem lp9aa0d74ffdk9:FQ.allOk 16 lp9aa0d74ffdc9=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc10:List FQ.C:=[⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr142,lp9aa0d74ffdr152],[2,1132582132,2111447188,3170473000,200,5817929470,4570550856,6992702886,1327438656,18628561826,12292952346,18781259066,-8525583624,47424084,2009661734,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr169,lp9aa0d74ffdr142,lp9aa0d74ffdr156],[22,12458403452,23225919068,24713886387,2851963194,2200,50276059416,76919731746,204914180086,125085786914,263273974378,-93781419864,521664924,1745378841,22106279074,4654343576]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr142,lp9aa0d74ffdr157],[12,6795492792,12668683128,2124439940,1200,23271717880,27423305136,41956217316,7964631936,111771370956,64246295076,122198973396,-51153501744,284544504,12057970404,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr142,lp9aa0d74ffdr158],[24,13590985584,25337366256,4248879880,2400,23271717880,54846610272,83912434632,15929263872,223542741912,128492590152,290941382552,-102307003488,569089008,24115940808,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr114,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr162,lp9aa0d74ffdr149],[2,1132582132,2111447188,3315749398,2148428824,29089679350,200,14544839675,1174741416,31074211412,-8525583624,47424084,9974288819,2009661734,581792947,5817929470]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr150],[2,1132582132,2111447188,15868551910,200,5817929470,8139507497,1327438656,6992702886,28161504256,26184425036,-8525583624,47424084,3568956641,2009661734,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr151,lp9aa0d74ffdr152],[2,1132582132,2111447188,3221372080,18679460906,200,5868828550,15132210383,1276539576,30972413252,-8525583624,47424084,10561659527,2009661734,2544954,579247993]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr169,lp9aa0d74ffdr142,lp9aa0d74ffdr156],[22,12458403452,23225919068,83073680679,2851963194,116719588584,204914180086,2200,166454314213,388359761292,-93781419864,521664924,116178254797,1745378841,22106279074,4654343576]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr157],[12,6795492792,12668683128,12552042380,20855204880,111771370956,1200,23271717880,90793262298,7964631936,186445268472,-51153501744,284544504,63369957162,12057970404,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr169,lp9aa0d74ffdr142,lp9aa0d74ffdr163],[22,12458403452,23225919068,24713886387,2851963194,204914180086,2200,166454314213,329999967000,58359794292,-93781419864,521664924,116178254797,1745378841,22106279074,4654343576]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr164],[12,6795492792,12668683128,11680383992,7964631936,111771370956,1200,23271717880,90793262298,181857858028,4587410444,-51153501744,284544504,63369957162,12057970404,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr165],[24,13590985584,25337366256,71647520520,134797281280,223542741912,2400,23271717880,181586524596,15929263872,419433972704,-102307003488,569089008,126739914324,24115940808,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr143,lp9aa0d74ffdr169,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[25,14157276650,26393089850,71002059185,282407423220,407764173085,57131885700,87408786075,284285879350,232857022825,-100124285155,592801050,1289102029,5338758794,2500,25120771675]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr110,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr170,lp9aa0d74ffdr142,lp9aa0d74ffdr156],[20,11325821320,21114471880,21964176555,2000,45705508560,69927028860,13274386560,186285618260,107077158460,261844250360,-85255836240,474240840,1745378841,20096617340,4072550629]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr152],[2,1132582132,2111447188,3475867480,152697240,18628561826,200,5817929470,15132210383,1174741416,31074211412,-8525583624,47424084,10561659527,2009661734,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr170,lp9aa0d74ffdr142,lp9aa0d74ffdr156],[20,11325821320,21114471880,84248422095,151117264200,13274386560,186285618260,2000,151322103830,368921408820,-85255836240,474240840,105616595270,1745378841,20096617340,4072550629]⟩]
private theorem lp9aa0d74ffdk10:FQ.allOk 16 lp9aa0d74ffdc10=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc11:List FQ.C:=[⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr154,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr142,lp9aa0d74ffdr157],[12,6795492792,12668683128,11680383992,7964631936,111771370956,1200,23271717880,90793262298,181857858028,4587410444,-51153501744,284544504,63369957162,12057970404,581792947]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr147,lp9aa0d74ffdr170,lp9aa0d74ffdr142,lp9aa0d74ffdr163],[20,11325821320,21114471880,84248422095,151117264200,13274386560,186285618260,2000,151322103830,368921408820,-85255836240,474240840,105616595270,1745378841,20096617340,4072550629]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr139,lp9aa0d74ffdr140,lp9aa0d74ffdr143,lp9aa0d74ffdr170,lp9aa0d74ffdr122,lp9aa0d74ffdr123],[30,16988731980,31671707820,82533091625,306856355100,553382113230,68558262840,104890543290,341143055220,279428427390,-125487900980,711361260,479170676,8008138191,3000,30144926010]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr136,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr141,lp9aa0d74ffdr173],[1,566291066,1055723594,22139694492,12565706266,61115064847,3255028539,100,10474090,2867068375,408908344,44123996736,-7087963827,23712042,571318857,1004830867]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr143,lp9aa0d74ffdr141,lp9aa0d74ffdr173],[3,1698873198,3167170782,66691409816,37634274258,183973639941,9450862917,300,8726894205,1038191412,132623368368,-21305787841,71136126,10474090,1713956571,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr143,lp9aa0d74ffdr146,lp9aa0d74ffdr173],[3,1698873198,3167170782,9587998861,14669359128,300,55338211323,6855826284,10489054329,34114305522,27942842739,-25895687083,71136126,581792947,64065105528,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr147,lp9aa0d74ffdr148,lp9aa0d74ffdr173],[2,1132582132,2111447188,14544855675,52368850072,1327438656,200,5817929470,8139507497,6992702886,54345929292,-8525583624,47424084,3568956641,581792947,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr161,lp9aa0d74ffdr173],[2,1132582132,2111447188,8726862205,10308420284,16133834596,200,17453788410,4570550856,30264420766,30264420766,7802493532,-8525583624,47424084,581792947,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr167,lp9aa0d74ffdr125,lp9aa0d74ffdr128,lp9aa0d74ffdr116,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr147,lp9aa0d74ffdr155,lp9aa0d74ffdr168,lp9aa0d74ffdr173],[2,1132582132,2111447188,15111726420,1327470656,200,8574196965,15132210383,1327438656,36892140882,-8525583624,47424084,10561659527,8726894205,581792947,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr143,lp9aa0d74ffdr169,lp9aa0d74ffdr173],[25,14157276650,26393089850,71002059185,282407423220,2500,407764173085,57131885700,87408786075,284285879350,232857022825,-100124285155,592801050,1289102029,5338758794,25120771675]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr171,lp9aa0d74ffdr172,lp9aa0d74ffdr143,lp9aa0d74ffdr170,lp9aa0d74ffdr173],[30,16988731980,31671707820,82533091625,306856355100,3000,553382113230,68558262840,104890543290,341143055220,279428427390,-125487900980,711361260,479170676,8008138191,30144926010]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr174,lp9aa0d74ffdr110,lp9aa0d74ffdr136,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr141,lp9aa0d74ffdr173],[1,566291066,1055723594,22139694492,9310677727,58945045821,2170019026,100,10474090,697049349,3663936883,44123996736,7087963827,23712042,571318857,1004830867]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr137,lp9aa0d74ffdr138,lp9aa0d74ffdr116,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr143,lp9aa0d74ffdr141,lp9aa0d74ffdr173],[3,1698873198,3167170782,66691409816,37634274258,183973639941,9450862917,300,8726894205,1038191412,132623368368,21305787841,71136126,10474090,1713956571,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr143,lp9aa0d74ffdr146,lp9aa0d74ffdr173],[3,1698873198,3167170782,9587998861,14669359128,300,55338211323,6855826284,10489054329,34114305522,27942842739,25895687083,71136126,581792947,64065105528,3014492601]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr135,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr125,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr147,lp9aa0d74ffdr148,lp9aa0d74ffdr173],[2,1132582132,2111447188,14544855675,52368850072,1327438656,200,5817929470,8139507497,6992702886,54345929292,8525583624,47424084,3568956641,581792947,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr115,lp9aa0d74ffdr116,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr161,lp9aa0d74ffdr173],[2,1132582132,2111447188,8726862205,10308420284,16133834596,200,17453788410,4570550856,30264420766,30264420766,7802493532,8525583624,47424084,581792947,2009661734]⟩]
private theorem lp9aa0d74ffdk11:FQ.allOk 16 lp9aa0d74ffdc11=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc12:List FQ.C:=[⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr92,lp9aa0d74ffdr110,lp9aa0d74ffdr167,lp9aa0d74ffdr125,lp9aa0d74ffdr116,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr147,lp9aa0d74ffdr155,lp9aa0d74ffdr168,lp9aa0d74ffdr173],[2,1132582132,2111447188,15111726420,1327438656,32000,200,9901635621,15132210383,36892140882,8525583624,47424084,10561659527,8726894205,581792947,2009661734]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr143,lp9aa0d74ffdr169,lp9aa0d74ffdr173],[25,14157276650,26393089850,71002059185,282407423220,2500,407764173085,57131885700,87408786075,284285879350,232857022825,100124285155,592801050,1289102029,5338758794,25120771675]⟩,⟨[lp9aa0d74ffdr108,lp9aa0d74ffdr109,lp9aa0d74ffdr124,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr110,lp9aa0d74ffdr145,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr128,lp9aa0d74ffdr115,lp9aa0d74ffdr175,lp9aa0d74ffdr176,lp9aa0d74ffdr143,lp9aa0d74ffdr170,lp9aa0d74ffdr173],[30,16988731980,31671707820,82533091625,306856355100,3000,553382113230,68558262840,104890543290,341143055220,279428427390,125487900980,711361260,479170676,8008138191,30144926010]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr126,lp9aa0d74ffdr180,lp9aa0d74ffdr122,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr182,lp9aa0d74ffdr183],[1,1055723594,24851365619,3817775938,1908884969,3239725412,3239725412,100,581792947,2285275428,15132210383,566291066,26844880705,266035629,23712042,18371935795,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr126,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr182,lp9aa0d74ffdr184,lp9aa0d74ffdr185,lp9aa0d74ffdr183],[1,1055723594,24851365619,3817775938,1908884969,3239725412,3239725412,100,581792947,2285275428,15132210383,266035629,23712042,18371935795,26844880705,-566291066,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr126,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr182,lp9aa0d74ffdr186,lp9aa0d74ffdr187,lp9aa0d74ffdr183],[3,3167170782,74554096857,11453327814,5726654907,9719176236,9719176236,300,1745378841,6855826284,45396631149,798106887,71136126,55115807385,-79968351049,566291066,3014492601]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr126,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr182,lp9aa0d74ffdr188,lp9aa0d74ffdr189,lp9aa0d74ffdr183],[1,1055723594,24851365619,3817775938,1908884969,3239725412,3239725412,100,581792947,2285275428,15132210383,266035629,23712042,18371935795,26278589639,566291066,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr126,lp9aa0d74ffdr180,lp9aa0d74ffdr190,lp9aa0d74ffdr191,lp9aa0d74ffdr192,lp9aa0d74ffdr171,lp9aa0d74ffdr120,lp9aa0d74ffdr183],[1,16378420709,22189711733,1908884969,3239725412,3239725412,100,581792947,2285275428,15132210383,566291066,9898990885,8472944910,23712042,194899503,1055723594,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr167,lp9aa0d74ffdr127,lp9aa0d74ffdr114,lp9aa0d74ffdr193,lp9aa0d74ffdr194,lp9aa0d74ffdr195,lp9aa0d74ffdr196,lp9aa0d74ffdr197,lp9aa0d74ffdr39,lp9aa0d74ffdr90],[1,566291066,14867792617,100,581792947,2285275428,9719176236,21000,15132189383,-5415287308,10465281951,1055723594,23712042,1004830867,29999997000,9719155236]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr167,lp9aa0d74ffdr198,lp9aa0d74ffdr194,lp9aa0d74ffdr195,lp9aa0d74ffdr196,lp9aa0d74ffdr197,lp9aa0d74ffdr199,lp9aa0d74ffdr200],[1,566291066,19999981000,10000007000,2707654154,2707654154,100,581792947,2285275428,4851384619,7292346846,10465281951,1055723594,23712042,1004830867,20280826764,15132210383]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr127,lp9aa0d74ffdr138,lp9aa0d74ffdr193,lp9aa0d74ffdr194,lp9aa0d74ffdr195,lp9aa0d74ffdr196,lp9aa0d74ffdr197,lp9aa0d74ffdr39,lp9aa0d74ffdr201,lp9aa0d74ffdr202],[1,566291066,24851365619,5148616381,100,581792947,9719176236,15132210383,4303867928,10465281951,1055723594,23712042,1004830867,29999997000,24851386619,2285275428]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr198,lp9aa0d74ffdr194,lp9aa0d74ffdr195,lp9aa0d74ffdr196,lp9aa0d74ffdr197,lp9aa0d74ffdr27,lp9aa0d74ffdr200,lp9aa0d74ffdr203],[1,566291066,6479429824,20280826764,2707654154,2707654154,100,581792947,2285275428,532071258,10465281951,1055723594,23712042,1004830867,17041095352,15132210383,18371935795]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr194,lp9aa0d74ffdr204,lp9aa0d74ffdr173,lp9aa0d74ffdr205,lp9aa0d74ffdr206,lp9aa0d74ffdr200,lp9aa0d74ffdr39],[1,566291066,1055723594,24851365619,20280826764,3239725412,3239725412,100,581792947,2285275428,10465281951,266035629,23712042,1004830867,18371935795,15132210383,17041095352]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr194,lp9aa0d74ffdr123,lp9aa0d74ffdr207,lp9aa0d74ffdr208,lp9aa0d74ffdr209,lp9aa0d74ffdr210,lp9aa0d74ffdr200,lp9aa0d74ffdr211],[1,566291066,1055723594,24851365619,29999997000,100,581792947,2285275428,10465281951,23712042,1075966982,1004830867,60000000000,15132210383,15132210383,9719176236]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr194,lp9aa0d74ffdr207,lp9aa0d74ffdr123,lp9aa0d74ffdr208,lp9aa0d74ffdr39,lp9aa0d74ffdr200,lp9aa0d74ffdr202,lp9aa0d74ffdr212],[1,566291066,1055723594,6479429824,20280826764,3239725412,3239725412,100,581792947,10465281951,266035629,23712042,1004830867,17041095352,15132210383,2285275428,18371935795]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr194,lp9aa0d74ffdr207,lp9aa0d74ffdr123,lp9aa0d74ffdr208,lp9aa0d74ffdr39,lp9aa0d74ffdr200,lp9aa0d74ffdr213],[1,566291066,1055723594,24851365619,20280826764,3239725412,3239725412,100,581792947,2285275428,10465281951,266035629,23712042,1004830867,17041095352,15132210383,18371935795]⟩]
private theorem lp9aa0d74ffdk12:FQ.allOk 16 lp9aa0d74ffdc12=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc13:List FQ.C:=[⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr214,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr215,lp9aa0d74ffdr125,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr122,lp9aa0d74ffdr217,lp9aa0d74ffdr182,lp9aa0d74ffdr218],[1,1055723594,24851365608,24586953447,19438337495,9719176368,100,581792936,11,2285275428,10561659494,11,566291066,20365429793,23712042,15132210339,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr122,lp9aa0d74ffdr219,lp9aa0d74ffdr217,lp9aa0d74ffdr220,lp9aa0d74ffdr218],[2,2111447188,49702731238,18515330574,17359229522,13828225142,13828225142,200,1163585894,4570550856,35874548096,22046322954,1132582132,24294664138,2054524431,47424084,22046322954,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr122,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr220,lp9aa0d74ffdr183],[6,6334341564,149108193714,55545991722,16203140470,35874548096,41484675426,41484675426,600,3490757682,13711652568,30264420766,3397746396,72883992414,12619375251,142272252,66138968862,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr220,lp9aa0d74ffdr184,lp9aa0d74ffdr185,lp9aa0d74ffdr183],[6,6334341564,149108193714,55545991722,16203140470,35874548096,41484675426,41484675426,600,3490757682,13711652568,30264420766,12619375251,142272252,66138968862,72883992414,-3397746396,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr220,lp9aa0d74ffdr186,lp9aa0d74ffdr187,lp9aa0d74ffdr183],[6,6334341564,149108193714,55545991722,16203140470,35874548096,41484675426,41484675426,600,3490757682,13711652568,30264420766,12619375251,142272252,66138968862,-71751410282,1132582132,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr139,lp9aa0d74ffdr181,lp9aa0d74ffdr220,lp9aa0d74ffdr188,lp9aa0d74ffdr189,lp9aa0d74ffdr183],[6,6334341564,149108193714,55545991722,16203140470,35874548096,41484675426,41484675426,600,3490757682,13711652568,30264420766,12619375251,142272252,66138968862,69486246018,3397746396,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr215,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr190,lp9aa0d74ffdr191,lp9aa0d74ffdr222,lp9aa0d74ffdr192,lp9aa0d74ffdr175,lp9aa0d74ffdr183],[1,1055723594,21363524962,27995794154,16031372511,100,2285275428,581792947,13386831542,581792947,566291066,9898990885,2906047710,16700691600,23712042,2588549097,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr215,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr190,lp9aa0d74ffdr191,lp9aa0d74ffdr222,lp9aa0d74ffdr223,lp9aa0d74ffdr224,lp9aa0d74ffdr183],[1,1055723594,21363524962,27995794154,16031372511,100,2285275428,581792947,13386831542,581792947,566291066,9898990885,2906047710,16700691600,2517412971,23712042,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr215,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr190,lp9aa0d74ffdr191,lp9aa0d74ffdr222,lp9aa0d74ffdr225,lp9aa0d74ffdr181,lp9aa0d74ffdr183],[1,1055723594,21363524962,27995794154,16031372511,100,2285275428,581792947,13386831542,581792947,566291066,9898990885,2906047710,16700691600,2517412971,23712042,1004830867]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr126,lp9aa0d74ffdr122,lp9aa0d74ffdr198,lp9aa0d74ffdr120,lp9aa0d74ffdr226,lp9aa0d74ffdr227,lp9aa0d74ffdr228,lp9aa0d74ffdr205],[2,1132582132,49702731238,3817781938,5415308308,5415308308,200,1163585894,4570550856,3817769938,34082190704,52557179278,1064142516,2111447188,47424084,18371935795,18371935795,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr126,lp9aa0d74ffdr122,lp9aa0d74ffdr198,lp9aa0d74ffdr229,lp9aa0d74ffdr230,lp9aa0d74ffdr227,lp9aa0d74ffdr231,lp9aa0d74ffdr208],[2,1132582132,49702731238,3817781938,5415308308,5415308308,200,1163585894,4570550856,3817769938,34082190704,52557179278,1064142516,2111447188,47424084,18371935795,18371935795,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr126,lp9aa0d74ffdr198,lp9aa0d74ffdr194,lp9aa0d74ffdr229,lp9aa0d74ffdr196,lp9aa0d74ffdr227,lp9aa0d74ffdr232,lp9aa0d74ffdr208],[2,1132582132,49702731238,3817781938,5415308308,5415308308,200,1163585894,4570550856,3817769938,34082190704,1064142516,20930563902,2111447188,47424084,18371935795,18371935795,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr198,lp9aa0d74ffdr194,lp9aa0d74ffdr195,lp9aa0d74ffdr196,lp9aa0d74ffdr227,lp9aa0d74ffdr197,lp9aa0d74ffdr27,lp9aa0d74ffdr200,lp9aa0d74ffdr232],[2,1132582132,49702731238,3817781938,5415308308,5415308308,200,1163585894,4570550856,1064142516,20930563902,2111447188,47424084,18371935795,2009661734,34082190704,30264420766,18371935795]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr122,lp9aa0d74ffdr233,lp9aa0d74ffdr234,lp9aa0d74ffdr235,lp9aa0d74ffdr171,lp9aa0d74ffdr120,lp9aa0d74ffdr236,lp9aa0d74ffdr183],[4,2265164264,69405459476,15264443266,60000006000,400,2327171788,1773309845,7367791867,15264419266,48667716728,30000003000,5858881790,-45264422266,9584693192,4222894376,94848168,4019323468]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr215,lp9aa0d74ffdr237,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr204,lp9aa0d74ffdr173,lp9aa0d74ffdr205,lp9aa0d74ffdr200,lp9aa0d74ffdr27,lp9aa0d74ffdr238,lp9aa0d74ffdr239],[1,566291066,1055723594,33901270766,100,2285275428,581792947,21936849123,16700691600,43866665151,-2517412971,23712042,1004830867,15132210383,8063147877,16118898653,46206421795]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr240,lp9aa0d74ffdr126,lp9aa0d74ffdr122,lp9aa0d74ffdr235,lp9aa0d74ffdr204,lp9aa0d74ffdr173,lp9aa0d74ffdr205,lp9aa0d74ffdr202,lp9aa0d74ffdr241],[2,1132582132,2111447188,49702731238,18515330574,13828225142,13828225142,200,1163585894,25577327334,4687093432,23162082006,-22046322954,4206458417,47424084,2009661734,4570550856,22046322954]⟩]
private theorem lp9aa0d74ffdk13:FQ.allOk 17 lp9aa0d74ffdc13=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc14:List FQ.C:=[⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr122,lp9aa0d74ffdr233,lp9aa0d74ffdr235,lp9aa0d74ffdr242,lp9aa0d74ffdr120,lp9aa0d74ffdr142,lp9aa0d74ffdr243],[2,1132582132,35874506096,4687105432,3531004380,27656450284,200,1163585894,1765487191,2805063665,8218097812,23162082006,13828225142,-22046322954,4206458417,2111447188,47424084,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr135,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr207,lp9aa0d74ffdr123,lp9aa0d74ffdr208,lp9aa0d74ffdr39,lp9aa0d74ffdr200,lp9aa0d74ffdr244,lp9aa0d74ffdr212],[1,566291066,1055723594,9719197236,30000003000,100,581792947,2285275428,9719176236,29903634423,-1353827077,23712042,1004830867,29999997000,15132210383,9719176236,34570562855]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr215,lp9aa0d74ffdr122,lp9aa0d74ffdr235,lp9aa0d74ffdr207,lp9aa0d74ffdr123,lp9aa0d74ffdr208,lp9aa0d74ffdr200,lp9aa0d74ffdr245],[2,1132582132,2111447188,280638233824,184708596828,8308954020,88112295262,88112295262,200,4570550856,1163585894,208841352790,-114885958346,39021321689,47424084,2009661734,30264420766,116049544240]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr240,lp9aa0d74ffdr122,lp9aa0d74ffdr235,lp9aa0d74ffdr207,lp9aa0d74ffdr123,lp9aa0d74ffdr208,lp9aa0d74ffdr39,lp9aa0d74ffdr202,lp9aa0d74ffdr241],[2,1132582132,2111447188,49702731238,18515330574,13828225142,13828225142,200,1163585894,30264420766,23162082006,-22046322954,4206458417,47424084,2009661734,4687093432,4570550856,22046322954]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr207,lp9aa0d74ffdr123,lp9aa0d74ffdr208,lp9aa0d74ffdr27,lp9aa0d74ffdr238,lp9aa0d74ffdr200,lp9aa0d74ffdr213],[1,566291066,1055723594,24851365619,30000003000,100,581792947,2285275428,9719176236,29903634423,-1353827077,23712042,1004830867,29999997000,9719176236,15132210383,34570562855]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr215,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr249,lp9aa0d74ffdr250],[6,3397746396,57981282401,84843306303,600,62844540,25893756057,10206791607,73924501063,228769121832,35974858584,224631931118,-42527782962,6334341564,142272252,3427913142,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr221,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr147,lp9aa0d74ffdr251,lp9aa0d74ffdr250,lp9aa0d74ffdr39,lp9aa0d74ffdr252],[8,4530328528,198810924952,142258808904,37257123652,800,60528841532,-13985405772,55751444064,12104087299,8445788752,189696336,42246638108,2327171788,8038646936,239999976000,184825687180]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr147,lp9aa0d74ffdr253,lp9aa0d74ffdr251,lp9aa0d74ffdr250,lp9aa0d74ffdr254],[10,5662910660,896863492400,1079311074084,1379311044084,1000,75661051915,1048185806230,2201024431970,-413374240790,10557235940,237120420,52808297635,648349836210,39983597002,10048308670,74149264534]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr147,lp9aa0d74ffdr253,lp9aa0d74ffdr255,lp9aa0d74ffdr251,lp9aa0d74ffdr250,lp9aa0d74ffdr39,lp9aa0d74ffdr256,lp9aa0d74ffdr1],[18,10193239188,1800,136189893447,107152102398,402679279914,-76730252616,19003024692,426816756,95054935743,35717493466,241521037304,5236136523,18086955606,298478908696,222447793602,162959754574]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr147,lp9aa0d74ffdr253,lp9aa0d74ffdr250,lp9aa0d74ffdr257,lp9aa0d74ffdr39,lp9aa0d74ffdr258,lp9aa0d74ffdr209],[2,1132582132,19438310472,200,15132210383,9719176236,40368916374,-2707654154,2111447188,47424084,10561659527,9719176236,2009661734,39983597002,59999994000,1163585894,60000006000]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr251,lp9aa0d74ffdr250,lp9aa0d74ffdr27,lp9aa0d74ffdr238,lp9aa0d74ffdr200],[6,3397746396,149108193714,14281263088,600,13711652568,35717367466,92412843590,134226426638,-25576750872,6334341564,142272252,1745378841,6028985202,-189651392360,18263579056,90793262298]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr221,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr147,lp9aa0d74ffdr259,lp9aa0d74ffdr39,lp9aa0d74ffdr250,lp9aa0d74ffdr252],[8,4530328528,291897796472,235345680424,13985405772,800,60528841532,-37257123652,9208008304,29557875709,8445788752,189696336,42246638108,2327171788,286543411760,8038646936,254640840820]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr237,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr147,lp9aa0d74ffdr260,lp9aa0d74ffdr261,lp9aa0d74ffdr250],[2,1132582132,29427831622,25128004068,200,15132210383,85127998068,40230900098,107882067938,75771099386,-14343513094,2111447188,47424084,10561659527,18628561826,1163585894,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr237,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr248,lp9aa0d74ffdr120,lp9aa0d74ffdr224,lp9aa0d74ffdr147,lp9aa0d74ffdr260,lp9aa0d74ffdr261,lp9aa0d74ffdr250],[2,1132582132,25128004068,29427831622,200,15132210383,55700166446,40230900098,107882067938,75771099386,-14343513094,2111447188,47424084,10561659527,18628561826,1163585894,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr215,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr194,lp9aa0d74ffdr225,lp9aa0d74ffdr262,lp9aa0d74ffdr249,lp9aa0d74ffdr183],[6,3397746396,6334341564,57981282401,84843306303,600,62844540,25893756057,10206791607,73924501063,228769121832,35974858584,224631931118,42527782962,142272252,3427913142,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr194,lp9aa0d74ffdr225,lp9aa0d74ffdr262,lp9aa0d74ffdr147,lp9aa0d74ffdr255,lp9aa0d74ffdr251,lp9aa0d74ffdr183],[6,3397746396,6334341564,112581035602,138842971160,3982315968,600,45396631149,35717367466,74149264534,134226426638,25576750872,142272252,31684978581,18263579056,1745378841,6028985202]⟩]
private theorem lp9aa0d74ffdk14:FQ.allOk 17 lp9aa0d74ffdc14=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc15:List FQ.C:=[⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr221,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr225,lp9aa0d74ffdr262,lp9aa0d74ffdr147,lp9aa0d74ffdr263,lp9aa0d74ffdr259,lp9aa0d74ffdr39,lp9aa0d74ffdr183],[12,6795492792,12668683128,353940385189,20978108658,1200,90793262298,127320420410,326075575752,268452853276,51153501744,284544504,63369957162,14471370297,3490757682,444286487937,12057970404]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr237,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr225,lp9aa0d74ffdr262,lp9aa0d74ffdr147,lp9aa0d74ffdr260,lp9aa0d74ffdr261,lp9aa0d74ffdr183],[2,1132582132,2111447188,29427831622,25128004068,200,15132210383,85127998068,40230900098,107882067938,75771099386,14343513094,47424084,10561659527,18628561826,1163585894,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr215,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr194,lp9aa0d74ffdr181,lp9aa0d74ffdr264,lp9aa0d74ffdr249,lp9aa0d74ffdr183],[6,3397746396,6334341564,57981282401,84843306303,600,62844540,25893756057,10206791607,73924501063,228769121832,35974858584,224631931118,142272252,42527782962,3427913142,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr194,lp9aa0d74ffdr181,lp9aa0d74ffdr264,lp9aa0d74ffdr147,lp9aa0d74ffdr255,lp9aa0d74ffdr251,lp9aa0d74ffdr183],[6,3397746396,6334341564,112581035602,138842971160,3982315968,600,45396631149,35717367466,74149264534,134226426638,142272252,25576750872,31684978581,18263579056,1745378841,6028985202]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr221,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr181,lp9aa0d74ffdr264,lp9aa0d74ffdr147,lp9aa0d74ffdr263,lp9aa0d74ffdr259,lp9aa0d74ffdr39,lp9aa0d74ffdr183],[12,6795492792,12668683128,353940385189,20978108658,1200,90793262298,127320420410,326075575752,268452853276,284544504,51153501744,63369957162,14471370297,3490757682,444286487937,12057970404]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr237,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr194,lp9aa0d74ffdr181,lp9aa0d74ffdr264,lp9aa0d74ffdr147,lp9aa0d74ffdr260,lp9aa0d74ffdr261,lp9aa0d74ffdr183],[2,1132582132,2111447188,29427831622,25128004068,200,15132210383,85127998068,40230900098,107882067938,75771099386,47424084,14343513094,10561659527,18628561826,1163585894,2009661734]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr233,lp9aa0d74ffdr235,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr266],[2,2111447188,35874506096,4687105432,3531004380,27656450284,200,1163585894,1765487191,2805063665,8218097812,13828225142,-22046322954,-24294664138,-1132582132,47424084,2009661734,4206458417]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr233,lp9aa0d74ffdr235,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr267,lp9aa0d74ffdr120],[2,35874506096,4687105432,3531004380,27656450284,200,1163585894,1765487191,2805063665,8218097812,13828225142,-22046322954,-24294664138,-1132582132,47424084,2009661734,4206458417,2111447188]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr215,lp9aa0d74ffdr126,lp9aa0d74ffdr216,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr268,lp9aa0d74ffdr249],[6,6334341564,57981282401,84843306303,600,62844540,25893756057,10206791607,73924501063,228769121832,35974858584,221234184722,-3397746396,142272252,6028985202,42527782962,3427913142]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr48,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr268,lp9aa0d74ffdr147,lp9aa0d74ffdr253,lp9aa0d74ffdr255,lp9aa0d74ffdr251,lp9aa0d74ffdr269],[30,31671707820,5928523699452,5931660117052,3000,226983155745,3144557418690,6586084563930,-16988731980,711361260,30144926010,1240122722370,158424892905,1048186016230,896863492400,119950791006,222447793602]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr221,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr268,lp9aa0d74ffdr147,lp9aa0d74ffdr255,lp9aa0d74ffdr251,lp9aa0d74ffdr39,lp9aa0d74ffdr1],[18,19003024692,186730300136,1800,136189893447,35717493466,178587089330,392486040726,-10193239188,426816756,18086955606,76730252616,95054935743,205803543838,5236136523,334196402162,198677248040]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr221,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr235,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr268,lp9aa0d74ffdr147,lp9aa0d74ffdr253,lp9aa0d74ffdr270,lp9aa0d74ffdr39,lp9aa0d74ffdr209],[6,6334341564,218249319424,79967194004,600,45396631149,-10826068294,37741808722,-3397746396,142272252,6028985202,8122962462,31684978581,69141125710,3490757682,179999982000,180000018000]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr268,lp9aa0d74ffdr251,lp9aa0d74ffdr27,lp9aa0d74ffdr238,lp9aa0d74ffdr200],[6,6334341564,149108193714,14281263088,600,13711652568,35717367466,92412843590,130828680242,-3397746396,142272252,6028985202,25576750872,1745378841,-189651392360,18263579056,90793262298]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr221,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr268,lp9aa0d74ffdr147,lp9aa0d74ffdr263,lp9aa0d74ffdr259,lp9aa0d74ffdr39],[12,12668683128,353940385189,20978108658,1200,90793262298,127320420410,326075575752,261657360484,-6795492792,284544504,12057970404,51153501744,63369957162,14471370297,3490757682,444286487937]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr119,lp9aa0d74ffdr125,lp9aa0d74ffdr237,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr265,lp9aa0d74ffdr185,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr268,lp9aa0d74ffdr147,lp9aa0d74ffdr260,lp9aa0d74ffdr261],[2,2111447188,29427831622,25128004068,200,15132210383,85127998068,40230900098,107882067938,74638517254,-1132582132,47424084,2009661734,14343513094,10561659527,18628561826,1163585894]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr233,lp9aa0d74ffdr235,lp9aa0d74ffdr186,lp9aa0d74ffdr187,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr271],[6,6334341564,107623518288,14061316296,10593013140,82969350852,600,3490757682,5296461573,8415190995,24654293436,41484675426,-66138968862,-71751410282,1132582132,142272252,6028985202,12619375251]⟩]
private theorem lp9aa0d74ffdk15:FQ.allOk 17 lp9aa0d74ffdc15=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc16:List FQ.C:=[⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr233,lp9aa0d74ffdr235,lp9aa0d74ffdr186,lp9aa0d74ffdr187,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr272,lp9aa0d74ffdr120],[6,107623518288,14061316296,10593013140,82969350852,600,3490757682,5296461573,8415190995,24654293436,41484675426,-66138968862,-71751410282,1132582132,142272252,6028985202,12619375251,6334341564]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr153,lp9aa0d74ffdr119,lp9aa0d74ffdr112,lp9aa0d74ffdr215,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr246,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr186,lp9aa0d74ffdr187,lp9aa0d74ffdr142,lp9aa0d74ffdr243,lp9aa0d74ffdr273],[3,3167170782,55643954869,27477920013,300,6679244184,1745378841,176582100,15014488983,17164763147,38225179299,11876895501,38054569731,566291066,71136126,3014492601,7552238913]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr246,lp9aa0d74ffdr233,lp9aa0d74ffdr235,lp9aa0d74ffdr247,lp9aa0d74ffdr188,lp9aa0d74ffdr189,lp9aa0d74ffdr142,lp9aa0d74ffdr243],[42,44340390948,860552450552,441178707960,227442948936,4200,24435303774,52964750721,43016817255,183173067192,69483430978,113721474468,-88444248726,155485227234,15280379422,23784224772,995905764,42202896414]⟩]
private theorem lp9aa0d74ffdk16:FQ.allOk 17 lp9aa0d74ffdc16=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc17:List FQ.C:=[⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr122,lp9aa0d74ffdr198,lp9aa0d74ffdr120,lp9aa0d74ffdr226,lp9aa0d74ffdr274,lp9aa0d74ffdr275,lp9aa0d74ffdr205],[12,6795492792,298216387428,111091983444,32406280940,71749096192,32491849848,32491849848,1200,6981515364,27423305136,60528841532,138972492036,50477501004,12668683128,284544504,33069484431,33069484431,12057970404]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr122,lp9aa0d74ffdr198,lp9aa0d74ffdr229,lp9aa0d74ffdr230,lp9aa0d74ffdr274,lp9aa0d74ffdr276,lp9aa0d74ffdr208],[12,6795492792,298216387428,111091983444,32406280940,71749096192,32491849848,32491849848,1200,6981515364,27423305136,60528841532,138972492036,50477501004,12668683128,284544504,33069484431,33069484431,12057970404]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr122,lp9aa0d74ffdr198,lp9aa0d74ffdr229,lp9aa0d74ffdr196,lp9aa0d74ffdr274,lp9aa0d74ffdr277,lp9aa0d74ffdr208],[12,6795492792,298216387428,111091983444,32406280940,71749096192,32491849848,32491849848,1200,6981515364,27423305136,60528841532,138972492036,50477501004,12668683128,284544504,33069484431,33069484431,12057970404]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr216,lp9aa0d74ffdr114,lp9aa0d74ffdr198,lp9aa0d74ffdr278,lp9aa0d74ffdr279,lp9aa0d74ffdr194,lp9aa0d74ffdr196,lp9aa0d74ffdr274,lp9aa0d74ffdr197],[3,1698873198,51334274064,24953974371,8122962462,8122962462,300,1745378841,6855826284,15829241028,12668683128,23219822793,5819108150,10781512712,3167170782,6058479597,71136126,3167170782,3014492601]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr126,lp9aa0d74ffdr180,lp9aa0d74ffdr198,lp9aa0d74ffdr280,lp9aa0d74ffdr184,lp9aa0d74ffdr281,lp9aa0d74ffdr282,lp9aa0d74ffdr227,lp9aa0d74ffdr232,lp9aa0d74ffdr283],[2,49702731238,7635551876,3817769938,5415308308,5415308308,200,1163585894,4570550856,30264420766,1132582132,1064142516,2111447188,5294189862,2009661734,47424084,18229663543,12098892887,142272252]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr125,lp9aa0d74ffdr126,lp9aa0d74ffdr114,lp9aa0d74ffdr180,lp9aa0d74ffdr198,lp9aa0d74ffdr278,lp9aa0d74ffdr184,lp9aa0d74ffdr281,lp9aa0d74ffdr282,lp9aa0d74ffdr284,lp9aa0d74ffdr285,lp9aa0d74ffdr283],[1,14858068532,10145257425,2707654154,2707654154,100,581792947,2285275428,568362440,9993297087,566291066,532071258,8236366456,2647094931,1004830867,23712042,1055723594,2009661734,71136126]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr109,lp9aa0d74ffdr178,lp9aa0d74ffdr144,lp9aa0d74ffdr48,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr286,lp9aa0d74ffdr122,lp9aa0d74ffdr235,lp9aa0d74ffdr207,lp9aa0d74ffdr123,lp9aa0d74ffdr208,lp9aa0d74ffdr200,lp9aa0d74ffdr287,lp9aa0d74ffdr288],[1,566291066,1055723594,24851365619,10000007000,10000001000,10000001000,100,581792947,2285275428,20280826764,30096371577,-20280826764,3646173423,23712042,1004830867,15132210383,20280826764,15429442145]⟩]
private theorem lp9aa0d74ffdk17:FQ.allOk 18 lp9aa0d74ffdc17=true:=by decide +kernel
@[reducible] private noncomputable def lp9aa0d74ffdc18:List FQ.C:=[⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr198,lp9aa0d74ffdr120,lp9aa0d74ffdr279,lp9aa0d74ffdr184,lp9aa0d74ffdr289,lp9aa0d74ffdr290,lp9aa0d74ffdr274,lp9aa0d74ffdr291],[12,298216387428,111091983444,32406280940,71749096192,32491849848,32491849848,1200,6981515364,27423305136,60528841532,6795492792,50477501004,4568773017,8099910111,145767984828,12057970404,284544504,32215850919,853633512]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr48,lp9aa0d74ffdr221,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr198,lp9aa0d74ffdr279,lp9aa0d74ffdr292,lp9aa0d74ffdr184,lp9aa0d74ffdr289,lp9aa0d74ffdr290,lp9aa0d74ffdr274,lp9aa0d74ffdr293],[42,1043757355998,370546849986,76871799154,223709198570,113721474468,113721474468,4200,24435303774,95981567976,211850945362,23784224772,167533707480,24484243155,19856147793,546738131034,42202896414,995905764,108890035983,22843865085]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr153,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr125,lp9aa0d74ffdr216,lp9aa0d74ffdr180,lp9aa0d74ffdr198,lp9aa0d74ffdr279,lp9aa0d74ffdr184,lp9aa0d74ffdr294,lp9aa0d74ffdr282,lp9aa0d74ffdr293,lp9aa0d74ffdr295,lp9aa0d74ffdr274],[6,149108193714,68625529126,39142427792,16245924924,16245924924,600,3490757682,8881971339,4829681229,27044633280,3397746396,12207305308,6334341564,42927202866,6028985202,142272252,32578612985,20520642581,6761158320]⟩,⟨[lp9aa0d74ffdr177,lp9aa0d74ffdr144,lp9aa0d74ffdr30,lp9aa0d74ffdr53,lp9aa0d74ffdr179,lp9aa0d74ffdr119,lp9aa0d74ffdr111,lp9aa0d74ffdr112,lp9aa0d74ffdr113,lp9aa0d74ffdr216,lp9aa0d74ffdr114,lp9aa0d74ffdr180,lp9aa0d74ffdr198,lp9aa0d74ffdr278,lp9aa0d74ffdr279,lp9aa0d74ffdr184,lp9aa0d74ffdr294,lp9aa0d74ffdr282,lp9aa0d74ffdr296,lp9aa0d74ffdr274],[3,51761090820,24527157615,8122962462,8122962462,300,1745378841,6855826284,17963324808,13522316640,22793006037,1698873198,6103652654,9785606948,3167170782,21463601433,3014492601,71136126,6028985202,3380579160]⟩]
private theorem lp9aa0d74ffdk18:FQ.allOk 19 lp9aa0d74ffdc18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x236:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9aa0d74ffdk7 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9aa0d74ffdk7 1 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz av ur erz z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr av ur erz z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 15 ζ h.q.hc h.q.hL h.q.hr h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 3 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz ut ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 5 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 13 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 5 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk10 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz av ur erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz av ur erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9aa0d74ffdk7 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9aa0d74ffdk7 3 ζ h.q.hc h.q.hL h.q.hi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9aa0d74ffdk7 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.cz h.pay.pos h.pay.floor ut uv av cm hg z0x1 d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 7 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm gr her z0x2 d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp9aa0d74ffdk17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp9aa0d74ffdk1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp9aa0d74ffdk17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp9aa0d74ffdk1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp9aa0d74ffdk17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp9aa0d74ffdk1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp9aa0d74ffdk17 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 8 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 re uk ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax2 d2x2 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk g0x0 wax0 wax2 d2x2 d3x0 d5x0 d5x1
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp9aa0d74ffdk1 3 h.q.he.2 vr d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp9aa0d74ffdk18 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp9aa0d74ffdk18 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp9aa0d74ffdk18 2 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp9aa0d74ffdk17 4 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp9aa0d74ffdk18 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs rv lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp9aa0d74ffdk17 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0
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
   ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp9aa0d74ffdk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lp9aa0d74ffdk6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lp9aa0d74ffdk4 0 h.q.he.2 hg high.eq wax0 d3x1 d3x3 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 14 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x1 d2x0 d3x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk13 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (179) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 5 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d1x0 d2x0)
      ·rcases step53 r (178) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·rcases step53 k (165) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp9aa0d74ffdk4 1 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d3x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 g0x0 wax2 d0x0 d0x2 d2x0 d3x0 d4x0 d6x0
         ·exact False.elim (FQ.f9 lp9aa0d74ffdk6 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d1x0 d5x0)
        ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d4x2)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.q.hp (by decide) (89) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lp9aa0d74ffdk1 4 h.q.he.2 d1x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (89) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lp9aa0d74ffdk1 4 h.q.he.2 d1x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lp9aa0d74ffdk1 5 ay d4x1 d5x0)
         ·rcases step53 r (180) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp9aa0d74ffdk17 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya hg high.eq wax0 wax2 d0x2 d3x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9aa0d74ffdk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax2 d0x2 d3x0 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x0 d3x1 d3x2
      ·rcases step53 r (180) with d3x0|d3x0
       ·exact False.elim (FQ.f5 lp9aa0d74ffdk3 0 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d2x0 d2x1 d2x5 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 5 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp9aa0d74ffdk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f5 lp9aa0d74ffdk3 1 h.q.ha hg high.eq d0x1 d2x0 d6x0)
          ·exact False.elim (FQ.f5 lp9aa0d74ffdk3 2 high.eq g0x0 wax0 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d3x0 d5x0
        ·rcases step53 p (798) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 8 ζ h.q.hc h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d3x0 d4x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 9 ζ h.q.hc h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 10 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lp9aa0d74ffdk5 8 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d4x0
       ·exact False.elim (FQ.f3 lp9aa0d74ffdk2 4 h.q.he.2 d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lp9aa0d74ffdk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 13 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk14 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp9aa0d74ffdk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp9aa0d74ffdk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp9aa0d74ffdk0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 8 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 9 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x2 d1x3 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 10 ζ h.q.hL h.q.ha h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x2 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 11 ζ h.q.hL h.q.he.2 h.q.ha h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 12 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 13 ζ h.q.hL h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lp9aa0d74ffdk4 3 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 14 ζ h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 14 ζ h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk15 15 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk16 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk16 1 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp9aa0d74ffdk16 2 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x236

section ProofsLocalPay72PriceProofG25663x257tr12
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp3313d50410r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp3313d50410r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp3313d50410r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp3313d50410r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp3313d50410r4:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lp3313d50410r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp3313d50410r6:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def lp3313d50410r7:FQ.R:=.le (.v 1) (.mul (2) (.k 512))
private noncomputable def lp3313d50410r8:FQ.R:=.le (.v 1) (.mul (3) (.k 512))
private noncomputable def lp3313d50410r9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp3313d50410r10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp3313d50410r11:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp3313d50410r12:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp3313d50410r13:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp3313d50410r14:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def lp3313d50410r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def lp3313d50410r16:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp3313d50410r17:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp3313d50410r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def lp3313d50410r19:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lp3313d50410r20:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 4)
private noncomputable def lp3313d50410r21:FQ.R:=.le (.v 3) (.k 360)
private noncomputable def lp3313d50410r22:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp3313d50410r23:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp3313d50410r24:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp3313d50410r25:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp3313d50410r26:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp3313d50410r27:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp3313d50410r28:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp3313d50410r29:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp3313d50410r30:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp3313d50410r31:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp3313d50410r32:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp3313d50410r33:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp3313d50410r34:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp3313d50410r35:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp3313d50410r36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp3313d50410r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3313d50410r38:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp3313d50410r39:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp3313d50410r40:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lp3313d50410r41:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp3313d50410r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 512))
private noncomputable def lp3313d50410r43:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp3313d50410r44:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp3313d50410r45:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp3313d50410r46:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3313d50410r47:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp3313d50410r48:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp3313d50410r49:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp3313d50410r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp3313d50410r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp3313d50410r52:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 512))
private noncomputable def lp3313d50410r53:FQ.R:=.le (.v 7) (.k 460)
private noncomputable def lp3313d50410r54:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp3313d50410r55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 512))
private noncomputable def lp3313d50410r56:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 230))
private noncomputable def lp3313d50410r57:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp3313d50410r58:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp3313d50410r59:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def lp3313d50410r60:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp3313d50410r61:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp3313d50410r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (3) (.k 512))
private noncomputable def lp3313d50410r63:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lp3313d50410r64:FQ.R:=.le (.v 8) (.k 462)
private noncomputable def lp3313d50410r65:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp3313d50410r66:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp3313d50410r67:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp3313d50410r68:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp3313d50410r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp3313d50410r70:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp3313d50410r71:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3313d50410r72:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp3313d50410r73:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp3313d50410r74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp3313d50410r75:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp3313d50410r76:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp3313d50410r77:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3313d50410r78:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp3313d50410r79:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lp3313d50410r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 512))
private noncomputable def lp3313d50410r81:FQ.R:=.le (.v 3) (.k 333)
private noncomputable def lp3313d50410r82:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp3313d50410r83:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21968531141) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (3835223824) (.v 3))) (.mul (16164776576) (.sub (.v 4) (.v 5)))) (.mul (-20000000000) (.v 6))) (.mul (-3200028652) (.sub (.v 7) (.v 5)))) (.mul (40000000000) (.v 8))) (.mul (540378508) (.v 9))) (.mul (804392200) (.v 10))) (.mul (40000000010) (.v 11))) (.mul (900545850) (.v 12))) (.mul (134144495) (.v 13))) (.mul (800007090) (.v 14))) (.k 0)
private noncomputable def lp3313d50410r84:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp3313d50410r85:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp3313d50410r86:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp3313d50410r87:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp3313d50410r88:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp3313d50410r89:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp3313d50410r90:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp3313d50410r91:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp3313d50410r92:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp3313d50410r93:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp3313d50410r94:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp3313d50410r95:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp3313d50410r96:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp3313d50410r97:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp3313d50410r98:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp3313d50410r99:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp3313d50410r100:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp3313d50410r101:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp3313d50410r102:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp3313d50410r103:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp3313d50410r104:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp3313d50410r105:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp3313d50410r106:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp3313d50410r107:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp3313d50410r108:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp3313d50410r109:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp3313d50410r110:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp3313d50410r111:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp3313d50410r112:FQ.R:=.le (.mul (0) (.k 512)) (.v 14)
private noncomputable def lp3313d50410r113:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp3313d50410r114:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp3313d50410r115:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp3313d50410r116:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp3313d50410r117:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp3313d50410r118:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp3313d50410r119:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp3313d50410r120:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp3313d50410r121:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp3313d50410r122:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lp3313d50410r123:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp3313d50410r124:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp3313d50410r125:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp3313d50410r126:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp3313d50410r127:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp3313d50410r128:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp3313d50410r129:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp3313d50410r130:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp3313d50410r131:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp3313d50410r132:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp3313d50410r133:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp3313d50410r134:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp3313d50410r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp3313d50410r136:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp3313d50410r137:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp3313d50410r138:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp3313d50410r139:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lp3313d50410r140:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp3313d50410r141:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def lp3313d50410r142:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 258))
private noncomputable def lp3313d50410r143:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp3313d50410r144:FQ.R:=.le (.mul (4) (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp3313d50410r145:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp3313d50410r146:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp3313d50410r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp3313d50410r148:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp3313d50410r149:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp3313d50410r150:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp3313d50410r151:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp3313d50410r152:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp3313d50410r153:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp3313d50410r154:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp3313d50410r155:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp3313d50410r156:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp3313d50410r157:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp3313d50410r158:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp3313d50410r159:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp3313d50410r160:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp3313d50410r161:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp3313d50410r162:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp3313d50410r163:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def lp3313d50410r164:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3313d50410r165:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21968531141) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (3835223824) (.v 3))) (.mul (16164776576) (.sub (.v 4) (.v 5)))) (.mul (-20000000000) (.v 6))) (.mul (-3200028652) (.sub (.v 7) (.v 5)))) (.mul (40000000000) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (540378508) (.v 9))) (.mul (804392200) (.v 10))) (.mul (-8804659230) (.v 11))) (.mul (40000000010) (.v 12))) (.mul (900545850) (.v 13))) (.mul (134144495) (.v 14))) (.mul (800007090) (.v 15))) (.k 0)
private noncomputable def lp3313d50410r166:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp3313d50410r167:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp3313d50410r168:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp3313d50410r169:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp3313d50410r170:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp3313d50410r171:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp3313d50410r172:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp3313d50410r173:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp3313d50410r174:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp3313d50410r175:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp3313d50410r176:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp3313d50410r177:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp3313d50410r178:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp3313d50410r179:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp3313d50410r180:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp3313d50410r181:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp3313d50410r182:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp3313d50410r183:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp3313d50410r184:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp3313d50410r185:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp3313d50410r186:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lp3313d50410r187:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp3313d50410r188:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def lp3313d50410r189:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 230))
private noncomputable def lp3313d50410r190:FQ.R:=.le (.v 3) (.k 281)
private noncomputable def lp3313d50410r191:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 4)
private noncomputable def lp3313d50410r192:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3313d50410r193:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp3313d50410r194:FQ.R:=.le (.add (.k 462) (.k 1)) (.v 4)
private noncomputable def lp3313d50410r195:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp3313d50410r196:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp3313d50410r197:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3313d50410r198:FQ.R:=.le (.v 7) (.k 666)
private noncomputable def lp3313d50410r199:FQ.R:=.le (.add (.k 666) (.k 1)) (.v 7)
private noncomputable def lp3313d50410r200:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp3313d50410r201:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp3313d50410r202:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp3313d50410r203:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp3313d50410r204:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp3313d50410r205:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp3313d50410r206:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3313d50410r207:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3313d50410r208:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp3313d50410r209:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp3313d50410r210:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp3313d50410r211:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp3313d50410r212:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp3313d50410r213:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp3313d50410r214:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp3313d50410r215:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp3313d50410r216:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp3313d50410r217:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp3313d50410r218:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp3313d50410r219:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp3313d50410r220:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp3313d50410r221:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp3313d50410r222:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp3313d50410r223:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp3313d50410r224:FQ.R:=.le (.add (.k 281) (.k 1)) (.v 3)
private noncomputable def lp3313d50410r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp3313d50410r226:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp3313d50410r227:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp3313d50410r228:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 179))
private noncomputable def lp3313d50410r229:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp3313d50410r230:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp3313d50410r231:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp3313d50410r232:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp3313d50410r233:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def lp3313d50410r234:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def lp3313d50410r235:FQ.R:=.le (.add (.k 360) (.k 1)) (.v 4)
private noncomputable def lp3313d50410r236:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp3313d50410r237:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp3313d50410r238:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp3313d50410r239:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp3313d50410r240:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp3313d50410r241:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def lp3313d50410r242:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 174))
private noncomputable def lp3313d50410r243:FQ.R:=.le (.mul (4) (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp3313d50410r244:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3313d50410r245:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp3313d50410r246:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp3313d50410r247:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp3313d50410r248:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp3313d50410r249:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp3313d50410r250:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp3313d50410r251:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp3313d50410r252:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp3313d50410r253:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp3313d50410r254:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp3313d50410r255:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp3313d50410r256:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3313d50410r257:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp3313d50410r258:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp3313d50410r259:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp3313d50410r260:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp3313d50410r261:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp3313d50410r262:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp3313d50410r263:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp3313d50410r264:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp3313d50410r265:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lp3313d50410r266:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def lp3313d50410r267:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def lp3313d50410r268:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
@[reducible] private noncomputable def lp3313d50410c0:List FQ.C:=[⟨[lp3313d50410r0,lp3313d50410r1],[1,1]⟩,⟨[lp3313d50410r1,lp3313d50410r0],[1,1]⟩,⟨[lp3313d50410r2,lp3313d50410r3],[1,1]⟩]
private theorem lp3313d50410k0:FQ.allOk 1 lp3313d50410c0=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c1:List FQ.C:=[⟨[lp3313d50410r4,lp3313d50410r5,lp3313d50410r6],[4,1,1]⟩,⟨[lp3313d50410r4,lp3313d50410r5,lp3313d50410r7],[4,1,1]⟩,⟨[lp3313d50410r4,lp3313d50410r5,lp3313d50410r8],[4,1,1]⟩,⟨[lp3313d50410r1,lp3313d50410r9,lp3313d50410r10],[2,1,1]⟩]
private theorem lp3313d50410k1:FQ.allOk 2 lp3313d50410c1=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c2:List FQ.C:=[⟨[lp3313d50410r11,lp3313d50410r12],[1,1]⟩,⟨[lp3313d50410r13,lp3313d50410r14],[1,1]⟩,⟨[lp3313d50410r15,lp3313d50410r16],[1,1]⟩,⟨[lp3313d50410r16,lp3313d50410r15],[1,1]⟩]
private theorem lp3313d50410k2:FQ.allOk 3 lp3313d50410c2=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c3:List FQ.C:=[⟨[lp3313d50410r4,lp3313d50410r17,lp3313d50410r18,lp3313d50410r19,lp3313d50410r20,lp3313d50410r21],[8,-4,1,4,4,8]⟩]
private theorem lp3313d50410k3:FQ.allOk 5 lp3313d50410c3=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c4:List FQ.C:=[⟨[lp3313d50410r22,lp3313d50410r23,lp3313d50410r24,lp3313d50410r25,lp3313d50410r26,lp3313d50410r27,lp3313d50410r28],[10,12,-6,1,-6,2,10]⟩,⟨[lp3313d50410r22,lp3313d50410r29,lp3313d50410r30,lp3313d50410r31,lp3313d50410r32,lp3313d50410r33],[2,1,1,1,-3,1]⟩]
private theorem lp3313d50410k4:FQ.allOk 6 lp3313d50410c4=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c5:List FQ.C:=[⟨[lp3313d50410r34,lp3313d50410r29,lp3313d50410r35,lp3313d50410r36,lp3313d50410r37,lp3313d50410r38,lp3313d50410r39,lp3313d50410r40,lp3313d50410r41],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp3313d50410r34,lp3313d50410r29,lp3313d50410r35,lp3313d50410r36,lp3313d50410r37,lp3313d50410r38,lp3313d50410r39,lp3313d50410r42,lp3313d50410r41],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp3313d50410r34,lp3313d50410r29,lp3313d50410r35,lp3313d50410r36,lp3313d50410r37,lp3313d50410r38,lp3313d50410r39,lp3313d50410r43,lp3313d50410r41],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp3313d50410r34,lp3313d50410r44,lp3313d50410r45,lp3313d50410r36,lp3313d50410r46,lp3313d50410r47,lp3313d50410r48,lp3313d50410r49,lp3313d50410r50],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp3313d50410r34,lp3313d50410r44,lp3313d50410r45,lp3313d50410r36,lp3313d50410r46,lp3313d50410r47,lp3313d50410r48,lp3313d50410r49,lp3313d50410r51],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp3313d50410r34,lp3313d50410r44,lp3313d50410r45,lp3313d50410r36,lp3313d50410r46,lp3313d50410r47,lp3313d50410r49,lp3313d50410r52,lp3313d50410r53],[14,6,6,2,2,12,-6,1,10]⟩]
private theorem lp3313d50410k5:FQ.allOk 8 lp3313d50410c5=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c6:List FQ.C:=[⟨[lp3313d50410r22,lp3313d50410r29,lp3313d50410r35,lp3313d50410r36,lp3313d50410r37,lp3313d50410r47,lp3313d50410r54,lp3313d50410r55,lp3313d50410r56,lp3313d50410r57],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[lp3313d50410r34,lp3313d50410r29,lp3313d50410r58,lp3313d50410r59,lp3313d50410r60,lp3313d50410r61,lp3313d50410r62,lp3313d50410r63,lp3313d50410r57,lp3313d50410r64],[14,2,2,12,6,-6,1,6,6,16]⟩,⟨[lp3313d50410r22,lp3313d50410r29,lp3313d50410r35,lp3313d50410r36,lp3313d50410r65,lp3313d50410r66,lp3313d50410r67,lp3313d50410r68,lp3313d50410r69,lp3313d50410r70],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp3313d50410r34,lp3313d50410r29,lp3313d50410r45,lp3313d50410r71,lp3313d50410r47,lp3313d50410r72,lp3313d50410r73,lp3313d50410r74,lp3313d50410r75,lp3313d50410r76],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp3313d50410r22,lp3313d50410r29,lp3313d50410r45,lp3313d50410r77,lp3313d50410r47,lp3313d50410r54,lp3313d50410r74,lp3313d50410r78,lp3313d50410r79],[7,5,2,2,6,-3,1,1,3]⟩,⟨[lp3313d50410r34,lp3313d50410r29,lp3313d50410r58,lp3313d50410r59,lp3313d50410r60,lp3313d50410r61,lp3313d50410r80,lp3313d50410r57,lp3313d50410r81,lp3313d50410r82],[56,8,8,8,24,-4,-1,4,20,24]⟩,⟨[lp3313d50410r22,lp3313d50410r29,lp3313d50410r35,lp3313d50410r36,lp3313d50410r37,lp3313d50410r47,lp3313d50410r54,lp3313d50410r74,lp3313d50410r57,lp3313d50410r78],[10,14,6,2,2,12,-6,1,6,10]⟩]
private theorem lp3313d50410k6:FQ.allOk 9 lp3313d50410c6=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c7:List FQ.C:=[⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r45,lp3313d50410r85,lp3313d50410r86,lp3313d50410r87,lp3313d50410r88,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r96,lp3313d50410r97],[1,40000000000,4690169984,19623444849,2345083292,40000000010,540378508,4690166184,15309831216,2600,854942760,900545850,134144495,800007090,9631849454,8827457254]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r98,lp3313d50410r45,lp3313d50410r65,lp3313d50410r86,lp3313d50410r87,lp3313d50410r88,lp3313d50410r89,lp3313d50410r90,lp3313d50410r93,lp3313d50410r94,lp3313d50410r92,lp3313d50410r95,lp3313d50410r99,lp3313d50410r100],[1,40000000000,29615035044,103167132370,29255294303,21968528141,40000000010,540378508,43937053282,5677981762,900545850,134144495,-18768499489,800007090,804392200,58870331947]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r34,lp3313d50410r85,lp3313d50410r87,lp3313d50410r88,lp3313d50410r101,lp3313d50410r102,lp3313d50410r90,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r99,lp3313d50410r103,lp3313d50410r104],[1,40000000000,3000,21968528141,40000000010,540378508,1500,28644033476,19999998500,3200028652,900545850,134144495,800007090,804392200,7035252076,7035252476]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r85,lp3313d50410r86,lp3313d50410r87,lp3313d50410r88,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r99,lp3313d50410r105],[5,200000000000,102807394229,7035246476,200000000050,2701892540,58797134668,28141000904,57788476144,14070522952,-5105626168,4502729250,670722475,4000035450,4021961000,14070509952]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r98,lp3313d50410r45,lp3313d50410r65,lp3313d50410r86,lp3313d50410r87,lp3313d50410r88,lp3313d50410r106,lp3313d50410r89,lp3313d50410r93,lp3313d50410r94,lp3313d50410r92,lp3313d50410r95,lp3313d50410r107,lp3313d50410r100],[1,40000000000,23937053282,91811168846,34933276065,21968528141,40000000010,540378508,6482373962,43937053282,900545850,134144495,-18768499489,800007090,5677981762,58870331947]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r34,lp3313d50410r85,lp3313d50410r87,lp3313d50410r88,lp3313d50410r108,lp3313d50410r101,lp3313d50410r102,lp3313d50410r90,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r103,lp3313d50410r104],[1,40000000000,3000,21968528141,40000000010,540378508,804392200,1500,27035249076,19999998500,3200028652,900545850,134144495,800007090,7035252076,7035252476]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r109,lp3313d50410r85,lp3313d50410r87,lp3313d50410r88,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r107,lp3313d50410r105,lp3313d50410r110],[1,40000000000,5929498048,21968528141,40000000010,540378508,6482373962,7035249476,7035252476,-3835223824,900545850,134144495,800007090,5677981762,12964747924,18894242572]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r85,lp3313d50410r86,lp3313d50410r88,lp3313d50410r108,lp3313d50410r101,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r111,lp3313d50410r112],[1,40000000000,19623444849,2345083292,540378508,804392200,2345084992,12964744524,4690166184,12964746224,2600,854942760,900545850,134144495,40000000010,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r34,lp3313d50410r85,lp3313d50410r87,lp3313d50410r88,lp3313d50410r106,lp3313d50410r114,lp3313d50410r115,lp3313d50410r89,lp3313d50410r116,lp3313d50410r117,lp3313d50410r118,lp3313d50410r119,lp3313d50410r120],[3,120000000000,2701637550,7800,65905584423,120000000030,1621135524,2413176600,28641419096,5426471476,60000000000,15679285952,38894243772,12123582432,402433485,2400021270]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r34,lp3313d50410r85,lp3313d50410r88,lp3313d50410r106,lp3313d50410r114,lp3313d50410r115,lp3313d50410r89,lp3313d50410r116,lp3313d50410r117,lp3313d50410r118,lp3313d50410r111,lp3313d50410r112],[3,120000000000,2701637550,402433485,7800,65905584423,1621135524,2413176600,28641419096,5426471476,60000000000,15679285952,38894243772,12123582432,120000000030,2400021270]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r29,lp3313d50410r85,lp3313d50410r87,lp3313d50410r88,lp3313d50410r106,lp3313d50410r114,lp3313d50410r115,lp3313d50410r89,lp3313d50410r116,lp3313d50410r117,lp3313d50410r122,lp3313d50410r123],[3,120000000000,2701637550,402433485,7800,65905592223,120000000030,1621135524,2413176600,28641419096,5426471476,60000000000,15679285952,38894243772,9723561162,2400021270]⟩]
private theorem lp3313d50410k7:FQ.allOk 15 lp3313d50410c7=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c8:List FQ.C:=[⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r34,lp3313d50410r85,lp3313d50410r87,lp3313d50410r88,lp3313d50410r108,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r124,lp3313d50410r125,lp3313d50410r126,lp3313d50410r127,lp3313d50410r128,lp3313d50410r129],[1,40000000000,3000,21968528141,40000000010,540378508,804392200,-10870476300,900545850,134144495,800007090,7035252476,39999997000,7035252476,12964747924,20000000000,27035252876]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r85,lp3313d50410r87,lp3313d50410r88,lp3313d50410r108,lp3313d50410r102,lp3313d50410r114,lp3313d50410r130,lp3313d50410r89,lp3313d50410r91,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r131,lp3313d50410r132],[1,40000000000,21968528141,40000000010,540378508,804392200,2964745624,7035246476,2964749024,9999998500,10000001500,13200024952,900545850,134144495,800007090,17035248776,7035249876]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r85,lp3313d50410r86,lp3313d50410r87,lp3313d50410r88,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r131,lp3313d50410r132],[5,200000000000,102807394229,7035246476,200000000050,2701892540,4021961000,50753212668,28141000904,57788476144,14070522952,23035393736,4502729250,670722475,4000035450,28141019904,14070509952]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r133,lp3313d50410r85,lp3313d50410r86,lp3313d50410r87,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r107,lp3313d50410r131,lp3313d50410r132,lp3313d50410r134],[3,120000000000,18070655806,57240523087,8665061336,120000000030,19447121886,44625232530,11321928660,100943061416,2701637550,402433485,2400021270,17033945286,127541320696,31347949868,810567762]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r133,lp3313d50410r85,lp3313d50410r86,lp3313d50410r87,lp3313d50410r88,lp3313d50410r106,lp3313d50410r89,lp3313d50410r92,lp3313d50410r93,lp3313d50410r94,lp3313d50410r95,lp3313d50410r107,lp3313d50410r131,lp3313d50410r132,lp3313d50410r135],[51,2040000000000,87836515292,871148167859,249246767332,2040000000510,1629808860,330601072062,955176262380,1994147467312,45927838350,6841369245,40800361590,289577069862,2209840248632,651153960976,12964747524]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r136,lp3313d50410r85,lp3313d50410r87,lp3313d50410r90,lp3313d50410r91,lp3313d50410r137,lp3313d50410r138,lp3313d50410r139,lp3313d50410r140,lp3313d50410r141,lp3313d50410r142],[1,40000000000,900545850,134144495,8116009492,13519791572,1211679795,21968528141,40000000010,5137603254,12160504206,1490212745,24317033260,-6362591036,540378508,800007090,1357121832]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r136,lp3313d50410r85,lp3313d50410r87,lp3313d50410r143,lp3313d50410r102,lp3313d50410r90,lp3313d50410r91,lp3313d50410r139,lp3313d50410r141,lp3313d50410r144],[1,40000000000,900545850,134144495,29190771304,30271525320,4863406972,540378508,21968528141,40000000010,540378508,523690316,5939826920,13519794572,-2039562972,800007090,804392200]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r143,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r137,lp3313d50410r138,lp3313d50410r139,lp3313d50410r140,lp3313d50410r111,lp3313d50410r112],[1,40000000000,900545850,134144495,13363512093,4798322796,21968528141,339280458,24037485770,5476883712,2504371903,1344770708,17978587653,-3648347372,201098050,40000000010,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r136,lp3313d50410r85,lp3313d50410r87,lp3313d50410r90,lp3313d50410r91,lp3313d50410r137,lp3313d50410r138,lp3313d50410r139,lp3313d50410r145,lp3313d50410r140,lp3313d50410r141],[1,40000000000,900545850,134144495,23609817074,26751729434,1042039566,21968528141,40000000010,5476883712,12952158608,1659852974,9614880080,-4100721316,113093486,201098050,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r136,lp3313d50410r85,lp3313d50410r90,lp3313d50410r91,lp3313d50410r137,lp3313d50410r138,lp3313d50410r139,lp3313d50410r145,lp3313d50410r140,lp3313d50410r111,lp3313d50410r112],[1,40000000000,900545850,134144495,23609817074,26751729434,1042039566,21968528141,5476883712,12952158608,1659852974,9614880080,-4100721316,113093486,201098050,40000000010,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r145,lp3313d50410r124,lp3313d50410r141],[3,120000000000,2701637550,402433485,21043768596,61062763604,65905584423,120000000030,45422790288,2413176600,6471533292,34615218928,22682888532,-21662319925,540378508,53528467908,2400021270]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r145,lp3313d50410r124,lp3313d50410r111,lp3313d50410r112],[3,120000000000,2701637550,402433485,21043768596,61062763604,65905584423,45422790288,2413176600,6471533292,34615218928,22682888532,-21662319925,540378508,53528467908,120000000030,2400021270]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r132,lp3313d50410r147,lp3313d50410r141,lp3313d50410r148],[3,120000000000,2701637550,402433485,35400778478,59997513396,65905584423,120000000030,19447121886,46484533096,44863406572,-10982095488,17033945286,12438208288,810567762,2400021270,32982094196]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r149],[1,40000000000,900545850,134144495,43244946180,27578309116,2157177764,21968528141,40000000010,2701892540,6482373962,26488875764,23246607716,-3660698496,5677981762,800007090,270189254]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r138,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r150],[1,40000000000,900545850,134144495,10277523524,26488875764,7560962844,21968528141,40000000010,2701892540,6482373962,11894322380,544715176,-3660698496,5677981762,800007090,270189254]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r132,lp3313d50410r141,lp3313d50410r151],[1,40000000000,900545850,134144495,8650392796,16770738956,26488875764,3508124034,21968528141,40000000010,6482373962,15140930096,-3660698496,5677981762,4052838810,800007090,270189254]⟩]
private theorem lp3313d50410k8:FQ.allOk 16 lp3313d50410c8=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c9:List FQ.C:=[⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r152],[3,120000000000,2701637550,402433485,4336038068,34100861628,79466627292,22682888532,65905584423,120000000030,5403785080,19447121886,37317112668,-10982095488,17033945286,2400021270,135094627]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r153],[6,240000000000,5403275100,804866970,19479646296,89816863576,158933254584,45365777064,131811168846,240000000060,5403785080,38894243772,85441795496,-21964190976,34067890572,4800042540,135094627]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r147,lp3313d50410r111,lp3313d50410r112],[1,40000000000,900545850,134144495,4597553986,27578309116,26488875764,2157177764,21968528141,2701892540,6482373962,23246607716,-3660698496,5677981762,270189254,40000000010,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r90,lp3313d50410r91,lp3313d50410r139,lp3313d50410r154,lp3313d50410r141,lp3313d50410r148],[1,40000000000,900545850,134144495,10277523524,12979413064,12158516830,21968528141,40000000010,804392200,21070424744,17017586334,1631467396,-3660698496,270189254,800007090,8105677620]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r149],[1,40000000000,900545850,134144495,16756070416,27578309116,26488875764,2157177764,21968528141,40000000010,2701892540,6482373962,23246607716,-3660698496,5677981762,800007090,270189254]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r138,lp3313d50410r139,lp3313d50410r107,lp3313d50410r154,lp3313d50410r141,lp3313d50410r151],[1,40000000000,900545850,134144495,19323694597,10262855384,21968528141,40000000010,6482373962,23786983224,8106506888,4332530668,-3660698496,5677981762,135094627,800007090,135094627]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r138,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r152],[3,120000000000,2701637550,402433485,25428785492,79466627292,22682888532,65905584423,120000000030,5403785080,19447121886,32981074600,4336038068,-10982095488,17033945286,2400021270,135094627]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r138,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r153],[6,240000000000,5403275100,804866970,133504469092,45365777064,131811168846,240000000060,5403785080,38894243772,158933254584,40533363708,44908431788,-21964190976,34067890572,4800042540,135094627]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r139,lp3313d50410r154,lp3313d50410r111,lp3313d50410r112],[1,40000000000,900545850,134144495,10277524324,17032252274,21968528141,8105677620,804392200,12964747924,4052838410,12964747924,1631467396,-3660698496,270189254,40000000010,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r132,lp3313d50410r155,lp3313d50410r141],[1,40000000000,900545850,134144495,16770738956,22980752130,3508124034,21968528141,40000000010,6482373962,3508123634,15140930096,-3660698496,5677981762,4052838810,270189254,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r132,lp3313d50410r155,lp3313d50410r111,lp3313d50410r112],[1,40000000000,900545850,134144495,16770738956,22980752130,3508124034,21968528141,6482373962,3508123634,15140930096,-3660698496,5677981762,4052838810,270189254,40000000010,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r134,lp3313d50410r141,lp3313d50410r156,lp3313d50410r148],[30,1200000000000,27016375500,4024334850,291038427305,658091653250,659055844230,1200000000300,24131766000,608260643700,248677342400,498601540710,-109820954880,5811651929,24000212700,2294025691,487872411230]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r150],[1,40000000000,900545850,134144495,27033590940,11366953876,7560962844,21968528141,40000000010,2701892540,6482373962,26488875764,12439037556,-3660698496,5677981762,800007090,270189254]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r134,lp3313d50410r141,lp3313d50410r151],[11,440000000000,9906004350,1475589445,50573093846,160161095656,283271955784,83170591284,241653809551,440000000110,71306113582,158444553436,-40267683456,62457799382,810567762,8800077990,2161514032]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r134,lp3313d50410r141,lp3313d50410r157,lp3313d50410r148],[20,800000000000,18010917000,2682889900,197848994355,408140759620,439370562820,800000000200,16087844000,313746068160,29109919005,286520513320,-73213969920,3109759389,16000141800,2294025691,271721008030]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r150],[1,40000000000,900545850,134144495,544715176,11366953876,26488875764,7560962844,21968528141,40000000010,2701892540,6482373962,12439037556,-3660698496,5677981762,800007090,270189254]⟩]
private theorem lp3313d50410k9:FQ.allOk 16 lp3313d50410c9=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c10:List FQ.C:=[⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r134,lp3313d50410r141,lp3313d50410r158],[11,440000000000,9906004350,1475589445,50573093846,160161095656,283271955784,83170591284,241653809551,440000000110,71306113582,158444553436,-40267683456,62457799382,810567762,8800077990,2161514032]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r134,lp3313d50410r141,lp3313d50410r159,lp3313d50410r148],[120,4800000000000,108065502000,16097339400,1255914736860,2380023786990,2636223376920,4800000001200,96527064000,1836595895140,151719257120,1696182823010,-439283819520,18658556334,96000850800,2294025691,1584445534360]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r134,lp3313d50410r141,lp3313d50410r160,lp3313d50410r148],[260,10400000000000,234141921000,34877568700,2606447311980,5259949361240,5711817316660,10400000002600,209141972000,4078698886080,344018561700,3724766673160,-951781608960,42720897748,208001843400,2294025691,3509432847480]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r145,lp3313d50410r134,lp3313d50410r111,lp3313d50410r112],[75,3000000000000,67540938750,10060837125,124630705590,1147409109085,1647639610575,1001748587430,60329415000,161788332300,843076944905,567072213300,-251612130290,4588051382,13382116977,3000000000750,60000531750]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r135,lp3313d50410r141,lp3313d50410r156,lp3313d50410r148],[25,1000000000000,22513646250,3353612375,208630719835,616212316880,549213203525,1000000000250,20109805000,448767350460,245975464860,386443024280,-91517462400,5811651929,20000177250,943079421,416246429240]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r139,lp3313d50410r141,lp3313d50410r161],[1,40000000000,900545850,134144495,18648221462,5138762162,21968528141,40000000010,8105677620,804392200,2687223600,21085090684,7825985762,1631467396,-3660698496,800007090,270189254]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r135,lp3313d50410r141,lp3313d50410r151],[5,200000000000,4502729250,670722475,25014189335,83853694780,132444378820,37804814220,109842640705,200000000050,32411869810,75704650480,-18303492480,28389908810,405283881,4000035450,945662389]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r135,lp3313d50410r141,lp3313d50410r157,lp3313d50410r148],[5,200000000000,4502729250,670722475,42983583195,117583986850,109842640705,200000000050,4021961000,78436517040,13756145145,71630128330,-18303492480,1036586463,4000035450,314359807,75704650480]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r138,lp3313d50410r139,lp3313d50410r107,lp3313d50410r141,lp3313d50410r149],[1,40000000000,900545850,134144495,29455791622,2157177764,21968528141,40000000010,2701892540,6482373962,26488875764,9457453158,13789154558,-3660698496,5677981762,800007090,270189254]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r91,lp3313d50410r139,lp3313d50410r107,lp3313d50410r135,lp3313d50410r141,lp3313d50410r158],[5,200000000000,4502729250,670722475,25014189335,83853694780,132444378820,37804814220,109842640705,200000000050,32411869810,75704650480,-18303492480,28389908810,405283881,4000035450,945662389]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r135,lp3313d50410r141,lp3313d50410r159,lp3313d50410r148],[30,1200000000000,27016375500,4024334850,267332293380,696073126890,659055844230,1200000000300,24131766000,464331906100,79393272800,426637171910,-109820954880,6219518778,24000212700,314359807,447940706740]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r135,lp3313d50410r141,lp3313d50410r160,lp3313d50410r148],[200,8000000000000,180109170000,26828899000,1725630523940,4703359474000,4393705628200,8000000002000,160878440000,3137460681600,543958609660,2865205133200,-732139699200,42720897748,160001418000,943079421,3028186019200]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r139,lp3313d50410r145,lp3313d50410r135,lp3313d50410r111,lp3313d50410r112],[20,800000000000,18010917000,2682889900,51077677460,325305486945,439370562820,302818601920,16087844000,43143555280,223333616755,151219256880,-70070371850,628719614,4460705659,800000000200,16000141800]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r143,lp3313d50410r130,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r138,lp3313d50410r162,lp3313d50410r140,lp3313d50410r163],[1,40000000000,900545850,134144495,12691126739,4125937442,21968528141,40000000010,339280458,1344770708,24037485770,3459727650,3849142611,19323358361,-3648347372,201098050,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r137,lp3313d50410r138,lp3313d50410r162,lp3313d50410r145,lp3313d50410r140,lp3313d50410r163],[1,40000000000,900545850,134144495,14946820897,2084079132,21968528141,40000000010,11804908537,5476883712,1147250071,2701892540,19335709485,-4100721316,113093486,201098050,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r162,lp3313d50410r145,lp3313d50410r124,lp3313d50410r163],[3,120000000000,2701637550,402433485,21043768596,61062763604,65905584423,120000000030,45422790288,2413176600,6471533292,34615218928,22682888532,-21662319925,540378508,53528467908,2400021270]⟩]
private theorem lp3313d50410k10:FQ.allOk 16 lp3313d50410c10=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c11:List FQ.C:=[⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r162,lp3313d50410r107,lp3313d50410r147,lp3313d50410r163],[1,40000000000,900545850,134144495,4597553986,27578309116,26488875764,2157177764,21968528141,40000000010,2701892540,6482373962,23246607716,-3660698496,5677981762,270189254,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r162,lp3313d50410r154,lp3313d50410r163],[1,40000000000,900545850,134144495,10277524324,17032252274,21968528141,40000000010,8105677620,804392200,12964747924,4052838410,12964747924,1631467396,-3660698496,270189254,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r106,lp3313d50410r89,lp3313d50410r91,lp3313d50410r162,lp3313d50410r107,lp3313d50410r132,lp3313d50410r155,lp3313d50410r163],[1,40000000000,900545850,134144495,16770738956,22980752130,3508124034,21968528141,40000000010,6482373962,3508123634,15140930096,-3660698496,5677981762,4052838810,270189254,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r162,lp3313d50410r145,lp3313d50410r134,lp3313d50410r163],[75,3000000000000,67540938750,10060837125,124630705590,1147409109085,1647639610575,3000000000750,1001748587430,60329415000,161788332300,843076944905,567072213300,-251612130290,4588051382,13382116977,60000531750]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r162,lp3313d50410r145,lp3313d50410r135,lp3313d50410r163],[20,800000000000,18010917000,2682889900,51077677460,325305486945,439370562820,800000000200,302818601920,16087844000,43143555280,223333616755,151219256880,-70070371850,628719614,4460705659,16000141800]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r143,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r137,lp3313d50410r138,lp3313d50410r164,lp3313d50410r140,lp3313d50410r163],[1,40000000000,900545850,134144495,13363512093,4798322796,21968528141,40000000010,339280458,24037485770,5476883712,2504371903,1344770708,17978587653,3648347372,201098050,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r137,lp3313d50410r138,lp3313d50410r164,lp3313d50410r145,lp3313d50410r140,lp3313d50410r163],[1,40000000000,900545850,134144495,14946820897,2084079132,21968528141,40000000010,11804908537,5476883712,1147250071,2701892540,19335709485,4100721316,113093486,201098050,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r164,lp3313d50410r145,lp3313d50410r124,lp3313d50410r163],[3,120000000000,2701637550,402433485,21043768596,61062763604,65905584423,120000000030,45422790288,2413176600,6471533292,34615218928,22682888532,21662319925,540378508,53528467908,2400021270]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r65,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r106,lp3313d50410r91,lp3313d50410r164,lp3313d50410r107,lp3313d50410r147,lp3313d50410r163],[1,40000000000,900545850,134144495,4597553986,27578309116,26488875764,2157177764,21968528141,40000000010,2701892540,6482373962,23246607716,3660698496,5677981762,270189254,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r91,lp3313d50410r164,lp3313d50410r154,lp3313d50410r163],[1,40000000000,900545850,134144495,10277524324,17032252274,21968528141,40000000010,8105677620,804392200,12964747924,4052838410,12964747924,1631467396,3660698496,270189254,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r98,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r101,lp3313d50410r106,lp3313d50410r91,lp3313d50410r164,lp3313d50410r107,lp3313d50410r132,lp3313d50410r155,lp3313d50410r163],[1,40000000000,900545850,134144495,400,16770738956,26488875764,21968528141,40000000010,3508124034,6482373962,15140930096,3660698496,5677981762,4052838810,270189254,800007090]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r164,lp3313d50410r145,lp3313d50410r134,lp3313d50410r163],[75,3000000000000,67540938750,10060837125,124630705590,1147409109085,1647639610575,3000000000750,1001748587430,60329415000,161788332300,843076944905,567072213300,251612130290,4588051382,13382116977,60000531750]⟩,⟨[lp3313d50410r83,lp3313d50410r84,lp3313d50410r113,lp3313d50410r121,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r87,lp3313d50410r146,lp3313d50410r108,lp3313d50410r102,lp3313d50410r89,lp3313d50410r90,lp3313d50410r164,lp3313d50410r145,lp3313d50410r135,lp3313d50410r163],[20,800000000000,18010917000,2682889900,51077677460,325305486945,439370562820,800000000200,302818601920,16087844000,43143555280,223333616755,151219256880,70070371850,628719614,4460705659,16000141800]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r34,lp3313d50410r133,lp3313d50410r166,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r114,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r169,lp3313d50410r170],[1,900545850,134144495,7035250508,7035247788,7035251600,21968527849,292,40000000010,540378508,804392200,12964747924,40000000000,57124837202,20000000120,12964748216,800007090]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r139,lp3313d50410r169,lp3313d50410r95,lp3313d50410r172],[3,2701637550,8160,58870331947,7035252476,120000000030,1621135524,2208909836,2413176600,31858980736,120000000000,185445014806,60000000360,641208370,45929496248,402433485,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r168,lp3313d50410r139,lp3313d50410r169,lp3313d50410r173,lp3313d50410r174,lp3313d50410r172],[3,2701637550,402433485,8160,58870331947,7035252476,120000000030,1621135524,2208909836,2413176600,31858980736,60000000360,641208370,45929496248,185445014806,-120000000000,2400021270]⟩]
private theorem lp3313d50410k11:FQ.allOk 16 lp3313d50410c11=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c12:List FQ.C:=[⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r168,lp3313d50410r139,lp3313d50410r169,lp3313d50410r175,lp3313d50410r176,lp3313d50410r172],[3,2701637550,402433485,8160,58870331947,7035252476,120000000030,1621135524,2208909836,2413176600,31858980736,60000000360,641208370,45929496248,-145445014806,40000000000,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r168,lp3313d50410r139,lp3313d50410r169,lp3313d50410r177,lp3313d50410r178,lp3313d50410r172],[3,2701637550,402433485,8160,58870331947,7035252476,120000000030,1621135524,2208909836,2413176600,31858980736,60000000360,641208370,45929496248,65445014806,120000000000,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r120,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r179,lp3313d50410r180,lp3313d50410r162,lp3313d50410r94,lp3313d50410r172],[3,402433485,77788485144,58870331947,7035252476,120000000030,1621135524,34067890572,2413176600,120000000000,107656537822,91858981096,14070515512,31858980736,641208370,2701637550,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r98,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r102,lp3313d50410r181,lp3313d50410r168,lp3313d50410r182,lp3313d50410r183,lp3313d50410r184,lp3313d50410r185,lp3313d50410r186],[3,120000000000,14070515512,30576572156,60152748687,5752835736,120000000030,1621135524,2413176600,7035252476,45929496248,91858981096,1282416740,26413977690,2701637550,402433485,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r133,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r183,lp3313d50410r187,lp3313d50410r188,lp3313d50410r189,lp3313d50410r190,lp3313d50410r191,lp3313d50410r127],[3,120000000000,2701637550,402433485,39999991000,45905584423,20000000000,120000000030,1621135524,2413176600,26413977690,-2599978511,2400021270,60000000360,38894242572,118894244132,38894243772]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r168,lp3313d50410r183,lp3313d50410r187,lp3313d50410r188,lp3313d50410r192,lp3313d50410r127],[3,120000000000,2701637550,402433485,14070515512,77788485144,58870331947,7035252476,120000000030,1621135524,2413176600,91858981096,26413977690,641208370,2400021270,45929496248,38894243772]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r114,lp3313d50410r168,lp3313d50410r183,lp3313d50410r187,lp3313d50410r188,lp3313d50410r193,lp3313d50410r96,lp3313d50410r194],[3,120000000000,2701637550,402433485,45929504408,58870331947,7035252476,120000000030,1621135524,77788485144,14070495952,26413977690,641208370,2400021270,38894241372,2413176600,45929496248]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r98,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r110,lp3313d50410r127,lp3313d50410r197,lp3313d50410r198],[1,40000000000,900545850,40000000520,3000,21968528141,40000000010,540378508,804392200,8804659230,-958805956,134144495,800007090,39999997000,12964747924,20000000400,7035252476]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r98,lp3313d50410r45,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r168,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r127,lp3313d50410r199],[1,40000000000,900545850,2720,20000001200,11968527941,10000000200,40000000010,540378508,804392200,19999997400,8804659230,4041194144,134144495,800007090,12964747924,22964748124]⟩]
private theorem lp3313d50410k12:FQ.allOk 16 lp3313d50410c12=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c13:List FQ.C:=[⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r45,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r102,lp3313d50410r200,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r201,lp3313d50410r202,lp3313d50410r170],[5,4502729250,670722475,45929509848,8141013504,82807387829,27035252876,200000000050,2701892540,4021961000,72964749124,45929496248,200000000000,247835696346,54070490752,4723561208,45929496248,4000035450]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r98,lp3313d50410r34,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r139,lp3313d50410r202,lp3313d50410r95,lp3313d50410r172],[15,13508187750,89246820932,48541708612,72964749124,248422163487,81105758628,600000000150,8105677620,12065883000,64823739620,600000000000,743507089038,210753180868,26170789974,137788488744,2012167425,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r34,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r168,lp3313d50410r139,lp3313d50410r202,lp3313d50410r173,lp3313d50410r174,lp3313d50410r172],[15,13508187750,2012167425,89246820932,48541708612,72964749124,248422163487,81105758628,600000000150,8105677620,12065883000,64823739620,210753180868,26170789974,137788488744,743507089038,-600000000000,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r34,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r168,lp3313d50410r139,lp3313d50410r202,lp3313d50410r175,lp3313d50410r176,lp3313d50410r172],[15,13508187750,2012167425,89246820932,48541708612,72964749124,248422163487,81105758628,600000000150,8105677620,12065883000,64823739620,210753180868,26170789974,137788488744,-543507089038,200000000000,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r34,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r168,lp3313d50410r139,lp3313d50410r202,lp3313d50410r177,lp3313d50410r178,lp3313d50410r172],[15,13508187750,2012167425,89246820932,48541708612,72964749124,248422163487,81105758628,600000000150,8105677620,12065883000,64823739620,210753180868,26170789974,137788488744,143507089038,600000000000,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r200,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r180,lp3313d50410r205,lp3313d50410r164,lp3313d50410r172],[1,900545850,134144495,14591881772,21968528141,40000000010,540378508,1618822028,804392200,8116005972,540378508,40000000000,31195340770,31343612520,10803233892,13519794572,2039562972,800007090]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r200,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r180,lp3313d50410r205,lp3313d50410r206,lp3313d50410r172],[1,900545850,134144495,14591881772,21968528141,40000000010,540378508,1618822028,804392200,8116005972,540378508,40000000000,31195340770,31343612520,10803233892,13519794572,2039562972,800007090]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r106,lp3313d50410r114,lp3313d50410r200,lp3313d50410r167,lp3313d50410r111,lp3313d50410r168,lp3313d50410r179,lp3313d50410r180,lp3313d50410r205,lp3313d50410r207,lp3313d50410r172],[1,900545850,134144495,12973059744,21968528141,40000000010,540378508,804392200,9734828000,540378508,40000000000,32814162798,29724790492,1618822028,9184411864,13519794572,2039562972,800007090]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r111,lp3313d50410r168,lp3313d50410r208,lp3313d50410r182,lp3313d50410r94,lp3313d50410r209,lp3313d50410r210,lp3313d50410r211,lp3313d50410r188],[3,120000000000,58870340107,7035244316,120000000030,1621135524,2208909836,2413176600,31858980736,65445014806,60000000360,2564817160,8160,2701637550,402433485,22964748124,22964748124,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r111,lp3313d50410r168,lp3313d50410r208,lp3313d50410r182,lp3313d50410r212,lp3313d50410r95,lp3313d50410r210,lp3313d50410r213,lp3313d50410r196],[3,120000000000,58870340107,7035244316,120000000030,1621135524,2208909836,2413176600,31858980736,65445014806,60000000360,2564817160,8160,2701637550,402433485,22964748124,22964748124,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r106,lp3313d50410r114,lp3313d50410r168,lp3313d50410r208,lp3313d50410r182,lp3313d50410r183,lp3313d50410r212,lp3313d50410r214,lp3313d50410r210,lp3313d50410r215,lp3313d50410r196],[3,120000000000,58870340107,7035244316,120000000030,1621135524,2208909836,2413176600,31858980736,60000000360,2564817160,8160,26413977690,2701637550,402433485,22964748124,22964748124,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r34,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r106,lp3313d50410r114,lp3313d50410r216,lp3313d50410r167,lp3313d50410r168,lp3313d50410r208,lp3313d50410r217,lp3313d50410r218,lp3313d50410r219,lp3313d50410r173,lp3313d50410r220,lp3313d50410r210],[3,14508415250,58870331947,7035252476,120000000030,1621135524,2413176600,2842166556,15612862008,120000000000,60000000360,2564833480,14508407090,2701637550,402433485,125202476610,2400021270,7904113575]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r45,lp3313d50410r203,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r111,lp3313d50410r168,lp3313d50410r221,lp3313d50410r222,lp3313d50410r223,lp3313d50410r162,lp3313d50410r94,lp3313d50410r172],[6,240000000000,804866970,289551870980,7059172861,36062956198,240000000060,3242271048,4826353200,25929495848,108897594686,167874107044,47874106324,128736897677,-80862775033,36215695525,5403275100,4800042540]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r109,lp3313d50410r85,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r102,lp3313d50410r200,lp3313d50410r111,lp3313d50410r221,lp3313d50410r223,lp3313d50410r187,lp3313d50410r188,lp3313d50410r189,lp3313d50410r224],[1,40000000000,900545850,134144495,47035233956,21968525141,40000000010,540378508,804392200,107035225076,39999991000,71195325770,1500,-39999992500,10800004913,800007090,67035235576,47035240476]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r98,lp3313d50410r34,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r111,lp3313d50410r168,lp3313d50410r223,lp3313d50410r225,lp3313d50410r94,lp3313d50410r209,lp3313d50410r226],[15,600000000000,89246820932,48541708612,72964749124,248422163487,81105758628,600000000150,8105677620,12065883000,64823739620,143507089038,210753180868,-137788488744,26170789974,13508187750,2012167425,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r223,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r227,lp3313d50410r110,lp3313d50410r127,lp3313d50410r228,lp3313d50410r229],[1,40000000000,900545850,3000,21968528141,40000000010,540378508,804392200,7035252476,22875164182,-958805956,134144495,800007090,47035252996,39999997000,12964747924,20000000120,7035252476]⟩]
private theorem lp3313d50410k13:FQ.allOk 17 lp3313d50410c13=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c14:List FQ.C:=[⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r109,lp3313d50410r45,lp3313d50410r133,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r111,lp3313d50410r223,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r127,lp3313d50410r228,lp3313d50410r230],[2,80000000000,1801091700,125614775418,183622337692,87874106564,43937056282,80000000020,1080757016,1608784400,217872009328,-117740663894,20050916229,268288990,1600014180,25929495848,165614775658,117740663894]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r45,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r171,lp3313d50410r223,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r81,lp3313d50410r231,lp3313d50410r232,lp3313d50410r233,lp3313d50410r197],[1,40000000000,900545850,11876345768,8999442449,12969085692,40000000010,7560962844,2701892540,14208444310,-415844855,134144495,800007090,2151186660,43231941196,540378508,1357121832,20530048536]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r133,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r223,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r110,lp3313d50410r231,lp3313d50410r232,lp3313d50410r197],[1,40000000000,900545850,2411054084,15936646399,6031881742,40000000010,339280458,10953767424,1005490250,10815639730,46154415,134144495,800007090,13461415948,37991139536,201098050,16985649166]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r98,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r88,lp3313d50410r171,lp3313d50410r223,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r110,lp3313d50410r234,lp3313d50410r232,lp3313d50410r235],[2,80000000000,1801091700,42010980740,19305418800,43937056282,80000000020,678560916,21907534848,2010980500,21631279460,3108249701,268288990,1600014180,79999994000,36191290452,402196100,21907534848]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r108,lp3313d50410r204,lp3313d50410r168,lp3313d50410r223,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r125,lp3313d50410r236,lp3313d50410r127,lp3313d50410r197],[1,40000000000,900545850,41631470916,21968528141,40000000010,804392200,540378508,58383201664,13519794572,35844248374,-2039562972,134144495,800007090,-18383204664,12979416064,12964747924,37842823036]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r203,lp3313d50410r85,lp3313d50410r93,lp3313d50410r200,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r238,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r232,lp3313d50410r240,lp3313d50410r241,lp3313d50410r242],[7,280000000000,939011465,45358428848,153779696987,280000000070,23975481852,145059203924,99628360102,248464417386,27741323306,160048008974,-44538137252,6303820950,3782649556,5600049630,113482404798,9499852824]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r102,lp3313d50410r200,lp3313d50410r111,lp3313d50410r223,lp3313d50410r238,lp3313d50410r239,lp3313d50410r94,lp3313d50410r240,lp3313d50410r241,lp3313d50410r243],[3,120000000000,402433485,241616163036,108638393908,65905584423,120000000030,1621135524,24266969844,19444953472,9233658206,-17823817948,58383201664,-6118688916,2701637550,2400021270,61621135884,2413176600]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r98,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r232,lp3313d50410r240,lp3313d50410r244,lp3313d50410r110,lp3313d50410r127],[1,40000000000,134144495,16203172362,21968528141,40000000010,339280458,22692715062,7275910088,23172500972,26046020822,-3648347372,900545850,201098050,800007090,10275206508,17307281938,10953767424]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r98,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r171,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r232,lp3313d50410r240,lp3313d50410r110,lp3313d50410r245],[1,40000000000,134144495,2502897018,21968528141,40000000010,339280458,10953767424,27830318316,8988444506,23172500972,19195883150,-3648347372,900545850,201098050,800007090,12169678684,5137603254]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r223,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r107,lp3313d50410r246,lp3313d50410r247,lp3313d50410r240,lp3313d50410r248],[5,200000000000,670722475,1286730945664,592259699204,109842640705,200000000050,32411869810,629647487840,429647485240,903318266630,-169617771400,4502729250,28389908810,264823743620,16482374162,4000035450,30262855784]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r34,lp3313d50410r203,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r223,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r107,lp3313d50410r249,lp3313d50410r247,lp3313d50410r240,lp3313d50410r82],[3,120000000000,402433485,85956153996,30262855784,65905584423,120000000030,19447121886,119999991000,15685644872,57785267434,-10982095488,2701637550,17033945286,37842823036,810567762,2400021270,97842813676]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r133,lp3313d50410r203,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r237,lp3313d50410r223,lp3313d50410r238,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r107,lp3313d50410r240,lp3313d50410r250,lp3313d50410r231],[21,840000000000,2817034395,204422971512,56682732516,461339090961,840000000210,136129853202,15176264380,-11153939376,158894241372,101884907558,-20134925076,18911462850,119237617002,16800148890,11347948668,435176266900]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r109,lp3313d50410r203,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r237,lp3313d50410r223,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r107,lp3313d50410r251,lp3313d50410r252,lp3313d50410r240,lp3313d50410r110],[3,120000000000,402433485,69449211889,3235766646,65905584423,120000000030,19447121886,27027089138,69739823148,57785267434,-10982095488,2701637550,17033945286,41351196969,810567762,2400021270,177562543209]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r120,lp3313d50410r98,lp3313d50410r45,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r183,lp3313d50410r239,lp3313d50410r94,lp3313d50410r107,lp3313d50410r253,lp3313d50410r254,lp3313d50410r240],[1,40000000000,134144495,3242826880,23225944772,21968528141,40000000010,6482373962,63225941772,17292665368,47018925800,33671849358,-6362591036,900545850,5677981762,7560962844,540378508,800007090]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r203,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r200,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r238,lp3313d50410r183,lp3313d50410r207,lp3313d50410r232,lp3313d50410r172],[7,280000000000,6303820950,939011465,17520279126,1886009246,153779696987,280000000070,2374963206,25558790656,186293805336,54400688666,145170661052,17036845752,134371182050,25538431604,1407686350,5600049630]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r223,lp3313d50410r238,lp3313d50410r183,lp3313d50410r207,lp3313d50410r107,lp3313d50410r246,lp3313d50410r247,lp3313d50410r172],[3,120000000000,2701637550,402433485,88098026680,4306692428,65905584423,120000000030,19447121886,75159934864,15685644872,30262855784,57785267434,10982095488,17033945286,7579967252,810567762,2400021270]⟩]
private theorem lp3313d50410k14:FQ.allOk 17 lp3313d50410c14=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c15:List FQ.C:=[⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r109,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r238,lp3313d50410r255,lp3313d50410r183,lp3313d50410r207,lp3313d50410r107,lp3313d50410r252,lp3313d50410r172],[3,120000000000,2701637550,402433485,28098014920,65905584423,120000000030,19447121886,79466627292,8362029602,16980411186,14186179737,7714646445,57785267434,10982095488,17033945286,810567762,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r45,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r183,lp3313d50410r207,lp3313d50410r107,lp3313d50410r253,lp3313d50410r254,lp3313d50410r172],[1,40000000000,900545850,134144495,3242826880,23225944772,21968528141,40000000010,6482373962,63225941772,17292665368,47018925800,33671849358,6362591036,5677981762,7560962844,540378508,800007090]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r203,lp3313d50410r85,lp3313d50410r93,lp3313d50410r204,lp3313d50410r200,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r238,lp3313d50410r183,lp3313d50410r256,lp3313d50410r232,lp3313d50410r172],[7,280000000000,6303820950,939011465,17520279126,1886009246,153779696987,280000000070,2374963206,25558790656,186293805336,54400688666,145170661052,17036845752,134371182050,25538431604,1407686350,5600049630]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r45,lp3313d50410r133,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r223,lp3313d50410r238,lp3313d50410r183,lp3313d50410r256,lp3313d50410r107,lp3313d50410r246,lp3313d50410r247,lp3313d50410r172],[3,120000000000,2701637550,402433485,88098026680,4306692428,65905584423,120000000030,19447121886,75159934864,15685644872,30262855784,57785267434,10982095488,17033945286,7579967252,810567762,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r109,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r238,lp3313d50410r255,lp3313d50410r183,lp3313d50410r256,lp3313d50410r107,lp3313d50410r252,lp3313d50410r172],[3,120000000000,2701637550,402433485,28098014920,65905584423,120000000030,19447121886,79466627292,8362029602,16980411186,14186179737,7714646445,57785267434,10982095488,17033945286,810567762,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r45,lp3313d50410r85,lp3313d50410r93,lp3313d50410r106,lp3313d50410r168,lp3313d50410r237,lp3313d50410r223,lp3313d50410r183,lp3313d50410r256,lp3313d50410r107,lp3313d50410r253,lp3313d50410r254,lp3313d50410r172],[1,40000000000,900545850,134144495,3242826880,23225944772,21968528141,40000000010,6482373962,63225941772,17292665368,47018925800,33671849358,6362591036,5677981762,7560962844,540378508,800007090]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r45,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r168,lp3313d50410r223,lp3313d50410r238,lp3313d50410r257,lp3313d50410r174,lp3313d50410r226],[3,2701637550,402433485,31047144572,14717728920,635195172,60152748687,5752835736,120000000030,1621135524,2413176600,12964747924,28952855788,-13599943096,17447193316,-120785908502,-120000000000,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r45,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r168,lp3313d50410r223,lp3313d50410r238,lp3313d50410r175,lp3313d50410r176,lp3313d50410r226],[3,2701637550,402433485,31047144572,14717728920,635195172,60152748687,5752835736,120000000030,1621135524,2413176600,12964747924,28952855788,-13599943096,17447193316,-80785908502,40000000000,2400021270]⟩,⟨[lp3313d50410r165,lp3313d50410r119,lp3313d50410r120,lp3313d50410r98,lp3313d50410r45,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r168,lp3313d50410r223,lp3313d50410r238,lp3313d50410r177,lp3313d50410r178,lp3313d50410r226],[3,2701637550,402433485,31047144572,14717728920,635195172,60152748687,5752835736,120000000030,1621135524,2413176600,12964747924,28952855788,-13599943096,17447193316,785908502,120000000000,2400021270]⟩]
private theorem lp3313d50410k15:FQ.allOk 17 lp3313d50410c15=true:=by decide +kernel
@[reducible] private noncomputable def lp3313d50410c16:List FQ.C:=[⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r98,lp3313d50410r45,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r111,lp3313d50410r168,lp3313d50410r182,lp3313d50410r94,lp3313d50410r209,lp3313d50410r258,lp3313d50410r259,lp3313d50410r188],[15,600000000000,85446949596,3799871336,72964749124,300763743435,28764178680,600000000150,8105677620,12065883000,64823739620,143507089038,214553052204,52341579948,13508187750,2012167425,34447122186,34447122186,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r98,lp3313d50410r45,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r111,lp3313d50410r168,lp3313d50410r182,lp3313d50410r212,lp3313d50410r95,lp3313d50410r258,lp3313d50410r260,lp3313d50410r196],[15,600000000000,85446949596,3799871336,72964749124,300763743435,28764178680,600000000150,8105677620,12065883000,64823739620,143507089038,214553052204,52341579948,13508187750,2012167425,34447122186,34447122186,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r98,lp3313d50410r45,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r111,lp3313d50410r168,lp3313d50410r182,lp3313d50410r212,lp3313d50410r214,lp3313d50410r258,lp3313d50410r261,lp3313d50410r196],[15,600000000000,85446949596,3799871336,72964749124,300763743435,28764178680,600000000150,8105677620,12065883000,64823739620,143507089038,214553052204,52341579948,13508187750,2012167425,34447122186,34447122186,12000106350]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r98,lp3313d50410r34,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r181,lp3313d50410r168,lp3313d50410r182,lp3313d50410r262,lp3313d50410r263,lp3313d50410r183,lp3313d50410r258,lp3313d50410r186],[9,360000000000,43453816820,53238593764,23590297996,180458246061,17258507208,360000000090,4863406572,7239529800,13658554424,75707068044,212253252304,16263534360,8104912650,1207300455,4744228230,9312213105,7200063810]⟩,⟨[lp3313d50410r165,lp3313d50410r98,lp3313d50410r45,lp3313d50410r203,lp3313d50410r85,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r108,lp3313d50410r200,lp3313d50410r167,lp3313d50410r168,lp3313d50410r182,lp3313d50410r94,lp3313d50410r209,lp3313d50410r262,lp3313d50410r173,lp3313d50410r264,lp3313d50410r258],[15,85446949596,3799871336,72964749124,300763743435,28764178680,600000000150,8105677620,12065883000,64823739620,600000000000,214553052204,52341579948,3061278264,2012167425,10446909486,743507089038,12000106350,34447122186]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r34,lp3313d50410r85,lp3313d50410r93,lp3313d50410r88,lp3313d50410r265,lp3313d50410r223,lp3313d50410r183,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r227,lp3313d50410r110,lp3313d50410r127,lp3313d50410r228,lp3313d50410r99,lp3313d50410r266],[1,40000000000,900545850,3000,21968528141,40000000010,540378508,7035252476,7035252476,22875164182,-958805956,134144495,800007090,47035252996,39999997000,11355963524,20000000120,804392200,7035252476]⟩,⟨[lp3313d50410r165,lp3313d50410r84,lp3313d50410r119,lp3313d50410r109,lp3313d50410r45,lp3313d50410r133,lp3313d50410r86,lp3313d50410r93,lp3313d50410r88,lp3313d50410r267,lp3313d50410r111,lp3313d50410r223,lp3313d50410r195,lp3313d50410r95,lp3313d50410r196,lp3313d50410r127,lp3313d50410r228,lp3313d50410r99,lp3313d50410r268],[2,80000000000,1801091700,125614775418,183622337692,87874106564,43937056282,80000000020,1080757016,117740663894,217872009328,-117740663894,20050916229,268288990,1600014180,22711927048,165614775658,1608784400,117740663894]⟩]
private theorem lp3313d50410k16:FQ.allOk 18 lp3313d50410c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x257tr12:MixRules62 .psi 512 ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090:=by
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos ez ezr erz z0x0 z0x1 z0x2 d0x3 d1x0 d2x0
     ·rcases step53 r (0) with d3x0|d3x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pos ez ezr z0x1 z0x2 d0x0 d0x3 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re un ezr z0x0 z0x1 z0x2 d0x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 3 ζ h.q.hc h.bi h.so h.cz h.pay.pos un ez ezr erz z0x0 z0x1 z0x2 d0x3 d2x0 d3x0
    ·rcases step53 r (0) with d2x0|d2x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pos ut ez z0x1 z0x2 d0x0 d0x3 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re un ezr z0x0 z0x1 z0x2 d0x3 d2x0 d3x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 6 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 d0x3 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x3 d1x1 d3x0 d3x1 d3x5 ve vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 1 ζ h.q.hc h.bi h.cz h.pay.pos h.pay.pole.1 un uv av ez erz z0x0 z0x1 z0x2 d0x3 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 2 ζ h.q.hc h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ez ezr erz z0x0 z0x1 z0x2 d0x3 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 2 ζ h.q.hc h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ez ezr erz z0x0 z0x1 z0x2 d0x3 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz ut ez erz z0x0 z0x1 z0x2 d0x3 d1x0 d1x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 4 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d0x3 d1x0 d1x1 d1x2 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 7 ζ h.q.hc h.bi h.so h.pay.pos h.pay.pole.1 re un ez ezr erz z0x0 z0x1 z0x2 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp3313d50410k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3313d50410k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ezr erz az hz.hw z0x0 d1x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor un ezr erz z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3313d50410k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3313d50410k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp3313d50410k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp3313d50410k5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3313d50410k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3313d50410k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp3313d50410k5 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3313d50410k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3313d50410k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz re ut erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3313d50410k7 10 ζ h.q.hc h.q.hL h.q.hX h.b0 h.bi h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 13 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.q.hK h.bi h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 14 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3313d50410k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k11 15 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 0 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 1 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3313d50410k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp3313d50410k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 2 ζ h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp3313d50410k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp3313d50410k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 5 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor um ut uv av cm hg ie her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 6 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor um ut uv av cm hg ie her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 7 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp3313d50410k16 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs hL hX d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 8 ζ h.q.hc h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hs hL hX d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp3313d50410k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp3313d50410k16 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 9 ζ h.q.hc h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp3313d50410k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp3313d50410k16 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 10 ζ h.q.hc h.bi h.so h.cz h.pay.pos um ut uv ie hk hs g0x0 wax1 wax2 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp3313d50410k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp3313d50410k16 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu xmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ie hs g0x0 wax0 wax1 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3313d50410k16 4 ζ h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs hL hX lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 11 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uv ur cm ie hk rv lmu2 xmu2 g0x0 y2 d0x0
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
   ·exact False.elim (FQ.f8 lp3313d50410k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp3313d50410k5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
     ·rcases step53 k (281) with d2x0|d2x0
      ·rcases step53 r (460) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lp3313d50410k5 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0
        ·exact False.elim (FQ.f9 lp3313d50410k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d4x2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 d0x1 d1x0 d2x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 r (462) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp3313d50410k6 1 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos uv ie g0x0 wax0 d0x1 d2x0 d2x1 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp3313d50410k6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lp3313d50410k6 3 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·exact False.elim (FQ.f2 lp3313d50410k1 3 d3x0 d5x0 d6x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3313d50410k16 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ay high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3313d50410k16 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ya hg high.eq wax0 wax1 d0x2 d3x0 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k13 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d0x2 d3x0 d4x0 d5x1
         ·exact False.elim (FQ.f9 lp3313d50410k6 4 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d4x0 d5x2)
        ·rcases step53 w (666) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x2 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3313d50410k12 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x2 d3x0 d5x0
       ·rcases step53 k (333) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp3313d50410k6 5 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d3x2 d4x0 d5x0)
         ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
          ·exact False.elim (FQ.f1 lp3313d50410k0 0 d3x1 d6x0)
          ·rcases step53 T (2) with d7x0|d7x0
           ·rcases splitGap53 h.q.hp (by decide) (179) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lp3313d50410k6 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d3x2 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 1 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz um high.eq g0x0 wax0 wax1 d0x2 d4x0 d5x0 d6x1 d7x0 d8x0
           ·rcases splitGap53 h.q.hp (by decide) (179) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lp3313d50410k6 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d3x2 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 2 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz h.pay.pos um high.eq g0x0 wax0 wax1 d0x2 d2x0 d5x0 d6x1 d8x0
        ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (FQ.f1 lp3313d50410k0 0 d3x1 d5x0)
         ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
          ·exact False.elim (FQ.f1 lp3313d50410k0 0 d3x1 d6x0)
          ·rcases step53 r (360) with d7x0|d7x0
           ·exact False.elim (FQ.f5 lp3313d50410k3 0 hg high.eq wax0 d3x2 d4x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um high.eq g0x0 wax0 wax1 d0x2 d2x0 d4x0 d6x1 d7x0
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp3313d50410k4 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x2 d2x0 d2x1 d2x5 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp3313d50410k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 5 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor un av hg high.eq high.w2 wax0 wax1 d2x2 d3x0 d4x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 7 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 8 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.floor um ie lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x2
        ·exact False.elim (FQ.f1 lp3313d50410k0 0 d0x0 d4x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 10 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 11 ζ h.q.hc h.q.hX h.q.hv.2 h.q.ha h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 d0x0 d1x2 d2x0 d3x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lp3313d50410k4 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp3313d50410k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k14 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp3313d50410k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp3313d50410k15 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x257tr12
