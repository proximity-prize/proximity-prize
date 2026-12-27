import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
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
private noncomputable def fg73r2:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fg73r3:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.le (.v 0) (.k 128)
private noncomputable def fg73r5:FQ.R:=.le (.mul (4) (.v 1)) (.v 0)
private noncomputable def fg73r6:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def fg73r7:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r9:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r11:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r12:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 57))
private noncomputable def fg73r14:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 0)
private noncomputable def fg73r15:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r16:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r17:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r18:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r20:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r22:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r23:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r25:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r26:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r27:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r28:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r29:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r30:FQ.R:=.le (.v 2) (.k 116)
private noncomputable def fg73r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 2)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r32:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r33:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fg73r34:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 4)) (.v 3)) (.v 2))
private noncomputable def fg73r35:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r36:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fg73r37:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 5)
private noncomputable def fg73r38:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r39:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r40:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r42:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r43:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r44:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 51))
private noncomputable def fg73r45:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r46:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fg73r47:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 2))
private noncomputable def fg73r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 2)) (.v 4))) (.mul (4) (.k 128))
private noncomputable def fg73r49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r50:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r51:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r52:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r53:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r54:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def fg73r55:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 0)) (.k 1)) (.v 4)) (.v 5)) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r56:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r57:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r58:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r59:FQ.R:=.le (.sub (.mul (2) (.v 0)) (.mul (2) (.v 2))) (.v 4)
private noncomputable def fg73r60:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 0))) (.v 4)) (.v 3)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r61:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r62:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r63:FQ.R:=.le (.add (.v 2) (.v 7)) (.k 1)
private noncomputable def fg73r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 5)) (.v 0))
private noncomputable def fg73r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 1)) (.v 0))) (.k 128)
private noncomputable def fg73r66:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r67:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r68:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r70:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r71:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r72:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r73:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r74:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r75:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r77:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r78:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r79:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r81:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r82:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r83:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r84:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r85:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r86:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r87:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 0))
private noncomputable def fg73r88:FQ.R:=.le (.v 3) (.k 115)
private noncomputable def fg73r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (3) (.k 128))
private noncomputable def fg73r90:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r91:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 6))) (.v 5)) (.sub (.mul (2) (.v 7)) (.v 0))
private noncomputable def fg73r92:FQ.R:=.le (.add (.v 6) (.v 4)) (.k 1)
private noncomputable def fg73r93:FQ.R:=.le (.v 3) (.k 114)
private noncomputable def fg73r94:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fg73r95:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r96:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 7)) (.v 4)) (.k 1)) (.v 8)) (.v 6)) (.sub (.add (.mul (3) (.v 8)) (.v 0)) (.mul (2) (.v 1)))
private noncomputable def fg73r97:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 4)
private noncomputable def fg73r98:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (3) (.k 128))
private noncomputable def fg73r99:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r100:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 0)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r101:FQ.R:=.le (.sub (.v 4) (.v 8)) (.mul (2) (.k 50))
private noncomputable def fg73r102:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (4) (.k 128))
private noncomputable def fg73r103:FQ.R:=.le (.v 0) (.k 102)
private noncomputable def fg73r104:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r105:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 0))
private noncomputable def fg73r106:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 7))) (.v 5)) (.sub (.mul (2) (.v 8)) (.v 2))
private noncomputable def fg73r107:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r108:FQ.R:=.le (.add (.v 7) (.v 6)) (.v 1)
private noncomputable def fg73r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (4) (.k 128))
private noncomputable def fg73r110:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (460243698796677891797356032) (.sub (.v 0) (.v 1))) (.mul (401659211230596238787586048) (.v 1))) (.mul (-488169554507109085612280320) (.v 2))) (.mul (93889029897730847827130032) (.v 3))) (.mul (301719619306241613754181968) (.sub (.v 4) (.v 5)))) (.mul (-395608649203972461581312000) (.v 6))) (.mul (-63306924998111206419882320) (.sub (.v 7) (.v 5)))) (.mul (14419069405871779357761473) (.v 8))) (.mul (9557110079854927063654400) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (3025281013311888603137024) (.v 11))) (.mul (16989184748563437097989398) (.v 12))) (.mul (1593790350071462440159182) (.v 13))) (.mul (11045360199313414284493034) (.v 14))) (.mul (5571023026058477460498656) (.v 15))) (.k 0)
private noncomputable def fg73r111:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r112:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r113:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r114:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r116:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r117:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r118:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r119:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r120:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r121:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r122:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r123:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r124:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def fg73r125:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def fg73r126:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r128:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r129:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r130:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r131:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fg73r132:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r133:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fg73r134:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r135:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fg73r136:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r137:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r138:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r139:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r140:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r141:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r142:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r143:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r144:FQ.R:=.le (.sub (.v 11) (.k 2)) (.v 10)
private noncomputable def fg73r145:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 11))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r146:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r147:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fg73r148:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fg73r149:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fg73r150:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r151:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r152:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r153:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r154:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r155:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r156:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r157:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r158:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r159:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r161:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r162:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r163:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r164:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r165:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r166:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r168:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r169:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r170:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r171:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r172:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r173:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r174:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r175:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r176:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r177:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r178:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fg73r179:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fg73r180:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r181:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fg73r182:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r183:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (460243698796677891797356032) (.sub (.v 0) (.v 1))) (.mul (401659211230596238787586048) (.v 1))) (.mul (-488169554507109085612280320) (.v 2))) (.mul (93889029897730847827130032) (.v 3))) (.mul (301719619306241613754181968) (.sub (.v 4) (.v 5)))) (.mul (-395608649203972461581312000) (.v 6))) (.mul (-63306924998111206419882320) (.sub (.v 7) (.v 5)))) (.mul (14419069405871779357761473) (.v 8))) (.mul (9557110079854927063654400) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (3025281013311888603137024) (.v 11))) (.mul (-170857105445011305902343058) (.v 12))) (.mul (16989184748563437097989398) (.v 13))) (.mul (1593790350071462440159182) (.v 14))) (.mul (11045360199313414284493034) (.v 15))) (.mul (5571023026058477460498656) (.v 16))) (.k 0)
private noncomputable def fg73r184:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r185:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r186:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r187:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fg73r188:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r189:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r190:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def fg73r191:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fg73r192:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r193:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r194:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fg73r195:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def fg73r196:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r197:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r198:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def fg73r199:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 8)
private noncomputable def fg73r200:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 14)
private noncomputable def fg73r201:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r202:FQ.R:=.eq (.v 12) (.k 128)
private noncomputable def fg73r203:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r204:FQ.R:=.le (.mul (4) (.k 128)) (.v 16)
private noncomputable def fg73r205:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def fg73r206:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def fg73r207:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r208:FQ.R:=.le (.mul (9) (.k 128)) (.v 14)
private noncomputable def fg73r209:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r210:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r211:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r212:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fg73r213:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r214:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r215:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r216:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r217:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r218:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def fg73r219:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r220:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fg73r221:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r222:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r223:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r224:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r225:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r226:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r227:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r228:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fg73r229:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r230:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r231:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r232:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fg73r233:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def fg73r234:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fg73r235:FQ.R:=.le (.mul (2) (.k 128)) (.v 14)
private noncomputable def fg73r236:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def fg73r237:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def fg73r238:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def fg73r239:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 12)) (.k 128))
private noncomputable def fg73r240:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r241:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r242:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 17)) (.v 4))
private noncomputable def fg73r243:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def fg73r244:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r245:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 4)
private noncomputable def fg73r246:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fg73r247:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fg73r248:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fg73r249:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r250:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r251:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r252:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def fg73r253:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def fg73r254:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r255:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r256:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r257:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r258:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 11))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r259:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r260:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fg73r261:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r262:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r263:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r264:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fg73r265:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r266:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fg73r267:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r268:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r269:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r270:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r271:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r272:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r273:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r274:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fg73r275:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r276:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fg73r277:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r278:FQ.R:=.eq (.v 12) (.mul (2) (.k 128))
private noncomputable def fg73r279:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r280:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r281:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r282:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 8))
private noncomputable def fg73r283:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r284:FQ.R:=.eq (.v 12) (.mul (3) (.k 128))
private noncomputable def fg73r285:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 128))
private noncomputable def fg73r286:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r287:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r288:FQ.R:=.le (.mul (4) (.k 128)) (.v 12)
private noncomputable def fg73r289:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r290:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def fg73r291:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def fg73r292:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def fg73r293:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def fg73r294:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r295:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def fg73r296:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 14)
private noncomputable def fg73r297:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r298:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 17))) (.v 16)
private noncomputable def fg73r299:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r300:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r301:FQ.R:=.le (.mul (4) (.v 12)) (.v 13)
private noncomputable def fg73r302:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def fg73r303:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def fg73r304:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 19))) (.v 16)
private noncomputable def fg73r305:FQ.R:=.le (.mul (4) (.v 12)) (.v 17)
private noncomputable def fg73r306:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 12)) (.k 128))
private noncomputable def fg73r307:FQ.R:=.le (.mul (4) (.v 12)) (.v 18)
private noncomputable def fg73r308:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 19))) (.v 15)
private noncomputable def fg73r309:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 20))) (.v 14)
private noncomputable def fg73r310:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r311:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 18))) (.v 16)
private noncomputable def fg73r312:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r313:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r314:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def fg73r315:FQ.R:=.le (.sub (.v 19) (.k 128)) (.v 13)
private noncomputable def fg73r316:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 20))) (.v 15)
private noncomputable def fg73r317:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
private noncomputable def fg73r318:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r319:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 20)
private noncomputable def fg73r320:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fg73r321:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r322:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 20))) (.v 16)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r4,fg73r5,fg73r6],[1,1,4]⟩,⟨[fg73r7,fg73r8,fg73r9],[1,1,4]⟩,⟨[fg73r7,fg73r9,fg73r10],[1,4,1]⟩,⟨[fg73r0,fg73r11,fg73r12],[1,1,1]⟩,⟨[fg73r13,fg73r14,fg73r11],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r15,fg73r16],[1,1]⟩,⟨[fg73r17,fg73r18],[1,1]⟩,⟨[fg73r19,fg73r20],[-1,1]⟩,⟨[fg73r21,fg73r22],[1,-1]⟩,⟨[fg73r21,fg73r23],[1,1]⟩,⟨[fg73r24,fg73r21],[-1,1]⟩,⟨[fg73r24,fg73r22],[1,-1]⟩,⟨[fg73r24,fg73r23],[1,1]⟩,⟨[fg73r25,fg73r26],[1,1]⟩,⟨[fg73r21,fg73r26],[1,1]⟩,⟨[fg73r22,fg73r23],[1,1]⟩,⟨[fg73r25,fg73r23],[1,1]⟩,⟨[fg73r21,fg73r27],[1,1]⟩,⟨[fg73r25,fg73r27],[1,1]⟩,⟨[fg73r22,fg73r27],[1,1]⟩,⟨[fg73r21,fg73r28],[1,1]⟩,⟨[fg73r25,fg73r28],[1,1]⟩,⟨[fg73r22,fg73r28],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r29,fg73r30,fg73r31,fg73r32,fg73r33,fg73r34],[2,10,1,-6,12,-6]⟩]
private theorem fg73k3:WidePrice73.allOkay73 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r35,fg73r36,fg73r37,fg73r38,fg73r39,fg73r40,fg73r41],[4,12,4,4,28,12,-1]⟩,⟨[fg73r42,fg73r43,fg73r44,fg73r45,fg73r46,fg73r47,fg73r48],[10,-6,10,2,12,-6,1]⟩,⟨[fg73r39,fg73r49,fg73r50,fg73r51,fg73r52,fg73r53],[1,1,1,2,-3,1]⟩,⟨[fg73r54,fg73r55,fg73r38,fg73r56,fg73r32,fg73r52],[1,1,1,2,-3,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r57,fg73r58,fg73r59,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65],[4,1,1,1,2,51,43,2,-1]⟩,⟨[fg73r35,fg73r66,fg73r61,fg73r67,fg73r68,fg73r38,fg73r39,fg73r40,fg73r69],[2,4,1,1,1,2,51,43,-1]⟩,⟨[fg73r35,fg73r66,fg73r61,fg73r67,fg73r68,fg73r38,fg73r39,fg73r40,fg73r70],[2,4,1,1,1,2,51,43,1]⟩,⟨[fg73r71,fg73r72,fg73r73,fg73r74,fg73r61,fg73r75,fg73r58,fg73r76,fg73r77],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r39,fg73r78,fg73r79,fg73r80,fg73r61,fg73r81,fg73r82,fg73r83,fg73r84],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r85,fg73r73,fg73r86,fg73r38,fg73r87,fg73r61,fg73r88,fg73r6,fg73r89],[-6,8,6,6,2,2,10,12,1]⟩,⟨[fg73r85,fg73r73,fg73r90,fg73r38,fg73r91,fg73r92,fg73r93,fg73r6,fg73r89],[-6,14,2,6,2,6,10,12,1]⟩]
private theorem fg73k5:WidePrice73.allOkay73 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r35,fg73r40,fg73r94,fg73r95,fg73r39,fg73r38,fg73r96,fg73r46,fg73r97,fg73r98],[2,2,-2,4,8,2,2,4,2,1]⟩,⟨[fg73r39,fg73r99,fg73r74,fg73r61,fg73r58,fg73r100,fg73r101,fg73r77,fg73r95,fg73r102],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[fg73r103,fg73r104,fg73r105,fg73r90,fg73r73,fg73r61,fg73r106,fg73r107,fg73r108,fg73r109],[16,6,-6,2,6,14,2,12,6,1]⟩]
private theorem fg73k6:WidePrice73.allOkay73 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r110,fg73r111,fg73r112,fg73r113,fg73r114,fg73r115,fg73r116,fg73r39,fg73r117,fg73r118,fg73r38,fg73r119,fg73r120,fg73r121,fg73r122,fg73r123],[1,-93889029897730847827130032,119206347154065203667149824,157195954895842054247012352,119206347154065203667149824,14419069405871779357761473,58584487566081653009769984,244463256334754184540573696,9557110079854927063654400,3025281013311888603137024,64635049592705430216044032,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000]⟩,⟨[fg73r110,fg73r111,fg73r112,fg73r113,fg73r114,fg73r115,fg73r116,fg73r39,fg73r117,fg73r118,fg73r38,fg73r119,fg73r120,fg73r121,fg73r124,fg73r123],[1,-93889029897730847827130032,119206347154065203667149824,157195954895842054247012352,119206347154065203667149824,14419069405871779357761473,58584487566081653009769984,244463256334754184540573696,9557110079854927063654400,3025281013311888603137024,64635049592705430216044032,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000]⟩,⟨[fg73r110,fg73r111,fg73r112,fg73r113,fg73r114,fg73r115,fg73r116,fg73r39,fg73r117,fg73r118,fg73r38,fg73r119,fg73r120,fg73r125,fg73r122,fg73r123],[1,-93889029897730847827130032,119206347154065203667149824,157195954895842054247012352,119206347154065203667149824,14419069405871779357761473,58584487566081653009769984,244463256334754184540573696,9557110079854927063654400,3025281013311888603137024,64635049592705430216044032,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000]⟩,⟨[fg73r110,fg73r111,fg73r112,fg73r113,fg73r114,fg73r115,fg73r116,fg73r39,fg73r117,fg73r118,fg73r38,fg73r119,fg73r120,fg73r125,fg73r124,fg73r123],[1,-93889029897730847827130032,119206347154065203667149824,157195954895842054247012352,119206347154065203667149824,14419069405871779357761473,58584487566081653009769984,244463256334754184540573696,9557110079854927063654400,3025281013311888603137024,64635049592705430216044032,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000]⟩,⟨[fg73r110,fg73r126,fg73r127,fg73r115,fg73r116,fg73r39,fg73r128,fg73r117,fg73r129,fg73r130,fg73r131,fg73r132,fg73r133,fg73r134,fg73r135,fg73r123,fg73r136],[3,1186825947611917384743936000,715238082924391222002898944,43257208217615338073284419,175753462698244959029309952,1204977633691788716362758144,454193136770054114591081984,28671330239564781190963200,242893260074465775792994816,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,17394727917472048149955072,16713069078175432381495968,716783255989119529774080000,211945601329038048354203838]⟩,⟨[fg73r110,fg73r126,fg73r127,fg73r115,fg73r116,fg73r39,fg73r128,fg73r117,fg73r129,fg73r130,fg73r131,fg73r132,fg73r133,fg73r134,fg73r124,fg73r123,fg73r136],[3,1186825947611917384743936000,715238082924391222002898944,43257208217615338073284419,175753462698244959029309952,1204977633691788716362758144,454193136770054114591081984,28671330239564781190963200,242893260074465775792994816,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,17394727917472048149955072,16713069078175432381495968,716783255989119529774080000,211945601329038048354203838]⟩,⟨[fg73r110,fg73r126,fg73r127,fg73r115,fg73r116,fg73r39,fg73r128,fg73r117,fg73r129,fg73r130,fg73r131,fg73r132,fg73r125,fg73r134,fg73r135,fg73r123,fg73r136],[3,1186825947611917384743936000,715238082924391222002898944,43257208217615338073284419,175753462698244959029309952,1204977633691788716362758144,454193136770054114591081984,28671330239564781190963200,242893260074465775792994816,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,17394727917472048149955072,16713069078175432381495968,716783255989119529774080000,211945601329038048354203838]⟩,⟨[fg73r110,fg73r126,fg73r127,fg73r115,fg73r116,fg73r39,fg73r128,fg73r117,fg73r129,fg73r130,fg73r131,fg73r132,fg73r125,fg73r134,fg73r124,fg73r123,fg73r136],[3,1186825947611917384743936000,715238082924391222002898944,43257208217615338073284419,175753462698244959029309952,1204977633691788716362758144,454193136770054114591081984,28671330239564781190963200,242893260074465775792994816,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,17394727917472048149955072,16713069078175432381495968,716783255989119529774080000,211945601329038048354203838]⟩,⟨[fg73r110,fg73r126,fg73r127,fg73r115,fg73r116,fg73r39,fg73r128,fg73r117,fg73r129,fg73r130,fg73r131,fg73r132,fg73r137,fg73r134,fg73r138,fg73r123,fg73r139],[3,1186825947611917384743936000,715238082924391222002898944,43257208217615338073284419,175753462698244959029309952,1204977633691788716362758144,454193136770054114591081984,28671330239564781190963200,242893260074465775792994816,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,17394727917472048149955072,16713069078175432381495968,716783255989119529774080000,178809520731097805500724736]⟩]
private theorem fg73k7:WidePrice73.allOkay73 16 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r110,fg73r140,fg73r141,fg73r73,fg73r142,fg73r143,fg73r115,fg73r144,fg73r113,fg73r145,fg73r38,fg73r146,fg73r131,fg73r147,fg73r148,fg73r149,fg73r116,fg73r150],[1,2703706987010313745348352,382456089090278005631862784,47613864503193712232585216,171685896080923085686784,165872694872120964505002496,14419069405871779357761473,238927751996373176591360000,347823098804697826263040000,6853403092844613318306048,255090507605480279146384896,47613864503193712232585216,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,58584487566081653009769984,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r141,fg73r73,fg73r142,fg73r143,fg73r115,fg73r144,fg73r113,fg73r145,fg73r38,fg73r146,fg73r140,fg73r131,fg73r147,fg73r148,fg73r124,fg73r116,fg73r150],[1,382456089090278005631862784,47613864503193712232585216,171685896080923085686784,165872694872120964505002496,14419069405871779357761473,238927751996373176591360000,347823098804697826263040000,6853403092844613318306048,255090507605480279146384896,47613864503193712232585216,2703706987010313745348352,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,58584487566081653009769984,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r141,fg73r73,fg73r142,fg73r143,fg73r115,fg73r144,fg73r113,fg73r145,fg73r38,fg73r146,fg73r140,fg73r131,fg73r147,fg73r125,fg73r149,fg73r116,fg73r150],[1,382456089090278005631862784,47613864503193712232585216,171685896080923085686784,165872694872120964505002496,14419069405871779357761473,238927751996373176591360000,347823098804697826263040000,6853403092844613318306048,255090507605480279146384896,47613864503193712232585216,2703706987010313745348352,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,58584487566081653009769984,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r141,fg73r73,fg73r142,fg73r143,fg73r115,fg73r144,fg73r113,fg73r145,fg73r38,fg73r146,fg73r140,fg73r131,fg73r147,fg73r125,fg73r124,fg73r116,fg73r150],[1,382456089090278005631862784,47613864503193712232585216,171685896080923085686784,165872694872120964505002496,14419069405871779357761473,238927751996373176591360000,347823098804697826263040000,6853403092844613318306048,255090507605480279146384896,47613864503193712232585216,2703706987010313745348352,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,58584487566081653009769984,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r140,fg73r141,fg73r143,fg73r142,fg73r146,fg73r115,fg73r116,fg73r145,fg73r113,fg73r38,fg73r73,fg73r131,fg73r147,fg73r148,fg73r144,fg73r149,fg73r150],[1,2703706987010313745348352,382456089090278005631862784,165872694872120964505002496,171685896080923085686784,47613864503193712232585216,14419069405871779357761473,58584487566081653009769984,6853403092844613318306048,347823098804697826263040000,255090507605480279146384896,47613864503193712232585216,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,238927751996373176591360000,5571023026058477460498656,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r141,fg73r143,fg73r142,fg73r146,fg73r115,fg73r116,fg73r145,fg73r113,fg73r38,fg73r73,fg73r140,fg73r131,fg73r147,fg73r148,fg73r144,fg73r124,fg73r150],[1,382456089090278005631862784,165872694872120964505002496,171685896080923085686784,47613864503193712232585216,14419069405871779357761473,58584487566081653009769984,6853403092844613318306048,347823098804697826263040000,255090507605480279146384896,47613864503193712232585216,2703706987010313745348352,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,238927751996373176591360000,5571023026058477460498656,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r151,fg73r152,fg73r126,fg73r114,fg73r118,fg73r115,fg73r116,fg73r153,fg73r90,fg73r112,fg73r131,fg73r147,fg73r148,fg73r39,fg73r149,fg73r123,fg73r150],[3,9557110079854927063654400,901657818280997880605485056,710515616683899339332397056,376996523418713958752221952,9075843039935665809411072,43257208217615338073284419,175753462698244959029309952,1045014469478821786560301056,38754963913036695501544960,51528257110029451341044992,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,125024194668181958169810944,16713069078175432381495968,716783255989119529774080000,-427241490591552853146966788]⟩,⟨[fg73r110,fg73r152,fg73r126,fg73r114,fg73r118,fg73r115,fg73r116,fg73r153,fg73r90,fg73r112,fg73r151,fg73r131,fg73r147,fg73r148,fg73r39,fg73r124,fg73r123,fg73r150],[3,901657818280997880605485056,710515616683899339332397056,376996523418713958752221952,9075843039935665809411072,43257208217615338073284419,175753462698244959029309952,1045014469478821786560301056,38754963913036695501544960,51528257110029451341044992,9557110079854927063654400,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,125024194668181958169810944,16713069078175432381495968,716783255989119529774080000,-427241490591552853146966788]⟩,⟨[fg73r110,fg73r154,fg73r114,fg73r38,fg73r113,fg73r115,fg73r116,fg73r141,fg73r155,fg73r118,fg73r90,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,220552327720703968346824704,159691092703011931595527680,151163546283631175575351296,14419069405871779357761473,58584487566081653009769984,240938554867110136148580352,25903578070374277216356352,3025281013311888603137024,202691961133277529359349760,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,99592706540023189750984704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r157,fg73r113,fg73r158,fg73r115,fg73r116,fg73r141,fg73r73,fg73r61,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r152,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,242073974382817583248919808,99592706540023189750984704,14419069405871779357761473,58584487566081653009769984,201835282908672282907724544,47270492711031866061211648,85393077175218298258967808,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,47785550399274635318272000,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r160,fg73r118,fg73r113,fg73r115,fg73r116,fg73r114,fg73r152,fg73r158,fg73r73,fg73r90,fg73r131,fg73r147,fg73r148,fg73r38,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,3025281013311888603137024,61624854097292783610468352,14419069405871779357761473,58584487566081653009769984,190627143908855772016027648,143356651197823905954816000,4021605741473919114440704,47785550399274635318272000,142841593509581136697755648,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,20356047246661944755152384,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r161,fg73r158,fg73r38,fg73r114,fg73r159,fg73r115,fg73r116,fg73r113,fg73r61,fg73r155,fg73r130,fg73r131,fg73r147,fg73r148,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,99592706540023189750984704,354854900041584391983056384,71163267910669183720347648,45017798230084131343665152,14419069405871779357761473,58584487566081653009769984,300552606093665960201828352,215034976796735858932224000,71678325598911952977408000,48043079243396019946802176,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r162,fg73r158,fg73r73,fg73r115,fg73r116,fg73r61,fg73r113,fg73r118,fg73r114,fg73r38,fg73r131,fg73r147,fg73r148,fg73r152,fg73r149,fg73r123,fg73r150],[3,2389277519963731765913600,298778119620069569252954112,70905739066547799091817472,43257208217615338073284419,175753462698244959029309952,406949764926198554090902528,758301167083173974650669056,9075843039935665809411072,357619041462195611001449472,1066109873189481483720350208,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,95571100798549270636544000,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r163,fg73r158,fg73r152,fg73r113,fg73r38,fg73r115,fg73r116,fg73r61,fg73r118,fg73r73,fg73r131,fg73r147,fg73r148,fg73r114,fg73r149,fg73r123,fg73r150],[3,1194638759981865882956800,298778119620069569252954112,47785550399274635318272000,853872267881723245287213056,1257252074786580024993438208,43257208217615338073284419,175753462698244959029309952,502520865724747824727446528,9075843039935665809411072,70905739066547799091817472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,357619041462195611001449472,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r113,fg73r38,fg73r158,fg73r115,fg73r116,fg73r141,fg73r152,fg73r159,fg73r130,fg73r154,fg73r131,fg73r147,fg73r148,fg73r73,fg73r124,fg73r123,fg73r150],[1,371715874004335143922176000,259283799243035121346512384,99592706540023189750984704,14419069405871779357761473,58584487566081653009769984,72193383287154722234468352,47785550399274635318272000,116181066140753315064012800,119206347154065203667149824,4778555039927463531827200,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,47270492711031866061211648,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r164,fg73r73,fg73r61,fg73r113,fg73r115,fg73r116,fg73r114,fg73r165,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[5,6475894517593569304089088,636247793185065209480156160,1222686721490582761158074880,1701474725049963786456094720,72095347029358896788807365,292922437830408265048849920,596031735770326018335749120,17416880682043748355046912,15126405066559443015685120,1805827535464159214421347840,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,368445642348244562673141760,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r164,fg73r166,fg73r61,fg73r73,fg73r115,fg73r116,fg73r114,fg73r113,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[5,6475894517593569304089088,17416880682043748355046912,177673880567957859855260160,984585406825940176581094400,72095347029358896788807365,292922437830408265048849920,596031735770326018335749120,1004799497768213852254218240,15126405066559443015685120,760814694541534313118533120,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,368445642348244562673141760,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r164,fg73r167,fg73r61,fg73r73,fg73r115,fg73r116,fg73r114,fg73r113,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[5,15184334858615443481612544,8708440341021874177523456,134131678862848488967642880,810416600005502693030625280,72095347029358896788807365,292922437830408265048849920,596031735770326018335749120,1004799497768213852254218240,15126405066559443015685120,760814694541534313118533120,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,194276835527807079122672640,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r168,fg73r73,fg73r61,fg73r113,fg73r115,fg73r116,fg73r114,fg73r164,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[65,34833761364087496710093824,12451272675096347328453288960,1874338430332358469242209280,12365718243705030145102960640,937239511381665658254495745,3807991691795307445635048960,7748412565014238238364738560,101603509410760149308205056,196643265865272759203906560,8497240574476446202137177600,1104297008656623411369310870,103596372754645058610346830,717948412955371928492047210,4441455736886304347649904640,362116496693801034932412640,15530303879764256478438400000,-4631757511790977572878543020]⟩,⟨[fg73r110,fg73r169,fg73r73,fg73r164,fg73r61,fg73r115,fg73r116,fg73r114,fg73r113,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[5,1244062905860267739646208,934822890591529466995246080,8964020329314104783381504,165233251509355182458798080,72095347029358896788807365,292922437830408265048849920,596031735770326018335749120,1004799497768213852254218240,15126405066559443015685120,760814694541534313118533120,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,318683126113833853087293440,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r157,fg73r113,fg73r126,fg73r73,fg73r61,fg73r115,fg73r116,fg73r159,fg73r38,fg73r130,fg73r131,fg73r147,fg73r148,fg73r152,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,443909257291489866156644352,99592706540023189750984704,47270492711031866061211648,386821066623913770917677056,14419069405871779357761473,58584487566081653009769984,116181066140753315064012800,403670565817344565815449088,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,47785550399274635318272000,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r152,fg73r170,fg73r159,fg73r73,fg73r115,fg73r116,fg73r61,fg73r113,fg73r38,fg73r130,fg73r131,fg73r147,fg73r148,fg73r126,fg73r149,fg73r123,fg73r150],[1,47785550399274635318272000,4778555039927463531827200,116181066140753315064012800,142841593509581136697755648,14419069405871779357761473,58584487566081653009769984,100107764228265959008045056,252767055694391324883556352,116957263421696753905817088,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,99592706540023189750984704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r161,fg73r112,fg73r164,fg73r115,fg73r116,fg73r159,fg73r158,fg73r113,fg73r38,fg73r130,fg73r131,fg73r147,fg73r148,fg73r73,fg73r149,fg73r123,fg73r150],[1,2389277519963731765913600,11431329911575889572507648,2389277519963731765913600,14419069405871779357761473,58584487566081653009769984,116181066140753315064012800,51807156140748554432712704,252767055694391324883556352,69171713022422118587545088,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,179195813997279882443520000,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r162,fg73r113,fg73r158,fg73r115,fg73r116,fg73r38,fg73r152,fg73r61,fg73r114,fg73r130,fg73r131,fg73r147,fg73r148,fg73r73,fg73r149,fg73r123,fg73r150],[3,2389277519963731765913600,758301167083173974650669056,298778119620069569252954112,43257208217615338073284419,175753462698244959029309952,1047958187109610152101528064,95571100798549270636544000,397873921886262888281491456,348543198422259945192038400,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,79981582106483464901228544,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r163,fg73r61,fg73r152,fg73r113,fg73r115,fg73r116,fg73r159,fg73r158,fg73r38,fg73r130,fg73r131,fg73r147,fg73r148,fg73r73,fg73r149,fg73r123,fg73r150],[3,1194638759981865882956800,144901824262552213725997056,47785550399274635318272000,853872267881723245287213056,43257208217615338073284419,175753462698244959029309952,348543198422259945192038400,298778119620069569252954112,542013991862188802990539264,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,428524780528743410093266944,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r164,fg73r171,fg73r126,fg73r113,fg73r115,fg73r116,fg73r39,fg73r118,fg73r90,fg73r112,fg73r131,fg73r147,fg73r148,fg73r114,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,143356651197823905954816000,71678325598911952977408000,61624854097292783610468352,14419069405871779357761473,58584487566081653009769984,211013371055261939817783296,3025281013311888603137024,54828826405481158079635968,91791933951324624627331840,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,146620760356805782706967808,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r114,fg73r126,fg73r113,fg73r115,fg73r116,fg73r39,fg73r118,fg73r90,fg73r112,fg73r164,fg73r131,fg73r147,fg73r148,fg73r152,fg73r124,fg73r123,fg73r150],[1,146620760356805782706967808,71678325598911952977408000,61624854097292783610468352,14419069405871779357761473,58584487566081653009769984,67656719857438033862967296,3025281013311888603137024,54828826405481158079635968,91791933951324624627331840,4778555039927463531827200,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,143356651197823905954816000,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r172,fg73r159,fg73r61,fg73r155,fg73r115,fg73r116,fg73r113,fg73r126,fg73r38,fg73r130,fg73r131,fg73r147,fg73r148,fg73r73,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,116181066140753315064012800,28429438629354006030637056,71678325598911952977408000,14419069405871779357761473,58584487566081653009769984,300552606093665960201828352,99592706540023189750984704,212528364220246024542361088,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,71163267910669183720347648,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r159,fg73r61,fg73r155,fg73r115,fg73r116,fg73r113,fg73r126,fg73r38,fg73r130,fg73r172,fg73r131,fg73r147,fg73r148,fg73r73,fg73r124,fg73r123,fg73r150],[1,116181066140753315064012800,28429438629354006030637056,71678325598911952977408000,14419069405871779357761473,58584487566081653009769984,300552606093665960201828352,99592706540023189750984704,212528364220246024542361088,119206347154065203667149824,4778555039927463531827200,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,71163267910669183720347648,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r173,fg73r73,fg73r114,fg73r61,fg73r115,fg73r116,fg73r141,fg73r165,fg73r130,fg73r113,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[5,3237947258796784652044544,651374198251624652495841280,580905330703766575320064000,497860052992326309809850880,72095347029358896788807365,292922437830408265048849920,984925780429423703756325120,20654827940840533007091456,15126405066559443015685120,846066834972411468781551360,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,465584060112148102234478080,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r152,fg73r157,fg73r126,fg73r38,fg73r61,fg73r115,fg73r116,fg73r73,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r113,fg73r149,fg73r123,fg73r150],[1,47785550399274635318272000,4778555039927463531827200,99592706540023189750984704,403670565817344565815449088,386821066623913770917677056,14419069405871779357761473,58584487566081653009769984,47270492711031866061211648,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,443909257291489866156644352,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r38,fg73r158,fg73r115,fg73r116,fg73r73,fg73r165,fg73r61,fg73r159,fg73r130,fg73r152,fg73r131,fg73r147,fg73r148,fg73r113,fg73r124,fg73r123,fg73r150],[1,403670565817344565815449088,99592706540023189750984704,14419069405871779357761473,58584487566081653009769984,47270492711031866061211648,4778555039927463531827200,287228360083890581166692352,116181066140753315064012800,119206347154065203667149824,47785550399274635318272000,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,443909257291489866156644352,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩]
private theorem fg73k8:WidePrice73.allOkay73 17 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r110,fg73r173,fg73r39,fg73r126,fg73r114,fg73r115,fg73r116,fg73r174,fg73r165,fg73r90,fg73r118,fg73r131,fg73r147,fg73r148,fg73r175,fg73r149,fg73r123,fg73r150],[5,18496219053812077756526848,1903351535068253070231936000,682689791467029621873351680,933044551992510302120116480,72095347029358896788807365,292922437830408265048849920,2740558464165327822412957440,5396556145825239902609152,674025632444368567568734720,15126405066559443015685120,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,1533663085763218619548239360,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r39,fg73r126,fg73r114,fg73r115,fg73r116,fg73r174,fg73r165,fg73r90,fg73r118,fg73r173,fg73r131,fg73r147,fg73r148,fg73r175,fg73r124,fg73r123,fg73r150],[5,1903351535068253070231936000,682689791467029621873351680,933044551992510302120116480,72095347029358896788807365,292922437830408265048849920,2740558464165327822412957440,5396556145825239902609152,674025632444368567568734720,15126405066559443015685120,18496219053812077756526848,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,1533663085763218619548239360,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r166,fg73r113,fg73r176,fg73r61,fg73r115,fg73r116,fg73r73,fg73r114,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[5,17416880682043748355046912,1004799497768213852254218240,6475894517593569304089088,339571243507797092457487360,72095347029358896788807365,292922437830408265048849920,984585406825940176581094400,596031735770326018335749120,15126405066559443015685120,760814694541534313118533120,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,368445642348244562673141760,27855115130292387302493280,1194638759981865882956800000,-356289039368536736375272540]⟩,⟨[fg73r110,fg73r170,fg73r113,fg73r73,fg73r61,fg73r115,fg73r116,fg73r152,fg73r114,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r158,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,252767055694391324883556352,23635246355515933030605824,119721404842307972924210176,14419069405871779357761473,58584487566081653009769984,47785550399274635318272000,119206347154065203667149824,3025281013311888603137024,355369957729827161240116736,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,99592706540023189750984704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r166,fg73r113,fg73r73,fg73r61,fg73r115,fg73r116,fg73r152,fg73r114,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r158,fg73r124,fg73r123,fg73r150],[1,4778555039927463531827200,252767055694391324883556352,23635246355515933030605824,119721404842307972924210176,14419069405871779357761473,58584487566081653009769984,47785550399274635318272000,119206347154065203667149824,3025281013311888603137024,355369957729827161240116736,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,99592706540023189750984704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r173,fg73r167,fg73r38,fg73r141,fg73r115,fg73r116,fg73r113,fg73r73,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r158,fg73r149,fg73r123,fg73r150],[1,1303242283616580963225600,3475312756310882568601600,29044329137439151176656384,72193383287154722234468352,14419069405871779357761473,58584487566081653009769984,215326799970345428335104000,142841593509581136697755648,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,86560283703857380118728704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r167,fg73r38,fg73r141,fg73r115,fg73r116,fg73r113,fg73r73,fg73r159,fg73r130,fg73r173,fg73r131,fg73r147,fg73r148,fg73r158,fg73r124,fg73r123,fg73r150],[1,3475312756310882568601600,29044329137439151176656384,72193383287154722234468352,14419069405871779357761473,58584487566081653009769984,215326799970345428335104000,142841593509581136697755648,116181066140753315064012800,119206347154065203667149824,1303242283616580963225600,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,86560283703857380118728704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r168,fg73r73,fg73r61,fg73r113,fg73r115,fg73r116,fg73r114,fg73r173,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[125,82619311763362132028365824,25820512241230086080407802880,5949193352425923578732057600,23467601208938103665788139520,1802383675733972419720184125,7323060945760206626221248000,14900793394258150458393728000,101603509410760149308205056,378160126663986075392128000,15715594893003872546828695040,2123648093570429637248674750,199223793758932805019897750,1380670024914176785561629250,11433053223395297225791037440,696377878257309682562332000,29865968999546647073920000000,-8907225984213418409381813500]⟩,⟨[fg73r110,fg73r162,fg73r73,fg73r141,fg73r158,fg73r115,fg73r116,fg73r113,fg73r152,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r38,fg73r149,fg73r123,fg73r150],[3,2389277519963731765913600,428524780528743410093266944,49330723464002943089453056,298778119620069569252954112,43257208217615338073284419,175753462698244959029309952,708970443619171031561216000,95571100798549270636544000,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,252210343337084375538545152,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r73,fg73r141,fg73r158,fg73r115,fg73r116,fg73r113,fg73r152,fg73r159,fg73r130,fg73r168,fg73r131,fg73r147,fg73r148,fg73r38,fg73r124,fg73r123,fg73r150],[3,428524780528743410093266944,49330723464002943089453056,298778119620069569252954112,43257208217615338073284419,175753462698244959029309952,708970443619171031561216000,95571100798549270636544000,348543198422259945192038400,357619041462195611001449472,2389277519963731765913600,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,252210343337084375538545152,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r169,fg73r73,fg73r61,fg73r113,fg73r115,fg73r116,fg73r114,fg73r173,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[65,20654827940840533007091456,13228380017207575644943979520,3671915725605015185139230720,13062393470986780079304837120,937239511381665658254495745,3807991691795307445635048960,7748412565014238238364738560,62748142305198733483670528,196643265865272759203906560,9890591029039946070540930560,1104297008656623411369310870,103596372754645058610346830,717948412955371928492047210,5846044502049519998977300480,362116496693801034932412640,15530303879764256478438400000,-4631757511790977572878543020]⟩,⟨[fg73r110,fg73r163,fg73r73,fg73r141,fg73r113,fg73r115,fg73r116,fg73r152,fg73r158,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r38,fg73r149,fg73r123,fg73r150],[3,1194638759981865882956800,428524780528743410093266944,144901824262552213725997056,708970443619171031561216000,43257208217615338073284419,175753462698244959029309952,47785550399274635318272000,298778119620069569252954112,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,252210343337084375538545152,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r73,fg73r141,fg73r158,fg73r115,fg73r116,fg73r113,fg73r152,fg73r159,fg73r130,fg73r169,fg73r131,fg73r147,fg73r148,fg73r38,fg73r124,fg73r123,fg73r150],[3,428524780528743410093266944,144901824262552213725997056,298778119620069569252954112,43257208217615338073284419,175753462698244959029309952,708970443619171031561216000,47785550399274635318272000,348543198422259945192038400,357619041462195611001449472,1194638759981865882956800,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,252210343337084375538545152,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r177,fg73r73,fg73r114,fg73r61,fg73r115,fg73r116,fg73r141,fg73r165,fg73r130,fg73r113,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[15,12951789035187138608178176,2213158375458616729651087360,1742715992111299725960192000,1315493059743155773567102720,216286041088076690366422095,878767313491224795146549760,2857638923524367571707639040,58726536563724814369229824,45379215199678329047055360,2505821032329266559824208640,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,1493890598100347846264770560,83565345390877161907479840,3583916279945597648870400000,-1068867118105610209125817620]⟩,⟨[fg73r110,fg73r152,fg73r157,fg73r126,fg73r113,fg73r38,fg73r115,fg73r116,fg73r73,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r61,fg73r149,fg73r123,fg73r150],[1,47785550399274635318272000,4778555039927463531827200,99592706540023189750984704,443909257291489866156644352,403670565817344565815449088,14419069405871779357761473,58584487566081653009769984,47270492711031866061211648,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,386821066623913770917677056,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r177,fg73r166,fg73r73,fg73r61,fg73r115,fg73r116,fg73r114,fg73r113,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[15,12951789035187138608178176,58726536563724814369229824,3342309891533434687988628480,694919004643712812168007680,216286041088076690366422095,878767313491224795146549760,1788095207310978055007247360,3014398493304641556762654720,45379215199678329047055360,2282444083624602939355599360,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,1493890598100347846264770560,83565345390877161907479840,3583916279945597648870400000,-1068867118105610209125817620]⟩,⟨[fg73r110,fg73r170,fg73r61,fg73r73,fg73r152,fg73r115,fg73r116,fg73r114,fg73r113,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r158,fg73r149,fg73r123,fg73r150],[1,4778555039927463531827200,119721404842307972924210176,23635246355515933030605824,47785550399274635318272000,14419069405871779357761473,58584487566081653009769984,119206347154065203667149824,252767055694391324883556352,3025281013311888603137024,355369957729827161240116736,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,99592706540023189750984704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r177,fg73r167,fg73r38,fg73r141,fg73r115,fg73r116,fg73r113,fg73r73,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r158,fg73r149,fg73r123,fg73r150],[1,1433566511978239059548160,3344988527949224472279040,53805932526154189477942784,79361215847045917532209152,14419069405871779357761473,58584487566081653009769984,221191390246620042669619200,142841593509581136697755648,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,99592706540023189750984704,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r168,fg73r113,fg73r61,fg73r73,fg73r115,fg73r116,fg73r114,fg73r177,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[95,58726536563724814369229824,17916659726321566905445550080,3911765891379141023987133440,21167962646378419690594647040,1369811593557819038987339935,5565526318777757035928148480,11324602979636194348379233280,101603509410760149308205056,287401696264629417298017280,12106417733740159374482936320,1613972551113526524308992810,151410083256788931815122290,1049309218934774357026838230,9461307121302203026343546880,529247187475555358747372320,22698136439655451776179200000,-6769491748002197991130178260]⟩,⟨[fg73r110,fg73r162,fg73r73,fg73r38,fg73r141,fg73r115,fg73r116,fg73r113,fg73r152,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r158,fg73r149,fg73r123,fg73r150],[3,2389277519963731765913600,428524780528743410093266944,252210343337084375538545152,49330723464002943089453056,43257208217615338073284419,175753462698244959029309952,708970443619171031561216000,95571100798549270636544000,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,298778119620069569252954112,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r169,fg73r113,fg73r61,fg73r73,fg73r115,fg73r116,fg73r114,fg73r177,fg73r118,fg73r38,fg73r131,fg73r147,fg73r148,fg73r156,fg73r149,fg73r123,fg73r150],[25,7340817070465601796153728,5023997488841069261271091200,1207137121542625365587704320,5570516485889057813314380800,360476735146794483944036825,1464612189152041325244249600,2980158678851630091678745600,31374071152599366741835264,75632025332797215078425600,3804073472707671565592665600,424729618714085927449734950,39844758751786561003979550,276134004982835357112325850,2489817663500579743774617600,139275575651461936512466400,5973193799909329414784000000,-1781445196842683681876362700]⟩,⟨[fg73r110,fg73r163,fg73r73,fg73r158,fg73r141,fg73r115,fg73r116,fg73r113,fg73r152,fg73r159,fg73r130,fg73r131,fg73r147,fg73r148,fg73r38,fg73r149,fg73r123,fg73r150],[3,1194638759981865882956800,428524780528743410093266944,298778119620069569252954112,144901824262552213725997056,43257208217615338073284419,175753462698244959029309952,708970443619171031561216000,47785550399274635318272000,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,252210343337084375538545152,16713069078175432381495968,716783255989119529774080000,-213773423621122041825163524]⟩,⟨[fg73r110,fg73r151,fg73r126,fg73r39,fg73r115,fg73r116,fg73r114,fg73r118,fg73r90,fg73r112,fg73r177,fg73r131,fg73r147,fg73r148,fg73r152,fg73r124,fg73r123,fg73r150],[15,4243280837657060878259456,3443722409515452760561953920,1822533386285393087949399680,216286041088076690366422095,878767313491224795146549760,1939410454045591761811125440,45379215199678329047055360,302630493469227413607756160,203213448598125288655209280,65313404342426361660018816,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,4508289091404989403027425280,83565345390877161907479840,3583916279945597648870400000,-1047650713917324904734520340]⟩,⟨[fg73r110,fg73r73,fg73r126,fg73r142,fg73r141,fg73r115,fg73r116,fg73r113,fg73r38,fg73r130,fg73r151,fg73r131,fg73r147,fg73r125,fg73r114,fg73r149,fg73r123,fg73r150],[3,79981582106483464901228544,728848073213541287117402112,143356651197823905954816000,696652041506332457534445568,43257208217615338073284419,175753462698244959029309952,61649125576841517116223488,84724057690416954897084928,9075843039935665809411072,9557110079854927063654400,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,348543198422259945192038400,16713069078175432381495968,716783255989119529774080000,-165987873221847406506891524]⟩,⟨[fg73r110,fg73r73,fg73r126,fg73r142,fg73r141,fg73r115,fg73r116,fg73r113,fg73r38,fg73r130,fg73r151,fg73r131,fg73r147,fg73r125,fg73r114,fg73r124,fg73r123,fg73r150],[3,79981582106483464901228544,728848073213541287117402112,143356651197823905954816000,696652041506332457534445568,43257208217615338073284419,175753462698244959029309952,61649125576841517116223488,84724057690416954897084928,9075843039935665809411072,9557110079854927063654400,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,348543198422259945192038400,16713069078175432381495968,716783255989119529774080000,-165987873221847406506891524]⟩,⟨[fg73r110,fg73r140,fg73r141,fg73r73,fg73r142,fg73r143,fg73r115,fg73r144,fg73r113,fg73r145,fg73r38,fg73r146,fg73r131,fg73r178,fg73r179,fg73r135,fg73r116,fg73r180],[1,2703706987010313745348352,382456089090278005631862784,47613864503193712232585216,171685896080923085686784,165872694872120964505002496,14419069405871779357761473,238927751996373176591360000,347823098804697826263040000,6853403092844613318306048,255090507605480279146384896,47613864503193712232585216,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,58584487566081653009769984,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r140,fg73r141,fg73r144,fg73r142,fg73r146,fg73r115,fg73r116,fg73r145,fg73r113,fg73r143,fg73r73,fg73r131,fg73r178,fg73r179,fg73r38,fg73r135,fg73r180],[1,2703706987010313745348352,382456089090278005631862784,238927751996373176591360000,171685896080923085686784,47613864503193712232585216,14419069405871779357761473,58584487566081653009769984,6853403092844613318306048,347823098804697826263040000,165872694872120964505002496,47613864503193712232585216,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,255090507605480279146384896,5571023026058477460498656,-119043358272981982593326508]⟩,⟨[fg73r110,fg73r151,fg73r152,fg73r126,fg73r114,fg73r118,fg73r115,fg73r116,fg73r153,fg73r90,fg73r112,fg73r131,fg73r178,fg73r179,fg73r39,fg73r135,fg73r123,fg73r180],[3,9557110079854927063654400,901657818280997880605485056,710515616683899339332397056,376996523418713958752221952,9075843039935665809411072,43257208217615338073284419,175753462698244959029309952,1045014469478821786560301056,38754963913036695501544960,51528257110029451341044992,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,125024194668181958169810944,16713069078175432381495968,716783255989119529774080000,-427241490591552853146966788]⟩,⟨[fg73r110,fg73r154,fg73r113,fg73r38,fg73r158,fg73r115,fg73r116,fg73r141,fg73r152,fg73r159,fg73r130,fg73r131,fg73r178,fg73r179,fg73r73,fg73r135,fg73r123,fg73r180],[1,4778555039927463531827200,371715874004335143922176000,259283799243035121346512384,99592706540023189750984704,14419069405871779357761473,58584487566081653009769984,72193383287154722234468352,47785550399274635318272000,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,47270492711031866061211648,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r164,fg73r114,fg73r126,fg73r113,fg73r115,fg73r116,fg73r39,fg73r118,fg73r90,fg73r112,fg73r131,fg73r178,fg73r179,fg73r152,fg73r135,fg73r123,fg73r180],[1,4778555039927463531827200,146620760356805782706967808,71678325598911952977408000,61624854097292783610468352,14419069405871779357761473,58584487566081653009769984,67656719857438033862967296,3025281013311888603137024,54828826405481158079635968,91791933951324624627331840,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,143356651197823905954816000,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r172,fg73r159,fg73r61,fg73r155,fg73r115,fg73r116,fg73r113,fg73r126,fg73r38,fg73r130,fg73r131,fg73r178,fg73r179,fg73r73,fg73r135,fg73r123,fg73r180],[1,4778555039927463531827200,116181066140753315064012800,28429438629354006030637056,71678325598911952977408000,14419069405871779357761473,58584487566081653009769984,300552606093665960201828352,99592706540023189750984704,212528364220246024542361088,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,71163267910669183720347648,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r110,fg73r173,fg73r151,fg73r126,fg73r39,fg73r115,fg73r116,fg73r114,fg73r118,fg73r90,fg73r112,fg73r131,fg73r178,fg73r179,fg73r152,fg73r135,fg73r123,fg73r180],[25,87084539123235148880025088,21586224583300959610436608,5775822573827102579636600320,3509263564059845536349135360,360476735146794483944036825,1464612189152041325244249600,3214208144425312280335203840,75632025332797215078425600,468098931147364377312916480,356831693314216137108687360,424729618714085927449734950,39844758751786561003979550,276134004982835357112325850,6642969761109297516245457920,139275575651461936512466400,5973193799909329414784000000,-1673514073926178883824179660]⟩]
private theorem fg73k9:WidePrice73.allOkay73 17 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r110,fg73r177,fg73r151,fg73r126,fg73r39,fg73r115,fg73r116,fg73r114,fg73r118,fg73r90,fg73r112,fg73r131,fg73r178,fg73r179,fg73r152,fg73r135,fg73r123,fg73r180],[15,65313404342426361660018816,4243280837657060878259456,3443722409515452760561953920,1822533386285393087949399680,216286041088076690366422095,878767313491224795146549760,1939410454045591761811125440,45379215199678329047055360,302630493469227413607756160,203213448598125288655209280,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,4508289091404989403027425280,83565345390877161907479840,3583916279945597648870400000,-1047650713917324904734520340]⟩,⟨[fg73r110,fg73r140,fg73r141,fg73r73,fg73r142,fg73r143,fg73r115,fg73r116,fg73r144,fg73r145,fg73r38,fg73r146,fg73r131,fg73r181,fg73r179,fg73r135,fg73r113,fg73r182],[1,2703706987010313745348352,382456089090278005631862784,47613864503193712232585216,171685896080923085686784,165872694872120964505002496,14419069405871779357761473,58584487566081653009769984,238927751996373176591360000,6853403092844613318306048,255090507605480279146384896,47613864503193712232585216,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,347823098804697826263040000,119043358272981982593326508]⟩,⟨[fg73r110,fg73r140,fg73r141,fg73r143,fg73r142,fg73r38,fg73r115,fg73r116,fg73r145,fg73r113,fg73r73,fg73r146,fg73r131,fg73r181,fg73r179,fg73r144,fg73r135,fg73r182],[1,2703706987010313745348352,382456089090278005631862784,165872694872120964505002496,171685896080923085686784,255090507605480279146384896,14419069405871779357761473,58584487566081653009769984,6853403092844613318306048,347823098804697826263040000,47613864503193712232585216,47613864503193712232585216,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,238927751996373176591360000,5571023026058477460498656,119043358272981982593326508]⟩,⟨[fg73r110,fg73r151,fg73r152,fg73r126,fg73r114,fg73r118,fg73r115,fg73r116,fg73r153,fg73r90,fg73r112,fg73r131,fg73r181,fg73r179,fg73r39,fg73r135,fg73r123,fg73r182],[3,9557110079854927063654400,901657818280997880605485056,710515616683899339332397056,376996523418713958752221952,9075843039935665809411072,43257208217615338073284419,175753462698244959029309952,1045014469478821786560301056,38754963913036695501544960,51528257110029451341044992,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,125024194668181958169810944,16713069078175432381495968,716783255989119529774080000,427241490591552853146966788]⟩,⟨[fg73r110,fg73r154,fg73r113,fg73r38,fg73r158,fg73r115,fg73r116,fg73r141,fg73r152,fg73r159,fg73r130,fg73r131,fg73r181,fg73r179,fg73r73,fg73r135,fg73r123,fg73r182],[1,4778555039927463531827200,371715874004335143922176000,259283799243035121346512384,99592706540023189750984704,14419069405871779357761473,58584487566081653009769984,72193383287154722234468352,47785550399274635318272000,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,47270492711031866061211648,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩,⟨[fg73r110,fg73r164,fg73r114,fg73r126,fg73r113,fg73r115,fg73r116,fg73r39,fg73r118,fg73r90,fg73r112,fg73r131,fg73r181,fg73r179,fg73r152,fg73r135,fg73r123,fg73r182],[1,4778555039927463531827200,146620760356805782706967808,71678325598911952977408000,61624854097292783610468352,14419069405871779357761473,58584487566081653009769984,67656719857438033862967296,3025281013311888603137024,54828826405481158079635968,91791933951324624627331840,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,143356651197823905954816000,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩,⟨[fg73r110,fg73r172,fg73r159,fg73r61,fg73r155,fg73r115,fg73r116,fg73r113,fg73r126,fg73r38,fg73r130,fg73r131,fg73r181,fg73r179,fg73r73,fg73r135,fg73r123,fg73r182],[1,4778555039927463531827200,116181066140753315064012800,28429438629354006030637056,71678325598911952977408000,14419069405871779357761473,58584487566081653009769984,300552606093665960201828352,99592706540023189750984704,212528364220246024542361088,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,71163267910669183720347648,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩,⟨[fg73r110,fg73r173,fg73r151,fg73r126,fg73r39,fg73r115,fg73r116,fg73r114,fg73r118,fg73r90,fg73r112,fg73r131,fg73r181,fg73r179,fg73r152,fg73r135,fg73r123,fg73r182],[25,87084539123235148880025088,21586224583300959610436608,5775822573827102579636600320,3509263564059845536349135360,360476735146794483944036825,1464612189152041325244249600,3214208144425312280335203840,75632025332797215078425600,468098931147364377312916480,356831693314216137108687360,424729618714085927449734950,39844758751786561003979550,276134004982835357112325850,6642969761109297516245457920,139275575651461936512466400,5973193799909329414784000000,1673514073926178883824179660]⟩,⟨[fg73r110,fg73r177,fg73r151,fg73r126,fg73r39,fg73r115,fg73r116,fg73r114,fg73r118,fg73r90,fg73r112,fg73r131,fg73r181,fg73r179,fg73r152,fg73r135,fg73r123,fg73r182],[15,65313404342426361660018816,4243280837657060878259456,3443722409515452760561953920,1822533386285393087949399680,216286041088076690366422095,878767313491224795146549760,1939410454045591761811125440,45379215199678329047055360,302630493469227413607756160,203213448598125288655209280,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,4508289091404989403027425280,83565345390877161907479840,3583916279945597648870400000,1047650713917324904734520340]⟩,⟨[fg73r183,fg73r39,fg73r184,fg73r185,fg73r186,fg73r115,fg73r116,fg73r158,fg73r117,fg73r130,fg73r187,fg73r188,fg73r189,fg73r129,fg73r190,fg73r123,fg73r191],[1,261857984252226232690528768,238412694308130407334299648,395608649203972461581312000,157195954895842054247012352,14419069405871779357761473,58584487566081653009769984,255807422225602455484254720,9557110079854927063654400,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,232362132281506630128025600,5571023026058477460498656,238927751996373176591360000,305968283171249508766256238]⟩,⟨[fg73r183,fg73r192,fg73r193,fg73r185,fg73r39,fg73r158,fg73r115,fg73r116,fg73r184,fg73r117,fg73r129,fg73r130,fg73r187,fg73r188,fg73r194,fg73r190,fg73r123,fg73r191],[1,52398651631947351415670784,2054302708673423569424662,395608649203972461581312000,52263377724436827027845632,46212815697813049821571584,14419069405871779357761473,6185835934134301594099200,290811345940077758749970432,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,410765586435144211597597806]⟩,⟨[fg73r183,fg73r192,fg73r150,fg73r158,fg73r39,fg73r115,fg73r116,fg73r185,fg73r184,fg73r117,fg73r129,fg73r130,fg73r187,fg73r195,fg73r194,fg73r190,fg73r123,fg73r191],[1,52398651631947351415670784,2727068341540963751052884,46212815697813049821571584,52263377724436827027845632,14419069405871779357761473,6185835934134301594099200,395608649203972461581312000,290811345940077758749970432,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,410765586435144211597597806]⟩,⟨[fg73r183,fg73r117,fg73r192,fg73r196,fg73r185,fg73r197,fg73r198,fg73r116,fg73r199,fg73r39,fg73r129,fg73r130,fg73r120,fg73r200,fg73r194,fg73r190,fg73r123,fg73r201],[1,9557110079854927063654400,52398651631947351415670784,46212815697813049821571584,307448155000847279197494737,134373309900938232205388847,156438036039139526544581585,6185835934134301594099200,14419069405871779357761473,343074723664514585777816064,232362132281506630128025600,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,2054302708673423569424662]⟩,⟨[fg73r183,fg73r112,fg73r38,fg73r1,fg73r202,fg73r203,fg73r192,fg73r86,fg73r117,fg73r130,fg73r204,fg73r199,fg73r205,fg73r206,fg73r207,fg73r78,fg73r123,fg73r208],[1,395608649203972461581312000,140614265076259131375769088,11344165890848270943681024,156438036039139526544581585,-93889029897730847827130032,157195954895842054247012352,232362132281506630128025600,9557110079854927063654400,3025281013311888603137024,5571023026058477460498656,14419069405871779357761473,11045360199313414284493034,16989184748563437097989398,314391909791684108494024704,98611467329760401237242368,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r192,fg73r112,fg73r86,fg73r196,fg73r202,fg73r116,fg73r203,fg73r117,fg73r130,fg73r204,fg73r199,fg73r205,fg73r206,fg73r209,fg73r185,fg73r123,fg73r208],[1,52398651631947351415670784,290811345940077758749970432,232362132281506630128025600,278574947979319679949597184,156438036039139526544581585,6185835934134301594099200,10908273366163855004211536,9557110079854927063654400,3025281013311888603137024,5571023026058477460498656,14419069405871779357761473,11045360199313414284493034,16989184748563437097989398,575436855946021215905841664,383372251243214382780938752,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r210,fg73r211,fg73r143,fg73r202,fg73r116,fg73r185,fg73r196,fg73r117,fg73r212,fg73r207,fg73r204,fg73r199,fg73r205,fg73r206,fg73r203,fg73r123,fg73r208],[1,238412694308130407334299648,651416071429574917065566720,3025281013311888603137024,156438036039139526544581585,58584487566081653009769984,883778203711081547193592320,488169554507109085612280320,9557110079854927063654400,238412694308130407334299648,494220116533732862818554368,5571023026058477460498656,14419069405871779357761473,11045360199313414284493034,16989184748563437097989398,63306924998111206419882320,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r203,fg73r112,fg73r213,fg73r202,fg73r116,fg73r39,fg73r117,fg73r130,fg73r204,fg73r199,fg73r205,fg73r206,fg73r214,fg73r185,fg73r215,fg73r123,fg73r208],[1,63306924998111206419882320,6050562026623777206274048,488169554507109085612280320,156438036039139526544581585,58584487566081653009769984,169297078949089608659560448,9557110079854927063654400,3025281013311888603137024,5571023026058477460498656,14419069405871779357761473,11045360199313414284493034,16989184748563437097989398,157195954895842054247012352,157195954895842054247012352,232362132281506630128025600,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r216,fg73r196,fg73r39,fg73r202,fg73r116,fg73r192,fg73r117,fg73r129,fg73r130,fg73r204,fg73r199,fg73r205,fg73r206,fg73r203,fg73r185,fg73r123,fg73r208],[1,290811345940077758749970432,46212815697813049821571584,343074723664514585777816064,156438036039139526544581585,6185835934134301594099200,52398651631947351415670784,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,5571023026058477460498656,14419069405871779357761473,11045360199313414284493034,16989184748563437097989398,10908273366163855004211536,151010118961707752652913152,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r192,fg73r116,fg73r185,fg73r202,fg73r217,fg73r199,fg73r39,fg73r117,fg73r86,fg73r144,fg73r187,fg73r179,fg73r135,fg73r143,fg73r218,fg73r213,fg73r219],[1,52398651631947351415670784,6185835934134301594099200,104797303263894702831341568,156438036039139526544581585,290811345940077758749970432,14419069405871779357761473,296861907966701535956244480,9557110079854927063654400,238412694308130407334299648,238927751996373176591360000,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,241953033009685065194497024,5571023026058477460498656,278574947979319679949597184,2727068341540963751052884]⟩,⟨[fg73r183,fg73r185,fg73r220,fg73r39,fg73r192,fg73r86,fg73r202,fg73r116,fg73r213,fg73r199,fg73r117,fg73r130,fg73r120,fg73r148,fg73r149,fg73r190,fg73r123,fg73r221],[1,395608649203972461581312000,290811345940077758749970432,296861907966701535956244480,52398651631947351415670784,232362132281506630128025600,156438036039139526544581585,6185835934134301594099200,278574947979319679949597184,14419069405871779357761473,9557110079854927063654400,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,2727068341540963751052884]⟩]
private theorem fg73k10:WidePrice73.allOkay73 17 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r183,fg73r222,fg73r223,fg73r185,fg73r192,fg73r224,fg73r115,fg73r78,fg73r39,fg73r225,fg73r117,fg73r118,fg73r38,fg73r187,fg73r188,fg73r189,fg73r190,fg73r123,fg73r191],[15,239722075290314070316190208,2617302113460699828749733888,5934129738059586923719680000,1658413812299443547484973056,1425238641920047792078235648,216286041088076690366422095,779646498808218752338423296,1928414045051837734505421312,1192063471540652036671498240,143356651197823905954816000,45379215199678329047055360,503175403131789942427185664,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,83565345390877161907479840,3583916279945597648870400000,2671747645246230068964321906]⟩,⟨[fg73r183,fg73r192,fg73r222,fg73r185,fg73r38,fg73r39,fg73r115,fg73r78,fg73r225,fg73r223,fg73r117,fg73r118,fg73r90,fg73r187,fg73r188,fg73r194,fg73r190,fg73r123,fg73r191],[5,552804604099814515828324352,135134159426671761527861906,1978043246019862307906560000,642804681683945911501807104,642804681683945911501807104,72095347029358896788807365,259882166269406250779474432,872434037820233276249911296,872434037820233276249911296,47785550399274635318272000,15126405066559443015685120,1425238641920047792078235648,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,27855115130292387302493280,1194638759981865882956800000,890582548415410022988107302]⟩,⟨[fg73r183,fg73r192,fg73r150,fg73r185,fg73r38,fg73r39,fg73r115,fg73r78,fg73r225,fg73r223,fg73r117,fg73r118,fg73r90,fg73r187,fg73r195,fg73r194,fg73r190,fg73r123,fg73r191],[5,552804604099814515828324352,159041014677743698130249636,1978043246019862307906560000,642804681683945911501807104,642804681683945911501807104,72095347029358896788807365,259882166269406250779474432,872434037820233276249911296,872434037820233276249911296,47785550399274635318272000,15126405066559443015685120,1425238641920047792078235648,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,27855115130292387302493280,1194638759981865882956800000,890582548415410022988107302]⟩,⟨[fg73r183,fg73r226,fg73r227,fg73r196,fg73r185,fg73r197,fg73r198,fg73r116,fg73r225,fg73r199,fg73r39,fg73r129,fg73r130,fg73r187,fg73r200,fg73r194,fg73r190,fg73r123,fg73r182],[1,271881275854101179010865152,9557110079854927063654400,274921642385312309611563520,617226963559858671594120657,43746217949571172535100463,156438036039139526544581585,58584487566081653009769984,9557110079854927063654400,14419069405871779357761473,380310441140405809425863168,203690802041941848937062400,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,47367848684356953404568854]⟩,⟨[fg73r183,fg73r226,fg73r227,fg73r196,fg73r225,fg73r185,fg73r197,fg73r198,fg73r116,fg73r130,fg73r199,fg73r129,fg73r39,fg73r187,fg73r228,fg73r194,fg73r190,fg73r123,fg73r229],[1,271881275854101179010865152,9557110079854927063654400,274921642385312309611563520,9557110079854927063654400,617226963559858671594120657,43746217949571172535100463,156438036039139526544581585,58584487566081653009769984,3025281013311888603137024,14419069405871779357761473,203690802041941848937062400,380310441140405809425863168,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,42586477634142566084091308]⟩,⟨[fg73r183,fg73r226,fg73r227,fg73r196,fg73r225,fg73r185,fg73r197,fg73r198,fg73r116,fg73r129,fg73r199,fg73r39,fg73r130,fg73r187,fg73r195,fg73r194,fg73r190,fg73r123,fg73r230],[1,271881275854101179010865152,9557110079854927063654400,274921642385312309611563520,9557110079854927063654400,617226963559858671594120657,43746217949571172535100463,156438036039139526544581585,58584487566081653009769984,203690802041941848937062400,14419069405871779357761473,380310441140405809425863168,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,42586477634142566084091308]⟩,⟨[fg73r183,fg73r192,fg73r203,fg73r158,fg73r39,fg73r231,fg73r115,fg73r116,fg73r185,fg73r117,fg73r129,fg73r130,fg73r232,fg73r233,fg73r135,fg73r234,fg73r190,fg73r123,fg73r191],[1,52398651631947351415670784,10908273366163855004211536,46212815697813049821571584,52263377724436827027845632,145405672970038879374985216,14419069405871779357761473,6185835934134301594099200,395608649203972461581312000,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,128416488221475442276995818,1593790350071462440159182,11045360199313414284493034,16989184748563437097989398,5571023026058477460498656,238927751996373176591360000,410765586435144211597597806]⟩,⟨[fg73r183,fg73r192,fg73r203,fg73r158,fg73r39,fg73r115,fg73r116,fg73r185,fg73r117,fg73r129,fg73r130,fg73r235,fg73r236,fg73r191,fg73r124,fg73r231,fg73r218,fg73r123,fg73r237],[1,52398651631947351415670784,10908273366163855004211536,46212815697813049821571584,52263377724436827027845632,14419069405871779357761473,6185835934134301594099200,395608649203972461581312000,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,1593790350071462440159182,145405672970038879374985216,410765586435144211597597806,11045360199313414284493034,145405672970038879374985216,5571023026058477460498656,238927751996373176591360000,16989184748563437097989398]⟩,⟨[fg73r183,fg73r192,fg73r203,fg73r158,fg73r39,fg73r238,fg73r115,fg73r116,fg73r185,fg73r117,fg73r129,fg73r130,fg73r191,fg73r231,fg73r124,fg73r234,fg73r218,fg73r123,fg73r208],[1,52398651631947351415670784,10908273366163855004211536,46212815697813049821571584,52263377724436827027845632,128416488221475442276995818,14419069405871779357761473,6185835934134301594099200,395608649203972461581312000,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,410765586435144211597597806,145405672970038879374985216,11045360199313414284493034,16989184748563437097989398,5571023026058477460498656,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r192,fg73r203,fg73r39,fg73r213,fg73r231,fg73r202,fg73r116,fg73r185,fg73r117,fg73r130,fg73r204,fg73r199,fg73r205,fg73r206,fg73r239,fg73r210,fg73r123,fg73r208],[1,52398651631947351415670784,10908273366163855004211536,6050562026623777206274048,278574947979319679949597184,145405672970038879374985216,156438036039139526544581585,6185835934134301594099200,395608649203972461581312000,9557110079854927063654400,3025281013311888603137024,5571023026058477460498656,14419069405871779357761473,11045360199313414284493034,16989184748563437097989398,145405672970038879374985216,232362132281506630128025600,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r192,fg73r203,fg73r158,fg73r231,fg73r202,fg73r116,fg73r39,fg73r185,fg73r117,fg73r129,fg73r130,fg73r204,fg73r199,fg73r205,fg73r206,fg73r239,fg73r123,fg73r208],[1,52398651631947351415670784,10908273366163855004211536,46212815697813049821571584,145405672970038879374985216,156438036039139526544581585,6185835934134301594099200,52263377724436827027845632,395608649203972461581312000,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,5571023026058477460498656,14419069405871779357761473,11045360199313414284493034,16989184748563437097989398,145405672970038879374985216,238927751996373176591360000,1593790350071462440159182]⟩,⟨[fg73r183,fg73r240,fg73r38,fg73r130,fg73r225,fg73r241,fg73r185,fg73r115,fg73r78,fg73r192,fg73r191,fg73r242,fg73r117,fg73r120,fg73r243,fg73r194,fg73r218,fg73r123,fg73r180],[21,472922592998671056395815424,1418767778996013169187446272,63530901279549660665877504,1626534925970546410896179200,2132272551474167560632611328,6175509081809254132574940672,302800457523307366512990933,3412946687005142236464730112,378675822944521828404677120,3929615740544190519108376838,-3758807477444713971528790528,200699311676953468336742400,356772879719832179057777358,33469597351500711243342822,231952564185581699974353714,116991483547228026670471776,5017482791923836708418560000,762556780246257743426211556]⟩,⟨[fg73r183,fg73r117,fg73r209,fg73r244,fg73r158,fg73r241,fg73r202,fg73r245,fg73r219,fg73r86,fg73r199,fg73r242,fg73r130,fg73r187,fg73r179,fg73r135,fg73r218,fg73r123,fg73r185],[1,9557110079854927063654400,714075303039460365370556416,98611467329760401237242368,371000579374945779592740352,29292243783040826504884992,97853548473057873534811601,209120450525089580829414656,15826731249527801604970580,232362132281506630128025600,14419069405871779357761473,-29292243783040826504884992,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,366316405420931635076427008]⟩,⟨[fg73r183,fg73r117,fg73r39,fg73r86,fg73r217,fg73r202,fg73r116,fg73r61,fg73r213,fg73r219,fg73r242,fg73r130,fg73r187,fg73r179,fg73r135,fg73r246,fg73r218,fg73r123,fg73r199],[1,9557110079854927063654400,401659211230596238787586048,232362132281506630128025600,552804604099814515828324352,470829945830823635038606289,58584487566081653009769984,157195954895842054247012352,488169554507109085612280320,-23472257474432711956782508,157195954895842054247012352,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,157195954895842054247012352,5571023026058477460498656,238927751996373176591360000,14419069405871779357761473]⟩,⟨[fg73r183,fg73r39,fg73r185,fg73r192,fg73r219,fg73r115,fg73r78,fg73r242,fg73r191,fg73r117,fg73r86,fg73r130,fg73r187,fg73r179,fg73r135,fg73r213,fg73r218,fg73r123,fg73r247],[5,642804681683945911501807104,1978043246019862307906560000,552804604099814515828324352,159041014677743698130249636,72095347029358896788807365,259882166269406250779474432,-872434037820233276249911296,890582548415410022988107302,47785550399274635318272000,1161810661407533150640128000,15126405066559443015685120,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,229629356136287364748104192,27855115130292387302493280,1194638759981865882956800000,872434037820233276249911296]⟩,⟨[fg73r183,fg73r199,fg73r248,fg73r39,fg73r129,fg73r117,fg73r185,fg73r202,fg73r116,fg73r219,fg73r242,fg73r130,fg73r187,fg73r179,fg73r135,fg73r249,fg73r218,fg73r123,fg73r196],[1,14419069405871779357761473,552804604099814515828324352,657466633456198694271840768,232362132281506630128025600,9557110079854927063654400,651416071429574917065566720,470829945830823635038606289,58584487566081653009769984,-23472257474432711956782508,157195954895842054247012352,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,157195954895842054247012352,5571023026058477460498656,238927751996373176591360000,255807422225602455484254720]⟩,⟨[fg73r183,fg73r185,fg73r242,fg73r192,fg73r250,fg73r39,fg73r115,fg73r117,fg73r191,fg73r129,fg73r143,fg73r38,fg73r187,fg73r179,fg73r135,fg73r78,fg73r218,fg73r123,fg73r219],[5,1978043246019862307906560000,-872434037820233276249911296,552804604099814515828324352,872434037820233276249911296,642804681683945911501807104,72095347029358896788807365,47785550399274635318272000,890582548415410022988107302,1192063471540652036671498240,15126405066559443015685120,962434115404364671923394048,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,259882166269406250779474432,27855115130292387302493280,1194638759981865882956800000,159041014677743698130249636]⟩,⟨[fg73r183,fg73r242,fg73r227,fg73r251,fg73r129,fg73r225,fg73r202,fg73r116,fg73r39,fg73r196,fg73r199,fg73r130,fg73r120,fg73r148,fg73r149,fg73r249,fg73r190,fg73r123,fg73r221],[1,271881275854101179010865152,9557110079854927063654400,743946805696913057101412352,79230365760717029478775552,51043922173596533549750016,700200587747341884566311889,58584487566081653009769984,463284065327889022398054400,357895266572795522583754752,14419069405871779357761473,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,313368087947842785496960768,5571023026058477460498656,238927751996373176591360000,-42586477634142566084091308]⟩,⟨[fg73r183,fg73r185,fg73r242,fg73r129,fg73r192,fg73r250,fg73r115,fg73r117,fg73r191,fg73r39,fg73r143,fg73r38,fg73r120,fg73r148,fg73r149,fg73r78,fg73r190,fg73r123,fg73r221],[5,1978043246019862307906560000,-872434037820233276249911296,1192063471540652036671498240,552804604099814515828324352,872434037820233276249911296,72095347029358896788807365,47785550399274635318272000,890582548415410022988107302,642804681683945911501807104,15126405066559443015685120,962434115404364671923394048,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,259882166269406250779474432,27855115130292387302493280,1194638759981865882956800000,159041014677743698130249636]⟩,⟨[fg73r183,fg73r241,fg73r38,fg73r185,fg73r158,fg73r242,fg73r115,fg73r78,fg73r117,fg73r191,fg73r252,fg73r225,fg73r130,fg73r187,fg73r125,fg73r124,fg73r253,fg73r123,fg73r254],[3,351974998484516396434531328,202922360246276869375367168,936312129250539422997088256,27168897548031910346057216,-584337130766023026562556928,43257208217615338073284419,528196534270787833839752704,28671330239564781190963200,656102945197012135418084682,101461180123138434687683584,232362132281506630128025600,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000,105570726818960062346918140]⟩,⟨[fg73r183,fg73r191,fg73r242,fg73r255,fg73r185,fg73r225,fg73r241,fg73r115,fg73r39,fg73r78,fg73r117,fg73r86,fg73r130,fg73r187,fg73r125,fg73r124,fg73r253,fg73r123,fg73r254],[3,480349482498767176388774730,-496460399416900547047901952,45000038792065697836741376,819143154118376116977548288,173777644715424977118255616,322682754701475569929646336,43257208217615338073284419,90000077584131395673482752,469612046704706180829982720,28671330239564781190963200,175753462698244959029309952,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000,90924604927439649094475644]⟩,⟨[fg73r183,fg73r129,fg73r192,fg73r117,fg73r39,fg73r250,fg73r242,fg73r115,fg73r191,fg73r185,fg73r143,fg73r38,fg73r187,fg73r125,fg73r124,fg73r78,fg73r253,fg73r123,fg73r254],[5,1192063471540652036671498240,552804604099814515828324352,47785550399274635318272000,642804681683945911501807104,872434037820233276249911296,-872434037820233276249911296,72095347029358896788807365,890582548415410022988107302,1978043246019862307906560000,15126405066559443015685120,962434115404364671923394048,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,259882166269406250779474432,27855115130292387302493280,1194638759981865882956800000,159041014677743698130249636]⟩,⟨[fg73r183,fg73r256,fg73r199,fg73r242,fg73r185,fg73r144,fg73r202,fg73r116,fg73r257,fg73r258,fg73r259,fg73r143,fg73r120,fg73r228,fg73r260,fg73r129,fg73r218,fg73r225,fg73r261],[3,9684977779480627206708944,43257208217615338073284419,1898965946357147582831460864,435662356723572593375921920,716783255989119529774080000,1836018242069630203643874163,175753462698244959029309952,607806939690520885413198080,18986352460084153984254256,292901732704265451367368192,475584089158067289925713056,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,225090208792026472004418816,16713069078175432381495968,67811523912238979362949376,-357130074818945947779979524]⟩,⟨[fg73r183,fg73r262,fg73r38,fg73r263,fg73r185,fg73r242,fg73r202,fg73r116,fg73r199,fg73r196,fg73r159,fg73r130,fg73r120,fg73r228,fg73r260,fg73r264,fg73r218,fg73r123,fg73r261],[5,317010671756051434457805824,8865304385065633625228512768,5148149963580376652484618240,18432345367201418013681092608,8318256681140890997062676480,17418703542477479626848260885,292922437830408265048849920,72095347029358896788807365,11306152157601179053289914368,580905330703766575320064000,596031735770326018335749120,84945923742817185489946990,7968951750357312200795910,55226800996567071422465170,586235793112828233597339648,27855115130292387302493280,1194638759981865882956800000,-3287468004932677904361970780]⟩,⟨[fg73r183,fg73r265,fg73r257,fg73r259,fg73r158,fg73r185,fg73r202,fg73r116,fg73r199,fg73r266,fg73r242,fg73r225,fg73r130,fg73r120,fg73r228,fg73r260,fg73r218,fg73r123,fg73r261],[3,731118894517064703215119872,394851691041573178112444928,250513818361377961746847744,230091257794308779721424384,791974256570344206631491072,794293225637551675602583411,175753462698244959029309952,43257208217615338073284419,28671330239564781190963200,952192940843212904209309184,232362132281506630128025600,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000,-253196496052564311674127492]⟩,⟨[fg73r183,fg73r262,fg73r213,fg73r267,fg73r268,fg73r224,fg73r242,fg73r202,fg73r116,fg73r199,fg73r185,fg73r159,fg73r130,fg73r120,fg73r228,fg73r260,fg73r218,fg73r123,fg73r261],[1,4778555039927463531827200,387689604730287700386858496,100479949776821385225421824,221253478183224450712573440,121660771643201260961588736,26604728532894759582105088,209647493104929045708791761,58584487566081653009769984,14419069405871779357761473,194648749650329691130468352,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,5571023026058477460498656,238927751996373176591360000,-15944438327901234596911148]⟩,⟨[fg73r183,fg73r262,fg73r269,fg73r199,fg73r242,fg73r259,fg73r158,fg73r202,fg73r116,fg73r185,fg73r129,fg73r130,fg73r120,fg73r228,fg73r260,fg73r249,fg73r218,fg73r123,fg73r261],[1,4778555039927463531827200,-783144021048943202567255552,14419069405871779357761473,100355887927302909819629568,247982268565637685700470784,47022369011994915249627136,357149811893745346183840721,58584487566081653009769984,395608649203972461581312000,232362132281506630128025600,3025281013311888603137024,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,52570337528028274501357568,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r183,fg73r270,fg73r199,fg73r224,fg73r257,fg73r202,fg73r116,fg73r185,fg73r271,fg73r213,fg73r159,fg73r130,fg73r120,fg73r228,fg73r260,fg73r242,fg73r218,fg73r123,fg73r261],[1,4778555039927463531827200,14419069405871779357761473,23635246355515933030605824,171776684682093478168507392,357149811893745346183840721,58584487566081653009769984,599816095462286208858278400,61613976447769561390795264,645354631753427917639619584,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,443909257291489866156644352,5571023026058477460498656,238927751996373176591360000,-71257807873707347275054508]⟩,⟨[fg73r183,fg73r272,fg73r38,fg73r199,fg73r242,fg73r257,fg73r273,fg73r202,fg73r116,fg73r185,fg73r159,fg73r130,fg73r120,fg73r228,fg73r260,fg73r196,fg73r218,fg73r123,fg73r261],[3,28671330239564781190963200,838172226738820380241175040,43257208217615338073284419,2620392459590156444292096000,968520196307025316143515648,428524780528743410093266944,1836018242069630203643874163,175753462698244959029309952,945608651453705047946641408,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,2302680890260147637078016000,16713069078175432381495968,716783255989119529774080000,-357130074818945947779979524]⟩,⟨[fg73r183,fg73r272,fg73r185,fg73r38,fg73r273,fg73r242,fg73r202,fg73r116,fg73r199,fg73r257,fg73r159,fg73r130,fg73r120,fg73r228,fg73r260,fg73r196,fg73r218,fg73r123,fg73r261],[3,28671330239564781190963200,945608651453705047946641408,838172226738820380241175040,428524780528743410093266944,2620392459590156444292096000,1836018242069630203643874163,175753462698244959029309952,43257208217615338073284419,968520196307025316143515648,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,2302680890260147637078016000,16713069078175432381495968,716783255989119529774080000,-357130074818945947779979524]⟩,⟨[fg73r183,fg73r256,fg73r199,fg73r242,fg73r185,fg73r144,fg73r202,fg73r116,fg73r257,fg73r258,fg73r259,fg73r143,fg73r187,fg73r274,fg73r194,fg73r129,fg73r190,fg73r225,fg73r230],[3,9684977779480627206708944,43257208217615338073284419,1898965946357147582831460864,435662356723572593375921920,716783255989119529774080000,1836018242069630203643874163,175753462698244959029309952,607806939690520885413198080,18986352460084153984254256,292901732704265451367368192,475584089158067289925713056,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,225090208792026472004418816,16713069078175432381495968,67811523912238979362949376,357130074818945947779979524]⟩,⟨[fg73r183,fg73r262,fg73r242,fg73r263,fg73r185,fg73r267,fg73r202,fg73r116,fg73r199,fg73r38,fg73r159,fg73r130,fg73r187,fg73r274,fg73r194,fg73r259,fg73r190,fg73r123,fg73r230],[1,4778555039927463531827200,100355887927302909819629568,49796353270011594875492352,439857033957950697205073920,2773984258016679625865216,357149811893745346183840721,58584487566081653009769984,14419069405871779357761473,296252153901345238810037760,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,195411931037609411199113216,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩]
private theorem fg73k11:WidePrice73.allOkay73 18 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r183,fg73r270,fg73r199,fg73r224,fg73r257,fg73r202,fg73r116,fg73r185,fg73r271,fg73r213,fg73r159,fg73r130,fg73r187,fg73r274,fg73r194,fg73r242,fg73r190,fg73r123,fg73r230],[1,4778555039927463531827200,14419069405871779357761473,23635246355515933030605824,171776684682093478168507392,357149811893745346183840721,58584487566081653009769984,599816095462286208858278400,61613976447769561390795264,645354631753427917639619584,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,443909257291489866156644352,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩,⟨[fg73r183,fg73r272,fg73r38,fg73r185,fg73r242,fg73r257,fg73r202,fg73r116,fg73r273,fg73r199,fg73r159,fg73r130,fg73r187,fg73r274,fg73r194,fg73r196,fg73r190,fg73r123,fg73r230],[3,28671330239564781190963200,838172226738820380241175040,945608651453705047946641408,2620392459590156444292096000,968520196307025316143515648,1836018242069630203643874163,175753462698244959029309952,428524780528743410093266944,43257208217615338073284419,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,2302680890260147637078016000,16713069078175432381495968,716783255989119529774080000,357130074818945947779979524]⟩,⟨[fg73r183,fg73r272,fg73r38,fg73r199,fg73r273,fg73r185,fg73r202,fg73r116,fg73r242,fg73r257,fg73r159,fg73r130,fg73r187,fg73r274,fg73r194,fg73r196,fg73r190,fg73r123,fg73r230],[3,28671330239564781190963200,838172226738820380241175040,43257208217615338073284419,428524780528743410093266944,945608651453705047946641408,1836018242069630203643874163,175753462698244959029309952,2620392459590156444292096000,968520196307025316143515648,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,2302680890260147637078016000,16713069078175432381495968,716783255989119529774080000,357130074818945947779979524]⟩,⟨[fg73r183,fg73r256,fg73r199,fg73r143,fg73r185,fg73r242,fg73r202,fg73r116,fg73r144,fg73r258,fg73r259,fg73r257,fg73r187,fg73r195,fg73r194,fg73r129,fg73r190,fg73r225,fg73r275],[3,9684977779480627206708944,43257208217615338073284419,475584089158067289925713056,435662356723572593375921920,1898965946357147582831460864,1836018242069630203643874163,175753462698244959029309952,716783255989119529774080000,18986352460084153984254256,292901732704265451367368192,607806939690520885413198080,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,225090208792026472004418816,16713069078175432381495968,67811523912238979362949376,357130074818945947779979524]⟩,⟨[fg73r183,fg73r262,fg73r242,fg73r259,fg73r263,fg73r185,fg73r267,fg73r202,fg73r116,fg73r199,fg73r38,fg73r225,fg73r130,fg73r187,fg73r195,fg73r194,fg73r190,fg73r123,fg73r275],[3,14335665119782390595481600,301067663781908729458888704,353873660831321603469314048,265570125950788099690489856,1203390035733098776551208960,124503018914803353941608448,1071449435681236038551522163,175753462698244959029309952,43257208217615338073284419,307851131000269141110049280,232362132281506630128025600,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000,213773423621122041825163524]⟩,⟨[fg73r183,fg73r270,fg73r185,fg73r199,fg73r224,fg73r202,fg73r116,fg73r257,fg73r271,fg73r213,fg73r159,fg73r130,fg73r187,fg73r195,fg73r194,fg73r242,fg73r190,fg73r123,fg73r275],[1,4778555039927463531827200,599816095462286208858278400,14419069405871779357761473,23635246355515933030605824,357149811893745346183840721,58584487566081653009769984,171776684682093478168507392,61613976447769561390795264,645354631753427917639619584,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,443909257291489866156644352,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩,⟨[fg73r183,fg73r272,fg73r257,fg73r185,fg73r242,fg73r273,fg73r202,fg73r116,fg73r38,fg73r199,fg73r159,fg73r130,fg73r187,fg73r195,fg73r194,fg73r196,fg73r190,fg73r123,fg73r275],[3,28671330239564781190963200,968520196307025316143515648,945608651453705047946641408,2620392459590156444292096000,428524780528743410093266944,1836018242069630203643874163,175753462698244959029309952,838172226738820380241175040,43257208217615338073284419,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,2302680890260147637078016000,16713069078175432381495968,716783255989119529774080000,357130074818945947779979524]⟩,⟨[fg73r183,fg73r272,fg73r38,fg73r199,fg73r273,fg73r185,fg73r202,fg73r116,fg73r242,fg73r257,fg73r159,fg73r130,fg73r187,fg73r195,fg73r194,fg73r196,fg73r190,fg73r123,fg73r275],[3,28671330239564781190963200,838172226738820380241175040,43257208217615338073284419,428524780528743410093266944,945608651453705047946641408,1836018242069630203643874163,175753462698244959029309952,2620392459590156444292096000,968520196307025316143515648,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,2302680890260147637078016000,16713069078175432381495968,716783255989119529774080000,357130074818945947779979524]⟩,⟨[fg73r183,fg73r225,fg73r242,fg73r241,fg73r276,fg73r130,fg73r277,fg73r78,fg73r185,fg73r192,fg73r117,fg73r39,fg73r38,fg73r187,fg73r148,fg73r149,fg73r218,fg73r123,fg73r278],[15,1161810661407533150640128000,-2617302113460699828749733888,1455491452053166678109605888,-216286041088076690366422095,45379215199678329047055360,477123044033231094390748908,2235137950861385430448029184,4478638286006420245610074112,202922360246276869375367168,143356651197823905954816000,472922592998671056395815424,472922592998671056395815424,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,83565345390877161907479840,3583916279945597648870400000,-2888033686334306759330744001]⟩,⟨[fg73r183,fg73r192,fg73r39,fg73r225,fg73r276,fg73r242,fg73r241,fg73r78,fg73r117,fg73r278,fg73r185,fg73r38,fg73r130,fg73r120,fg73r148,fg73r149,fg73r218,fg73r123,fg73r279],[15,202922360246276869375367168,472922592998671056395815424,1161810661407533150640128000,-216286041088076690366422095,-2617302113460699828749733888,1455491452053166678109605888,2235137950861385430448029184,143356651197823905954816000,-2888033686334306759330744001,4478638286006420245610074112,472922592998671056395815424,45379215199678329047055360,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,83565345390877161907479840,3583916279945597648870400000,477123044033231094390748908]⟩,⟨[fg73r183,fg73r256,fg73r276,fg73r158,fg73r143,fg73r38,fg73r257,fg73r259,fg73r116,fg73r185,fg73r278,fg73r144,fg73r225,fg73r187,fg73r148,fg73r149,fg73r218,fg73r242,fg73r280],[3,28671330239564781190963200,-43257208217615338073284419,986374987681381548579010560,209775154716889134146153472,236074291707959975230947840,682837009287863042748004352,142841593509581136697755648,175753462698244959029309952,360632287126230436041115648,1836018242069630203643874163,716783255989119529774080000,142841593509581136697755648,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,2049026085551831897501073408,357130074818945947779979524]⟩,⟨[fg73r183,fg73r262,fg73r267,fg73r276,fg73r185,fg73r242,fg73r263,fg73r116,fg73r278,fg73r38,fg73r159,fg73r130,fg73r187,fg73r148,fg73r149,fg73r259,fg73r218,fg73r123,fg73r280],[1,4778555039927463531827200,2773984258016679625865216,-14419069405871779357761473,439857033957950697205073920,100355887927302909819629568,49796353270011594875492352,58584487566081653009769984,357149811893745346183840721,296252153901345238810037760,116181066140753315064012800,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,195411931037609411199113216,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩,⟨[fg73r183,fg73r270,fg73r276,fg73r278,fg73r281,fg73r259,fg73r158,fg73r116,fg73r185,fg73r159,fg73r257,fg73r130,fg73r187,fg73r148,fg73r149,fg73r242,fg73r218,fg73r123,fg73r280],[1,4778555039927463531827200,-14419069405871779357761473,357149811893745346183840721,73766494480376925563248256,121036987191408791624459904,99592706540023189750984704,58584487566081653009769984,438609412474493457716498432,116181066140753315064012800,608449365823694011405056,119206347154065203667149824,16989184748563437097989398,1593790350071462440159182,11045360199313414284493034,-45960202301803553284056832,5571023026058477460498656,238927751996373176591360000,71257807873707347275054508]⟩,⟨[fg73r183,fg73r272,fg73r257,fg73r38,fg73r242,fg73r273,fg73r278,fg73r116,fg73r276,fg73r196,fg73r185,fg73r159,fg73r130,fg73r187,fg73r148,fg73r149,fg73r218,fg73r123,fg73r280],[3,28671330239564781190963200,968520196307025316143515648,838172226738820380241175040,2620392459590156444292096000,428524780528743410093266944,1836018242069630203643874163,175753462698244959029309952,-43257208217615338073284419,2302680890260147637078016000,945608651453705047946641408,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000,357130074818945947779979524]⟩,⟨[fg73r183,fg73r272,fg73r276,fg73r185,fg73r273,fg73r196,fg73r242,fg73r278,fg73r116,fg73r38,fg73r257,fg73r159,fg73r130,fg73r187,fg73r148,fg73r149,fg73r218,fg73r123,fg73r280],[3,28671330239564781190963200,-43257208217615338073284419,945608651453705047946641408,428524780528743410093266944,2302680890260147637078016000,2620392459590156444292096000,1836018242069630203643874163,175753462698244959029309952,838172226738820380241175040,968520196307025316143515648,348543198422259945192038400,357619041462195611001449472,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000,357130074818945947779979524]⟩,⟨[fg73r183,fg73r225,fg73r282,fg73r241,fg73r283,fg73r130,fg73r242,fg73r78,fg73r185,fg73r192,fg73r117,fg73r39,fg73r38,fg73r187,fg73r148,fg73r149,fg73r218,fg73r123,fg73r284],[15,1161810661407533150640128000,72095347029358896788807365,1455491452053166678109605888,477123044033231094390748908,45379215199678329047055360,-2617302113460699828749733888,2235137950861385430448029184,4478638286006420245610074112,202922360246276869375367168,143356651197823905954816000,472922592998671056395815424,472922592998671056395815424,254837771228451556469840970,23906855251071936602387730,165680402989701214267395510,83565345390877161907479840,3583916279945597648870400000,-2815938339304947862541936636]⟩,⟨[fg73r183,fg73r117,fg73r282,fg73r39,fg73r225,fg73r241,fg73r242,fg73r257,fg73r78,fg73r185,fg73r284,fg73r192,fg73r130,fg73r120,fg73r148,fg73r149,fg73r218,fg73r123,fg73r285],[9,86013990718694343572889600,43257208217615338073284419,354691944749003292296861568,697086396844519890384076800,837825676756999677636077376,-1357566101227017921871723392,59115324124833882049476928,1234675187092130270579759040,2663536841953918594546253696,-1500393966383500294966835812,86284221672865792395534144,27227529119806997428233216,152902662737070933881904582,14344113150643161961432638,99408241793820728560437306,50139207234526297144487904,2150349767967358589322240000,250804631945038327404763188]⟩,⟨[fg73r183,fg73r286,fg73r284,fg73r38,fg73r257,fg73r185,fg73r130,fg73r227,fg73r116,fg73r225,fg73r199,fg73r259,fg73r242,fg73r158,fg73r187,fg73r148,fg73r149,fg73r218,fg73r123],[3,127759432902427698252273924,612708151848199539496110963,243706333628137857277628928,275387823907332328868245504,882766793465020274684727296,9075843039935665809411072,28671330239564781190963200,175753462698244959029309952,232362132281506630128025600,43257208217615338073284419,193171157882248399364921344,622472669680055137667674112,703168233338964886526758912,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000]⟩,⟨[fg73r183,fg73r225,fg73r242,fg73r241,fg73r259,fg73r287,fg73r257,fg73r78,fg73r185,fg73r192,fg73r117,fg73r39,fg73r130,fg73r187,fg73r148,fg73r149,fg73r218,fg73r123,fg73r288],[3,232362132281506630128025600,-118115857815621537417556880,112072137622307674275517000,167203087963358884936508792,43257208217615338073284419,75439470696064255661995240,77152219770658986986902096,999314339293545454806423760,28761407224288597465178048,28671330239564781190963200,452636824176385533971971440,9075843039935665809411072,50967554245690311293968194,4781371050214387320477546,33136080597940242853479102,16713069078175432381495968,716783255989119529774080000,25418282080466179776065546]⟩]
private theorem fg73k12:WidePrice73.allOkay73 18 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r183,fg73r203,fg73r39,fg73r192,fg73r224,fg73r289,fg73r115,fg73r78,fg73r185,fg73r225,fg73r117,fg73r118,fg73r38,fg73r290,fg73r233,fg73r135,fg73r291,fg73r190,fg73r123,fg73r191],[15,1908492176132924377562995632,1928414045051837734505421312,1658413812299443547484973056,1425238641920047792078235648,654325528365174957187433472,216286041088076690366422095,779646498808218752338423296,5934129738059586923719680000,1192063471540652036671498240,143356651197823905954816000,45379215199678329047055360,503175403131789942427185664,399487757136723400717592502,23906855251071936602387730,165680402989701214267395510,254837771228451556469840970,83565345390877161907479840,3583916279945597648870400000,2671747645246230068964321906]⟩,⟨[fg73r183,fg73r203,fg73r39,fg73r192,fg73r224,fg73r115,fg73r78,fg73r185,fg73r225,fg73r117,fg73r118,fg73r38,fg73r235,fg73r292,fg73r191,fg73r124,fg73r289,fg73r218,fg73r123,fg73r237],[15,1908492176132924377562995632,1928414045051837734505421312,1658413812299443547484973056,1425238641920047792078235648,216286041088076690366422095,779646498808218752338423296,5934129738059586923719680000,1192063471540652036671498240,143356651197823905954816000,45379215199678329047055360,503175403131789942427185664,23906855251071936602387730,654325528365174957187433472,2671747645246230068964321906,165680402989701214267395510,654325528365174957187433472,83565345390877161907479840,3583916279945597648870400000,254837771228451556469840970]⟩,⟨[fg73r183,fg73r203,fg73r39,fg73r192,fg73r224,fg73r293,fg73r115,fg73r78,fg73r185,fg73r225,fg73r117,fg73r118,fg73r38,fg73r191,fg73r289,fg73r124,fg73r291,fg73r218,fg73r123,fg73r208],[15,1908492176132924377562995632,1928414045051837734505421312,1658413812299443547484973056,1425238641920047792078235648,399487757136723400717592502,216286041088076690366422095,779646498808218752338423296,5934129738059586923719680000,1192063471540652036671498240,143356651197823905954816000,45379215199678329047055360,503175403131789942427185664,2671747645246230068964321906,654325528365174957187433472,165680402989701214267395510,254837771228451556469840970,83565345390877161907479840,3583916279945597648870400000,23906855251071936602387730]⟩,⟨[fg73r183,fg73r203,fg73r39,fg73r192,fg73r294,fg73r289,fg73r202,fg73r78,fg73r185,fg73r225,fg73r117,fg73r215,fg73r130,fg73r204,fg73r199,fg73r205,fg73r291,fg73r112,fg73r123,fg73r208],[3,168638298086999061796549792,619797268823510112618699792,225152693890095802638969944,180013835489091400552544204,50967554245690311293968194,61573674151896089281999203,49399231191850843609659992,834189440252044251006356868,203870216982761245175872776,28671330239564781190963200,85475745896236154856458472,9075843039935665809411072,16713069078175432381495968,43257208217615338073284419,33136080597940242853479102,50967554245690311293968194,267160761463636978881120660,716783255989119529774080000,4781371050214387320477546]⟩]
private theorem fg73k13:WidePrice73.allOkay73 19 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r183,fg73r192,fg73r203,fg73r158,fg73r39,fg73r231,fg73r185,fg73r116,fg73r199,fg73r117,fg73r129,fg73r130,fg73r295,fg73r239,fg73r296,fg73r234,fg73r297,fg73r298,fg73r299,fg73r123,fg73r300],[1,52398651631947351415670784,10908273366163855004211536,46212815697813049821571584,52263377724436827027845632,118533581521197663485521602,395608649203972461581312000,6185835934134301594099200,14419069405871779357761473,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,11045360199313414284493034,101544396772634226387532204,1593790350071462440159182,16989184748563437097989398,4781371050214387320477546,5571023026058477460498656,22090720398626828568986068,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r192,fg73r301,fg73r39,fg73r213,fg73r203,fg73r116,fg73r185,fg73r117,fg73r130,fg73r276,fg73r302,fg73r239,fg73r303,fg73r299,fg73r210,fg73r304,fg73r231,fg73r123,fg73r300],[1,52398651631947351415670784,16989184748563437097989398,6050562026623777206274048,278574947979319679949597184,10908273366163855004211536,6185835934134301594099200,395608649203972461581312000,9557110079854927063654400,3025281013311888603137024,-14419069405871779357761473,11045360199313414284493034,118533581521197663485521602,1593790350071462440159182,4781371050214387320477546,232362132281506630128025600,5571023026058477460498656,140624301919824492054507670,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r192,fg73r301,fg73r39,fg73r213,fg73r305,fg73r203,fg73r116,fg73r185,fg73r117,fg73r130,fg73r276,fg73r306,fg73r303,fg73r299,fg73r210,fg73r304,fg73r302,fg73r123,fg73r300],[1,52398651631947351415670784,16989184748563437097989398,6050562026623777206274048,278574947979319679949597184,22090720398626828568986068,10908273366163855004211536,6185835934134301594099200,395608649203972461581312000,9557110079854927063654400,3025281013311888603137024,-14419069405871779357761473,140624301919824492054507670,1593790350071462440159182,145405672970038879374985216,232362132281506630128025600,5571023026058477460498656,11045360199313414284493034,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r301,fg73r112,fg73r207,fg73r38,fg73r305,fg73r203,fg73r192,fg73r86,fg73r117,fg73r78,fg73r130,fg73r276,fg73r302,fg73r303,fg73r1,fg73r304,fg73r307,fg73r123,fg73r300],[1,16989184748563437097989398,395608649203972461581312000,314391909791684108494024704,140614265076259131375769088,22090720398626828568986068,-93889029897730847827130032,157195954895842054247012352,232362132281506630128025600,9557110079854927063654400,98611467329760401237242368,3025281013311888603137024,-14419069405871779357761473,11045360199313414284493034,1593790350071462440159182,11344165890848270943681024,5571023026058477460498656,4781371050214387320477546,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r192,fg73r301,fg73r112,fg73r86,fg73r305,fg73r209,fg73r116,fg73r185,fg73r203,fg73r117,fg73r130,fg73r276,fg73r302,fg73r303,fg73r196,fg73r304,fg73r307,fg73r123,fg73r300],[1,52398651631947351415670784,16989184748563437097989398,290811345940077758749970432,232362132281506630128025600,22090720398626828568986068,575436855946021215905841664,6185835934134301594099200,383372251243214382780938752,10908273366163855004211536,9557110079854927063654400,3025281013311888603137024,-14419069405871779357761473,11045360199313414284493034,1593790350071462440159182,278574947979319679949597184,5571023026058477460498656,4781371050214387320477546,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r210,fg73r301,fg73r211,fg73r143,fg73r305,fg73r116,fg73r185,fg73r196,fg73r117,fg73r212,fg73r207,fg73r276,fg73r302,fg73r303,fg73r203,fg73r304,fg73r307,fg73r123,fg73r300],[1,238412694308130407334299648,16989184748563437097989398,651416071429574917065566720,3025281013311888603137024,22090720398626828568986068,58584487566081653009769984,883778203711081547193592320,488169554507109085612280320,9557110079854927063654400,238412694308130407334299648,494220116533732862818554368,-14419069405871779357761473,11045360199313414284493034,1593790350071462440159182,63306924998111206419882320,5571023026058477460498656,4781371050214387320477546,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r203,fg73r301,fg73r112,fg73r213,fg73r305,fg73r214,fg73r116,fg73r39,fg73r117,fg73r215,fg73r130,fg73r276,fg73r302,fg73r303,fg73r185,fg73r304,fg73r307,fg73r123,fg73r300],[1,63306924998111206419882320,16989184748563437097989398,6050562026623777206274048,488169554507109085612280320,22090720398626828568986068,157195954895842054247012352,58584487566081653009769984,169297078949089608659560448,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,-14419069405871779357761473,11045360199313414284493034,1593790350071462440159182,157195954895842054247012352,5571023026058477460498656,4781371050214387320477546,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r192,fg73r301,fg73r158,fg73r203,fg73r116,fg73r39,fg73r185,fg73r117,fg73r129,fg73r130,fg73r276,fg73r302,fg73r239,fg73r303,fg73r299,fg73r304,fg73r231,fg73r123,fg73r300],[1,52398651631947351415670784,16989184748563437097989398,46212815697813049821571584,10908273366163855004211536,6185835934134301594099200,52263377724436827027845632,395608649203972461581312000,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,-14419069405871779357761473,11045360199313414284493034,118533581521197663485521602,1593790350071462440159182,4781371050214387320477546,5571023026058477460498656,140624301919824492054507670,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r192,fg73r301,fg73r158,fg73r305,fg73r203,fg73r116,fg73r39,fg73r185,fg73r117,fg73r129,fg73r130,fg73r276,fg73r306,fg73r303,fg73r299,fg73r304,fg73r302,fg73r123,fg73r300],[1,52398651631947351415670784,16989184748563437097989398,46212815697813049821571584,22090720398626828568986068,10908273366163855004211536,6185835934134301594099200,52263377724436827027845632,395608649203972461581312000,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,-14419069405871779357761473,140624301919824492054507670,1593790350071462440159182,145405672970038879374985216,5571023026058477460498656,11045360199313414284493034,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r301,fg73r216,fg73r196,fg73r39,fg73r305,fg73r203,fg73r116,fg73r192,fg73r117,fg73r129,fg73r130,fg73r276,fg73r302,fg73r303,fg73r185,fg73r304,fg73r307,fg73r123,fg73r300],[1,16989184748563437097989398,290811345940077758749970432,46212815697813049821571584,343074723664514585777816064,22090720398626828568986068,10908273366163855004211536,6185835934134301594099200,52398651631947351415670784,9557110079854927063654400,232362132281506630128025600,3025281013311888603137024,-14419069405871779357761473,11045360199313414284493034,1593790350071462440159182,151010118961707752652913152,5571023026058477460498656,4781371050214387320477546,238927751996373176591360000,19007068750479085405230463]⟩,⟨[fg73r183,fg73r192,fg73r301,fg73r39,fg73r282,fg73r116,fg73r185,fg73r117,fg73r129,fg73r130,fg73r203,fg73r302,fg73r294,fg73r303,fg73r299,fg73r215,fg73r304,fg73r231,fg73r123,fg73r284],[3,157195954895842054247012352,50967554245690311293968194,301431664820079708411436932,14419069405871779357761473,18557507802402904782297600,758904437224939780623421176,28671330239564781190963200,269164886457542286263561976,9075843039935665809411072,32724820098491565012634608,33136080597940242853479102,283279978740208376792614788,4781371050214387320477546,14344113150643161961432638,427921510386977604120514824,16713069078175432381495968,66272161195880485706958204,716783255989119529774080000,-42602136845565476857929916]⟩,⟨[fg73r183,fg73r192,fg73r301,fg73r39,fg73r287,fg73r116,fg73r185,fg73r117,fg73r129,fg73r130,fg73r203,fg73r302,fg73r294,fg73r303,fg73r299,fg73r215,fg73r304,fg73r231,fg73r123,fg73r288],[1,52398651631947351415670784,16989184748563437097989398,100477221606693236137145644,14419069405871779357761473,6185835934134301594099200,252968145741646593541140392,9557110079854927063654400,89721628819180762087853992,3025281013311888603137024,10908273366163855004211536,11045360199313414284493034,94426659580069458930871596,1593790350071462440159182,4781371050214387320477546,142640503462325868040171608,5571023026058477460498656,22090720398626828568986068,238927751996373176591360000,4587999344607306047468990]⟩]
private theorem fg73k14:WidePrice73.allOkay73 20 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r183,fg73r203,fg73r39,fg73r192,fg73r224,fg73r289,fg73r225,fg73r78,fg73r185,fg73r199,fg73r117,fg73r118,fg73r38,fg73r308,fg73r120,fg73r309,fg73r291,fg73r310,fg73r311,fg73r312,fg73r123,fg73r300],[15,1908492176132924377562995632,1928414045051837734505421312,1658413812299443547484973056,1425238641920047792078235648,251244156632556718845479262,1192063471540652036671498240,779646498808218752338423296,5934129738059586923719680000,216286041088076690366422095,143356651197823905954816000,45379215199678329047055360,503175403131789942427185664,165680402989701214267395510,3593614595894837624361708,23906855251071936602387730,251244156632556718845479262,71720565753215809807163190,83565345390877161907479840,331360805979402428534791020,3583916279945597648870400000,2888033686334306759330744001]⟩,⟨[fg73r183,fg73r199,fg73r203,fg73r231,fg73r38,fg73r313,fg73r192,fg73r78,fg73r118,fg73r185,fg73r39,fg73r90,fg73r314,fg73r117,fg73r112,fg73r315,fg73r316,fg73r317,fg73r304,fg73r318,fg73r123,fg73r300],[1,14419069405871779357761473,115121353758671230116146112,4781371050214387320477546,86170833394456132942173832,16989184748563437097989398,104505191828201038971638072,45920704262119385961868088,3025281013311888603137024,374892746345591915252133100,137165381211646000241486724,230546167458152780669405944,1593790350071462440159182,9557110079854927063654400,20715902858380546329178900,16989184748563437097989398,11045360199313414284493034,156319620588761062667901864,5571023026058477460498656,22090720398626828568986068,238927751996373176591360000,175326689339240148073132327]⟩,⟨[fg73r183,fg73r199,fg73r203,fg73r231,fg73r294,fg73r313,fg73r192,fg73r78,fg73r118,fg73r185,fg73r39,fg73r90,fg73r302,fg73r117,fg73r315,fg73r112,fg73r309,fg73r317,fg73r304,fg73r318,fg73r123,fg73r300],[3,43257208217615338073284419,206889266488714160360370160,66272161195880485706958204,113074640786089978065858560,50967554245690311293968194,244278178090953351920880128,68524715392708392891570176,9075843039935665809411072,995421988945091546343138552,515352239725412648215511304,68501925831610457061911040,33136080597940242853479102,28671330239564781190963200,50967554245690311293968194,191403958666825838400797448,4781371050214387320477546,261246669585333893021603328,16713069078175432381495968,14344113150643161961432638,716783255989119529774080000,318267875836771149237294717]⟩,⟨[fg73r183,fg73r199,fg73r203,fg73r231,fg73r294,fg73r313,fg73r192,fg73r78,fg73r215,fg73r185,fg73r39,fg73r130,fg73r302,fg73r117,fg73r112,fg73r309,fg73r319,fg73r317,fg73r304,fg73r315,fg73r123,fg73r300],[3,43257208217615338073284419,168638298086999061796549792,66272161195880485706958204,180013835489091400552544204,50967554245690311293968194,225152693890095802638969944,49399231191850843609659992,85475745896236154856458472,995421988945091546343138552,458564720130462817281918108,9075843039935665809411072,33136080597940242853479102,28671330239564781190963200,105928212770589683544338976,4781371050214387320477546,14344113150643161961432638,203870216982761245175872776,16713069078175432381495968,50967554245690311293968194,716783255989119529774080000,260891423234198501391564165]⟩,⟨[fg73r183,fg73r199,fg73r203,fg73r231,fg73r38,fg73r313,fg73r192,fg73r78,fg73r39,fg73r185,fg73r118,fg73r90,fg73r117,fg73r315,fg73r309,fg73r308,fg73r318,fg73r317,fg73r298,fg73r234,fg73r123,fg73r300],[7,100933485841102455504330311,888713087744220796129738384,2395743063929891749574472,893218473778520579203721424,271163592966401967919253790,772968148514168365459824304,362876735551596794391434416,898009959906380362702870368,2769260544427807231069184000,21176967093183220221959168,1986709423657919298611061808,66899770558984489445580800,116528550176014167936351314,11156532450500237081114274,77317521395193899991451238,33469597351500711243342822,1218532761271610716650386448,38997161182409342223490592,2395743063929891749574472,1672494263974612236139520000,1351582242524964314486999689]⟩,⟨[fg73r183,fg73r199,fg73r203,fg73r231,fg73r38,fg73r313,fg73r192,fg73r78,fg73r118,fg73r185,fg73r39,fg73r90,fg73r309,fg73r117,fg73r239,fg73r315,fg73r308,fg73r317,fg73r298,fg73r319,fg73r123,fg73r300],[1,14419069405871779357761473,115121353758671230116146112,10357951429190273164589450,86170833394456132942173832,39079905147190265666975466,104505191828201038971638072,45920704262119385961868088,3025281013311888603137024,395608649203972461581312000,116449478353265453912307824,230546167458152780669405944,1593790350071462440159182,9557110079854927063654400,10357951429190273164589450,16989184748563437097989398,11045360199313414284493034,156319620588761062667901864,5571023026058477460498656,4781371050214387320477546,238927751996373176591360000,175326689339240148073132327]⟩,⟨[fg73r183,fg73r199,fg73r203,fg73r231,fg73r158,fg73r313,fg73r192,fg73r78,fg73r118,fg73r185,fg73r39,fg73r90,fg73r316,fg73r117,fg73r315,fg73r239,fg73r296,fg73r317,fg73r298,fg73r319,fg73r123,fg73r300],[3,43257208217615338073284419,206889266488714160360370160,152239299726457908233328004,226149281572179956131717120,65311667396333473255400832,244278178090953351920880128,68524715392708392891570176,9075843039935665809411072,1186825947611917384743936000,437022921844676787880572416,68501925831610457061911040,33136080597940242853479102,28671330239564781190963200,50967554245690311293968194,152239299726457908233328004,4781371050214387320477546,261246669585333893021603328,16713069078175432381495968,66272161195880485706958204,716783255989119529774080000,318267875836771149237294717]⟩,⟨[fg73r183,fg73r301,fg73r39,fg73r234,fg73r320,fg73r321,fg73r317,fg73r78,fg73r185,fg73r199,fg73r117,fg73r118,fg73r38,fg73r192,fg73r296,fg73r302,fg73r313,fg73r322,fg73r203,fg73r123,fg73r300],[15,3593614595894837624361708,1928414045051837734505421312,251244156632556718845479262,1425238641920047792078235648,582604962611959147380270282,1192063471540652036671498240,779646498808218752338423296,5934129738059586923719680000,216286041088076690366422095,143356651197823905954816000,45379215199678329047055360,503175403131789942427185664,1658413812299443547484973056,23906855251071936602387730,165680402989701214267395510,71720565753215809807163190,83565345390877161907479840,1908492176132924377562995632,3583916279945597648870400000,2902408144717886109828190833]⟩,⟨[fg73r183,fg73r199,fg73r112,fg73r231,fg73r38,fg73r313,fg73r192,fg73r78,fg73r118,fg73r315,fg73r39,fg73r90,fg73r185,fg73r117,fg73r314,fg73r308,fg73r317,fg73r322,fg73r203,fg73r123,fg73r300],[1,14419069405871779357761473,20715902858380546329178900,4781371050214387320477546,86170833394456132942173832,39079905147190265666975466,104505191828201038971638072,45920704262119385961868088,3025281013311888603137024,16989184748563437097989398,137165381211646000241486724,230546167458152780669405944,374892746345591915252133100,9557110079854927063654400,1593790350071462440159182,11045360199313414284493034,156319620588761062667901864,5571023026058477460498656,115121353758671230116146112,238927751996373176591360000,175326689339240148073132327]⟩,⟨[fg73r183,fg73r199,fg73r112,fg73r231,fg73r294,fg73r313,fg73r192,fg73r78,fg73r118,fg73r315,fg73r39,fg73r90,fg73r185,fg73r117,fg73r296,fg73r302,fg73r317,fg73r322,fg73r203,fg73r123,fg73r300],[3,43257208217615338073284419,191403958666825838400797448,66272161195880485706958204,113074640786089978065858560,65311667396333473255400832,244278178090953351920880128,68524715392708392891570176,9075843039935665809411072,50967554245690311293968194,515352239725412648215511304,68501925831610457061911040,995421988945091546343138552,28671330239564781190963200,4781371050214387320477546,33136080597940242853479102,261246669585333893021603328,16713069078175432381495968,206889266488714160360370160,716783255989119529774080000,318267875836771149237294717]⟩]
private theorem fg73k15:WidePrice73.allOkay73 21 fg73c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Boost73psiex301a0n0A:JRulesB72 .e .psi 128 ⟨460243698796677891797356032,401659211230596238787586048,-488169554507109085612280320,93889029897730847827130032,301719619306241613754181968,-395608649203972461581312000,-63306924998111206419882320,0,14419069405871779357761473,0,9557110079854927063654400,3025281013311888603137024,-170857105445011305902343058,0,16989184748563437097989398,0,1593790350071462440159182⟩ 11045360199313414284493034 5571023026058477460498656:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 0 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3 d1x3 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 1 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3 d1x4 bzero
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 2 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x3 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 3 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x4 bzero
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 0 hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 h.so z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 0 ζ d0x1 hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 d3x1 h.bi z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 1 ζ hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av d0x1 h.q.hL z0x1 d2x1 d3x2 h.bi z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 2 ζ hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av d0x1 h.q.hL z0x1 d2x2 d3x1 h.bi z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 3 ζ hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av d0x1 h.q.hL z0x1 d2x2 d3x2 h.bi z0x0
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x0 d3x0)
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 4 ζ d2x1 hz.hw d2x0 az av h.q.hc h.bi d3x1 erz h.q.hv.1 h.q.hr h.q.hL z0x1 d1x1 bone d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 5 ζ hz.hw d2x0 az av h.q.hc h.bi d3x1 erz h.q.hv.1 h.q.hr d2x1 h.q.hL z0x1 d1x1 bone d4x2 z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 6 ζ d0x0 h.limit ez ezr h.pay.pole.1 h.q.hc h.bi d2x1 un re h.q.hL z0x1 d1x1 h.q.hi d3x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 7 ζ h.limit ez ezr h.pay.pole.1 h.q.hc h.bi d2x1 un re d0x0 h.q.hL z0x1 d1x1 h.q.hi d3x2 bzero z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d4x0 d2x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 8 ζ d2x3 ezr h.q.hv.1 erz h.q.hc h.bi hz.hw d2x2 h.pay.pole.1 un h.q.hL z0x1 d1x1 d4x0 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 9 ζ d4x0 erz h.q.hv.2 h.q.hc h.bi hz.hw h.q.hr h.q.he.1 d2x0 ut h.q.hL z0x1 d1x1 h.limit d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 10 ζ d4x0 h.pay.pole.1 erz h.q.hc h.bi ezr h.limit h.q.hv.2 h.q.hr un h.q.hL z0x1 d1x1 h.q.hv.1 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 11 ζ d4x0 h.q.hv.2 h.q.hv.1 ezr d2x0 h.q.hc h.bi erz h.q.he.1 d2x2 ut h.q.hL z0x1 d1x1 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 12 ζ d4x0 h.q.hv.2 h.q.hr h.q.hc h.bi h.q.he.1 erz h.pay.pole.1 ezr h.q.hv.1 h.q.hL z0x1 d1x1 h.limit d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 13 ζ d4x0 h.q.hv.2 h.limit erz h.q.hv.1 h.q.hc h.bi h.q.he.1 h.pay.pole.1 h.q.hr h.q.hL z0x1 d1x1 ezr d3x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 14 ζ erz h.q.hv.1 h.q.hv.2 h.q.hc h.bi hz.hw h.limit d2x0 ut d2x3 h.q.hL z0x1 d1x1 h.q.hr d3x2 bzero z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x0 d2x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 1 d2x1 d5x0)
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d6x0 d2x0)
         ·exact False.elim (WidePrice73.f3 fg73k2 0 d6x0 d2x1)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 15 ζ d2x3 h.q.hr h.q.he.1 erz h.q.hc h.bi ezr d6x0 h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 16 ζ d2x3 d6x1 h.q.he.1 h.q.hr h.q.hc h.bi ezr erz h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 17 ζ d2x3 d6x0 h.q.he.1 h.q.hr h.q.hc h.bi ezr erz h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 18 ζ d6x0 h.q.hr h.q.he.1 erz h.q.hc h.bi ezr d2x3 h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 19 ζ d6x0 h.q.hr d2x3 h.q.he.1 h.q.hc h.bi ezr erz h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 20 ζ d5x0 erz ez h.q.hr h.q.he.1 h.q.hc h.bi d2x0 h.q.hv.1 ut h.q.hL z0x1 d1x1 h.limit d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 21 ζ h.limit d5x1 d2x0 h.q.hr h.q.hc h.bi h.q.he.1 erz h.q.hv.1 ut h.q.hL z0x1 d1x1 ez d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 22 ζ d5x0 re d2x3 h.q.hc h.bi d2x0 h.q.hv.2 erz h.q.hv.1 ut h.q.hL z0x1 d1x1 h.q.hr d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 23 ζ d5x0 erz h.q.hv.2 h.q.hc h.bi h.q.hv.1 h.limit h.q.he.1 ezr ut h.q.hL z0x1 d1x1 h.q.hr d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 24 ζ d5x0 h.q.he.1 h.limit erz h.q.hc h.bi d2x0 h.q.hv.2 h.q.hv.1 ut h.q.hL z0x1 d1x1 h.q.hr d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 25 ζ d2x3 d4x0 ez erz h.q.hc h.bi h.q.hi h.pay.pole.1 un re h.q.hL z0x1 d1x1 ezr d3x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 26 ζ ezr ez erz h.q.hc h.bi h.q.hi h.pay.pole.1 un re d2x3 h.q.hL z0x1 d1x1 h.limit d3x2 bzero z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 27 ζ d2x3 d2x0 h.q.he.1 d2x2 h.q.hc h.bi erz ez h.q.hv.1 ut h.q.hL z0x1 d1x1 h.q.hr d3x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 28 ζ d2x0 h.q.he.1 d2x2 h.q.hc h.bi erz ez h.q.hv.1 ut d2x3 h.q.hL z0x1 d1x1 h.q.hr d3x2 bzero z0x0
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·rcases alignedPay with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 29 ζ d2x3 h.q.hr ezr h.q.he.1 h.q.hc h.bi hz.hw d3x0 ut erz h.q.hL z0x1 d1x1 d6x0 d5x1 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 30 ζ h.limit d6x0 ez h.q.hv.1 h.q.he.1 h.q.hc h.bi h.q.hr d2x0 ut h.q.hL z0x1 d1x1 erz d5x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 31 ζ h.q.hv.1 h.q.hv.2 h.q.hc h.bi h.q.hr d3x0 h.q.he.1 d2x0 ut h.limit h.q.hL z0x1 d1x1 erz d5x2 bzero z0x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 0 ζ d2x3 h.q.hi ez ezr h.q.hc h.bi vr d3x0 un h.pay.pole.1 h.q.hL z0x1 d1x1 d4x1 d5x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 1 ζ h.q.hi ez ezr h.q.hc h.bi vr d3x0 un h.pay.pole.1 d2x3 h.q.hL z0x1 d1x1 d4x1 d5x2 bzero z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 2 ζ d3x1 erz d3x0 h.q.he.1 h.q.hc h.bi h.q.hr ezr h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d4x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 3 ζ d5x1 erz h.q.hr h.q.he.1 h.q.hc h.bi h.limit ezr h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 h.q.hv.2 d4x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 4 ζ d3x1 erz h.q.hr h.q.he.1 h.q.hc h.bi h.limit ezr h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 h.q.hv.2 d4x2 bzero z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 5 ζ d2x3 d3x0 h.q.hv.1 hz.hw h.q.hc h.bi erz h.q.hr d2x0 ut h.q.hL z0x1 d1x1 h.q.hv.2 d4x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 6 ζ d3x0 h.q.hv.1 hz.hw h.q.hc h.bi erz h.q.hr d2x0 ut d2x3 h.q.hL z0x1 d1x1 h.q.hv.2 d4x2 bzero z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 7 ζ d3x0 h.q.hr h.q.he.1 erz h.q.hc h.bi ezr d2x3 h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d4x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 8 ζ d5x0 h.q.hr hz.hw h.q.hv.2 h.q.hc h.bi erz h.limit d2x0 ut h.q.hL z0x1 d1x1 h.q.hv.1 d4x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 9 ζ h.q.hr hz.hw h.q.hv.2 h.q.hc h.bi erz h.limit d2x0 ut d3x0 h.q.hL z0x1 d1x1 h.q.hv.1 d4x2 bzero z0x0
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 10 ζ d3x0 h.q.hr h.q.he.1 erz h.q.hc h.bi ezr d2x3 h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d4x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 11 ζ d5x0 h.q.hr hz.hw erz h.q.hc h.bi h.limit h.q.hv.2 d2x0 ut h.q.hL z0x1 d1x1 h.q.hv.1 d4x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 12 ζ h.q.hr hz.hw h.q.hv.2 h.q.hc h.bi erz h.limit d2x0 ut d3x0 h.q.hL z0x1 d1x1 h.q.hv.1 d4x2 bzero z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 13 ζ d2x3 h.q.hr ezr h.q.he.1 h.q.hc h.bi hz.hw d4x0 ut erz h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 14 ζ h.limit d5x0 ez erz h.q.hv.1 h.q.hc h.bi h.q.hr d2x0 ut h.q.hL z0x1 d1x1 h.q.he.1 d3x1 bzero z0x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 15 ζ d2x3 d4x1 h.q.hr h.q.he.1 h.q.hc h.bi ezr erz h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 16 ζ d5x1 h.q.he.1 h.q.hr h.limit h.q.hc h.bi ezr erz h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 h.q.hv.2 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 17 ζ d2x3 d4x0 h.q.hv.1 hz.hw h.q.hc h.bi erz h.q.hr d2x0 ut h.q.hL z0x1 d1x1 h.q.hv.2 d3x1 bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 18 ζ d4x0 erz h.q.he.1 h.q.hr h.q.hc h.bi ezr d2x3 h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 19 ζ d5x0 h.q.hr h.q.hv.1 hz.hw h.q.hc h.bi erz h.limit d2x0 ut h.q.hL z0x1 d1x1 h.q.hv.2 d3x1 bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 20 ζ d4x0 erz h.q.he.1 h.q.hr h.q.hc h.bi ezr d2x3 h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 d5x0 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 21 ζ d5x0 h.q.hr h.q.hv.2 hz.hw h.q.hc h.bi erz h.limit d2x0 ut h.q.hL z0x1 d1x1 h.q.hv.1 d3x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 22 ζ d0x0 ez h.q.hi h.q.hc h.bi ezr h.pay.pole.1 un re d2x3 h.q.hL z0x1 d1x1 h.limit d3x2 bzero z0x0
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 23 ζ h.q.hr ez az hz.hw h.q.hc h.bi erz h.q.hv.1 ut d0x0 h.q.hL z0x1 d1x2 ezr d2x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 24 ζ h.q.hr ez az hz.hw h.q.hc h.bi erz h.q.hv.1 ut d0x0 h.q.hL z0x1 d1x2 ezr d2x2 bzero z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 1 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 25 ζ d0x1 hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 d3x1 h.bi z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 26 ζ d1x1 hz.hw bone az av h.q.hc h.bi d2x1 erz d1x0 h.q.hr h.q.hL z0x1 d3x1 h.q.hv.1 d4x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 27 ζ d0x0 h.limit ez ezr h.pay.pole.1 h.q.hc h.bi d1x1 un re h.q.hL z0x1 d2x1 h.q.hi d3x1 bzero z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 28 ζ d1x3 erz h.q.hv.1 h.q.hv.2 h.q.hc h.bi hz.hw h.limit d1x0 ut h.q.hL z0x1 d2x1 h.q.hr d3x1 bzero z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 29 ζ d1x3 ezr ez erz h.q.hc h.bi h.q.hi h.pay.pole.1 un re h.q.hL z0x1 d2x1 h.limit d3x1 bzero z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 30 ζ d1x3 d1x0 h.q.he.1 d1x2 h.q.hc h.bi erz ez h.q.hv.1 ut h.q.hL z0x1 d2x1 h.q.hr d3x1 bzero z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 31 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.pay.pole.1 un re h.q.hL z0x1 d2x1 h.limit d3x1 bzero z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 0 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.pay.pole.1 un re h.q.hL z0x1 d2x1 h.limit d3x1 bzero z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 2 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 1 ζ d0x1 hz.hw h.q.hr az d0x0 h.q.hc h.bi bone d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 d3x1 erz z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 2 ζ d1x1 hz.hw d1x0 az h.q.hv.1 h.q.hc h.bi d2x1 erz h.q.hr av h.q.hL z0x1 d3x1 bone d4x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 3 ζ d0x0 h.limit ez ezr h.pay.pole.1 h.q.hc h.bi d1x1 un re h.q.hL z0x1 d2x1 h.q.hi d3x1 bzero z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 4 ζ d1x3 erz h.q.hv.1 h.q.hv.2 h.q.hc h.bi hz.hw h.limit d1x0 ut h.q.hL z0x1 d2x1 h.q.hr d3x1 bzero z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 5 ζ d1x3 ezr ez erz h.q.hc h.bi h.q.hi h.pay.pole.1 un re h.q.hL z0x1 d2x1 h.limit d3x1 bzero z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 6 ζ d1x3 d1x0 h.q.he.1 d1x2 h.q.hc h.bi erz ez h.q.hv.1 ut h.q.hL z0x1 d2x1 h.q.hr d3x1 bzero z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 7 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.pay.pole.1 un re h.q.hL z0x1 d2x1 h.limit d3x1 bzero z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 8 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.pay.pole.1 un re h.q.hL z0x1 d2x1 h.limit d3x1 bzero z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 4 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 5 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 6 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 7 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 8 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x1 kz d1x1 bzero d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 9 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.q.hc h.bi h.q.hv.2 h.pay.pos ut h.q.hL z0x1 d1x1 uv jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 10 ζ h.so d1x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.bi d0x0 h.pay.pos uv ut h.q.hL z0x1 d1x2 jetCost bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 0 ζ z0x0 d0x0 h.q.he.2 h.so h.q.ha h.q.hc h.b0 h.q.hi av h.pay.pos h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d1x1 jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 1 ζ h.so z0x0 h.q.he.2 h.q.hv.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d1x2 jetCost bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 11 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 d0x0 h.pay.pos uv ut h.q.hL z0x1 d1x2 jetCost bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 2 ζ h.so z0x0 h.q.he.2 h.q.hv.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d1x2 jetCost bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 8 d0x0 z0x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 9 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 8 d1x1 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 12 ζ h.pay.pos h.so ie h.q.he.2 her gr h.bi cm h.q.hi uv ut d0x1 z0x2 d1x2 jetCost bzero z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 4 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 11 d1x1 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 3 ζ hw h.pay.floor ie h.q.he.2 her gr h.bi av cm h.q.hi uv ut h.q.hL z0x2 d1x1 jetCost bzero d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 12 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 13 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 14 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 4 ζ hw h.pay.floor ie av h.q.he.2 her gr h.bi ut cm uv h.q.hi h.q.hL z0x2 d0x1 jetCost bzero z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 15 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 16 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 17 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 5 ζ hw h.pay.floor ie av h.q.he.2 her gr h.bi uv cm h.q.hi ut h.q.hL z0x1 d0x1 jetCost bzero z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 0 ζ hk h.q.hi h.so h.q.ha d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 h.q.hv.1 wax0 wax1 d3x1 lmu d4x1 bzero hg
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 6 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.bi h.q.he.2 h.pay.pos uv ut wax0 wax1 d4x1 lmu d5x1 bzero hg
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d1x1 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 1 ζ hk h.q.hi h.so h.q.ha h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 h.q.hv.1 wax3 wax0 hg d3x3 d2x0 d4x3 bzero wax1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 7 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.bi h.q.he.2 h.pay.pos uv ut wax3 wax0 hg d4x3 d3x0 d5x3 bzero wax1
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 d5x0 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 2 ζ hk h.q.hi h.so h.q.ha wax0 h.q.hc h.b0 h.q.he.2 av h.pay.pos h.pay.pole.1 h.q.hv.1 hg d0x0 d3x3 lmu d4x3 bzero wax3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 8 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.bi h.q.he.2 h.pay.pos uv ut hg d0x0 d4x3 lmu d5x3 bzero wax3
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 hg d5x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 3 ζ hk h.q.hi h.so rv d0x0 g0x0 h.b0 h.q.he.2 av h.pay.pos ue ut d4x2 cm d3x2 lmu re bzero wax2
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 9 ζ h.so hk h.q.hi d5x0 d0x0 g0x0 h.bi h.q.he.2 h.pay.pos ut d4x2 cm d3x2 wax0 d6x0 um bzero wax2
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases step53 k (0) with d9x0|d9x0
       ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
        ·rcases step53 i (0) with d11x0|d11x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 13 ζ re h.q.hv.1 d11x0 g0x0 hk h.so d10x0 h.pay.pos ut d4x2 cm d3x2 wax0 d9x0 h.b0 bzero wax2
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 14 ζ h.so re d10x0 ie g0x0 h.bi hk h.pay.pos ut d4x2 cm d3x2 wax0 d11x0 h.q.he.2 bzero wax2
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 15 ζ um d10x4 d10x1 g0x0 h.bi h.q.he.2 ie h.pay.pos d10x3 d9x0 d4x2 cm d3x2 wax0 hk bzero wax2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 16 ζ hk re d5x0 g0x0 h.bi h.q.hi h.pay.pos ut d4x2 cm d3x2 wax0 d9x0 h.q.he.2 ue bzero wax2
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 10 ζ h.so hk h.q.hv.2 d0x0 g0x0 h.bi h.q.hi h.q.he.2 h.pay.pos uv ut d4x2 cm d3x2 wax0 d6x0 bzero wax2
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exact False.elim (WidePrice73.f2 fg73k1 3 vr h.q.he.2 d9x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 17 ζ d9x0 ie h.q.hi g0x0 h.bi h.so h.pay.pos uv ut d4x2 cm d3x2 wax0 hk h.q.he.2 bzero wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 0 ζ hk h.q.hi h.so h.q.ha d0x0 av h.b0 h.q.he.2 cm h.pay.pos h.pay.pole.1 h.q.hv.1 y2 hL y lmu3 d2x0 y3 d1x0 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 1 ζ cm hk d2x0 h.q.hv.1 d0x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi un y h.pay.pos re lmu3 y2 av y3 d1x0 bzero g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 2 ζ cm hk d1x0 rv d0x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi un y2 h.pay.pos lmu3 re y av y3 d2x0 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 3 ζ cm hk d1x0 rv d0x0 h.so h.b0 ue h.q.he.2 h.q.hi ut y2 h.pay.pos re y d2x0 av y3 lmu3 bzero g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 4 ζ cm hk d0x0 h.q.hv.1 d2x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un h.pay.pos lmu2 y y2 d3x0 av y3 lmu3 bzero g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 5 ζ cm hk d0x0 h.q.hv.1 d2x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi un y h.pay.pos d1x0 lmu2 y2 av y3 d3x0 bzero g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 6 ζ cm hk d0x0 h.q.hv.2 d3x0 h.so h.b0 h.pay.pole.1 h.q.he.2 h.q.hi un y2 h.pay.pos lmu d1x0 y av y3 d2x0 bzero g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 0 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.bi cm h.pay.pos uv ut y2 d1x0 y lmu3 d3x0 y3 d2x0 bzero g0x0
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 7 ζ d1x0 h.q.hi lmu2 h.q.ha d2x0 av h.b0 h.q.he.2 cm h.pay.pos h.pay.pole.1 h.q.hv.1 h.so y y2 d3x0 y3 hk bzero g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 8 ζ cm re d3x0 h.q.hv.1 d2x0 h.so h.b0 h.pay.pole.1 lmu2 h.q.hi un h.q.he.2 h.pay.pos y y2 av y3 hk bzero g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k15 9 ζ cm re d2x0 rv d3x0 h.so h.b0 h.pay.pole.1 lmu h.q.hi un h.q.he.2 h.pay.pos y y2 av y3 hk bzero g0x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d4x0 g0x0)
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 1 ζ h.so d1x0 h.q.hi d5x0 hk h.bi h.q.he.2 h.pay.pos ut d4x1 y2 d6x0 y d3x0 um y3 d2x0 bzero g0x0
         ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 2 ζ h.so d1x0 h.q.hi d5x0 d6x1 hk h.bi h.q.he.2 h.pay.pos ut d4x1 d7x0 y d3x0 um y3 y2 bzero g0x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
            ·rcases step53 i (0) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 3 ζ d1x0 re d8x0 h.q.hv.1 d6x1 hk h.so d9x0 h.pay.pos h.b0 ut d4x1 y2 y d10x0 y3 d7x1 bzero g0x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 4 ζ h.so d1x0 re d9x0 d6x1 d10x0 h.bi h.q.he.2 hk h.pay.pos ut d4x1 y2 y ie y3 d7x1 bzero g0x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 5 ζ um d1x0 d9x4 d9x1 d6x1 h.bi h.q.he.2 ie h.pay.pos d9x3 d8x0 d4x1 y2 y hk y3 d7x1 bzero g0x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 6 ζ hk d1x0 re d5x0 d6x1 d8x0 h.bi h.q.hi h.pay.pos ue ut d4x1 y2 y h.q.he.2 y3 d7x1 bzero g0x0
        ·have vr:=hv d5x0
         rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 7 ζ h.so d1x0 h.q.hv.2 hk h.bi h.q.hi h.q.he.2 h.pay.pos uv ut d4x1 y2 d6x0 y d3x0 y3 d2x0 bzero g0x0
         ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 8 ζ h.so d1x0 h.q.hv.2 d6x1 hk h.bi h.q.hi h.q.he.2 h.pay.pos uv ut d4x1 d7x0 y d3x0 y3 y2 bzero g0x0
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f2 fg73k1 3 vr h.q.he.2 d8x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 9 ζ d1x0 d8x0 ie h.q.hi d6x1 hk h.bi h.so h.pay.pos uv ut d4x1 y2 y h.q.he.2 y3 d7x1 bzero g0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 10 ζ h.so d1x0 h.q.hi d4x1 h.bi h.q.he.2 h.pay.pos uv ut hk y2 rv y d3x0 ue y3 d2x0 bzero d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 11 ζ h.so d1x0 h.q.hi d4x1 h.bi h.q.he.2 h.pay.pos uv ut hk y2 rv y d3x0 ue y3 d2x0 bzero d4x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k5 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k5 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 11 ζ hw h.q.hv.1 ut av la h.q.he.2 h.q.hc h.b0 h.so hg high.eq h.pay.pos wax1 wax2 d0x2 d1x2 bzero wax0
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases step53 r (115) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k5 5 high.eq h.q.hv.1 d4x0 h.q.ha h.so h.b0 d3x0 hg wax0)
      ·rcases step53 r (114) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k5 6 high.eq h.q.hv.1 h.b0 h.q.ha h.so h.q.hv.2 d5x0 hg wax0)
       ·rcases step53 k (69) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f6 fg73k4 0 h.so d6x0 d5x0 h.b0 h.q.hv.1 h.q.hv.2 wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 12 ζ h.pay.pos d4x0 d6x0 h.q.hv.2 la g0x0 d5x0 wax0 d2x0 cm high.eq ut h.q.hL wax1 d0x1 d1x1 bzero h.q.he.2
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d6x0 d3x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 18 ζ h.so h.bi h.q.he.2 g0x0 d6x0 cm h.q.hi h.pay.pos d2x0 bone h.q.hL wax1 d0x1 d5x0 d1x1 d4x0 wax0
       ·rcases splitGap53 h.q.hp (by decide) (57) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 4 d6x0 d3x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 13 ζ h.pay.pos h.q.hi d2x0 d6x0 g0x0 h.bi h.q.he.1 d4x0 wax0 high.eq ut h.q.hL wax1 d0x1 d5x0 d1x1 bzero cm
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 14 ζ h.q.hi h.q.he.2 h.so wax0 h.q.hc h.b0 high.eq hg h.pay.pos d2x0 ut h.q.hL wax1 d0x1 d4x0 d1x1 bzero d5x1
       ·exact False.elim (WidePrice73.f9 fg73k6 0 h.so h.q.hv.2 high.eq h.q.he.2 h.q.hv.1 h.b0 d5x2 hg hw wax0)
      ·rcases step53 r (116) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f5 fg73k3 0 d4x3 d5x0 wax0 d4x1 hg high.eq)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 15 ζ cm d5x0 h.q.hi uv h.pay.pos h.q.he.2 g0x0 h.bi wax0 high.eq ut h.q.hL wax1 d0x1 d4x1 d1x1 bzero ie
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 16 ζ h.q.he.2 high.eq h.so d2x2 h.q.hi h.q.hc h.pay.pos hg uv d2x1 h.q.hv.1 h.q.hL wax1 d0x1 h.b0 d1x1 bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k6 1 h.b0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so d4x0 hg h.q.he.2 wax0)
      ·exact False.elim (WidePrice73.f9 fg73k6 2 d3x0 d4x0 high.eq h.b0 h.q.ha h.q.hv.1 h.so hg ie wax0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 19 ζ h.q.he.2 d3x0 h.q.hi h.so d2x0 g0x0 h.bi d4x0 cm h.pay.pos ut wax1 wax3 d0x3 d1x3 bzero wax0
      ·rcases splitGap53 h.q.hp (by decide) (51) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f6 fg73k4 1 h.q.he.2 d4x1 d5x0 d4x3 hg high.eq wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 17 ζ high.eq h.pay.floor d5x0 uv av g0x0 h.bi h.q.hi ie cm ut wax1 wax3 d0x3 d4x1 d1x3 bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 18 ζ h.q.he.2 high.eq uv h.so d2x2 h.q.hc h.pay.pos hg h.q.hi d2x1 h.q.hv.1 wax1 wax3 d0x3 h.b0 d1x3 bzero wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (44) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 19 ζ la h.q.hv.1 h.q.he.2 h.q.hv.2 high.eq h.q.hc h.b0 h.pay.pos hg d3x0 av ut h.q.hL wax2 d1x2 d2x2 bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 20 ζ hg high.eq d3x0 h.q.he.2 av la h.q.hc h.q.hi h.b0 h.pay.pos d0x0 ut h.q.hL wax2 d1x2 d2x2 bzero wax0
    ·obtain ⟨d1x0,d1x1,d1x2⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 21 ζ uv h.so h.pay.pos h.q.hi d0x2 high.eq h.q.hc hg h.q.he.2 d0x1 h.q.hv.1 h.q.hL wax2 d1x2 h.b0 d2x2 bzero wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 22 ζ d0x1 cm high.eq h.q.he.2 bone g0x0 h.bi lm d1x1 high.w2 d0x0 wax1 wax2 d2x2 uv d3x2 av wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     rcases step53 p (373) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 23 ζ d0x3 h.q.hv.1 d0x1 h.q.he.2 high.eq g0x0 h.bi cm ie d0x0 ut wax1 wax2 d1x2 d3x0 d2x2 bzero wax0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (106) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 24 ζ d5x0 lm high.w2 h.q.hv.2 h.q.he.2 g0x0 h.bi cm d3x0 high.eq av ut wax1 wax2 d1x2 d2x2 bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 25 ζ d0x3 d4x0 d0x2 d5x0 h.q.ha high.eq g0x0 h.bi cm h.q.he.2 d0x0 ut wax1 wax2 d1x2 d2x2 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 26 ζ d0x3 d4x0 cm high.eq high.w2 h.q.hv.2 g0x0 h.bi h.q.he.2 uv ut wax1 wax2 d1x2 d4x1 d2x2 bzero wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 27 ζ d0x3 cm h.q.ha lm g0x0 h.bi h.q.he.2 d0x1 d1x0 d0x0 ut wax1 wax2 d2x2 high.eq d3x2 bzero wax0
     ·exact False.elim (WidePrice73.f6 fg73k4 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 28 ζ d0x3 h.q.hv.1 cm high.eq lm d0x1 g0x0 h.bi h.q.he.2 d0x0 ut wax1 wax2 d1x2 ie d2x2 bzero wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 29 ζ d0x3 h.q.he.2 h.q.hv.1 d0x1 high.eq g0x0 h.bi cm lm d0x0 ut wax1 wax2 d1x2 ie d2x2 bzero wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 30 ζ d0x1 cm high.eq h.q.he.2 bone g0x0 h.bi lm d1x1 high.w2 d0x0 h.q.hL y7 d2x1 uv d3x1 av wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 31 ζ d0x3 high.eq d0x1 h.q.he.2 d0x2 g0x0 h.bi cm h.q.hv.1 d0x0 ut h.q.hL y7 d1x1 high.w2 d2x1 bzero wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 0 ζ d0x3 cm h.q.ha lm g0x0 h.bi h.q.he.2 d0x1 d1x0 d0x0 ut h.q.hL y7 d2x1 high.eq d3x1 bzero wax0
      ·exact False.elim (WidePrice73.f6 fg73k4 2 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 1 ζ d0x3 h.q.hv.1 h.q.he.2 high.eq lm g0x0 h.bi d0x1 cm d0x0 ut h.q.hL y7 d1x1 ie d2x1 bzero wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 2 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.2 g0x0 h.bi high.eq lm d0x0 ut h.q.hL y7 d1x1 ie d2x1 bzero wax0
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 3 ζ d0x1 cm d0x0 h.q.he.2 high.eq g0x0 h.bi bone d1x1 high.w2 lm h.q.hL wax1 d2x1 uv d3x1 av ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 4 ζ d0x3 high.eq high.w2 d0x1 h.q.he.2 d0x2 g0x0 h.bi cm h.q.hv.1 av ut h.q.hL wax1 d1x1 d2x1 bzero ge8
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 5 ζ d0x3 h.q.he.2 cm h.q.ha g0x0 h.bi lm d0x1 d1x0 d0x0 ut h.q.hL wax1 d2x1 high.eq d3x1 bzero ge8
      ·exact False.elim (WidePrice73.f6 fg73k4 3 high.w2 d0x2 h.q.hi h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 6 ζ d0x3 lm h.q.he.2 high.eq d0x1 g0x0 h.bi h.q.hv.1 cm d0x0 ut h.q.hL wax1 d1x1 ie d2x1 bzero ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 7 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.2 g0x0 h.bi high.eq lm d0x0 ut h.q.hL wax1 d1x1 ie d2x1 bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 8 ζ av high.eq la g0x1 ut d0x0 h.b0 h.q.he.2 h.so h.pay.pos h.q.hi h.q.hv.1 h.q.hL y y2 y3 bzero g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 9 ζ h.so h.q.hi av g0x1 high.eq la h.b0 h.pay.pos g0x0 h.q.he.2 h.q.hv.1 ut d0x1 y y2 y3 bzero d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 10 ζ d1x1 g0x1 h.q.hv.2 d1x0 h.q.hv.1 lm high.w2 h.bi h.q.he.2 g0x0 bone av h.q.hL y y2 y3 high.eq d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 11 ζ d1x3 d1x2 g0x1 h.q.he.2 high.eq d1x1 h.bi g0x0 h.q.hv.1 d1x0 ut h.q.hL y y2 high.w2 y3 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 12 ζ d1x3 g0x1 g0x0 high.w5 high.w2 h.q.hv.2 h.bi h.q.he.2 d1x0 lm ut h.q.hL y y2 high.eq y3 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 13 ζ d1x3 lm h.q.hv.1 high.eq d1x1 g0x0 h.bi g0x1 ie h.q.he.2 d1x0 ut h.q.hL y y2 y3 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 14 ζ d1x3 g0x1 h.q.he.2 d1x1 ie high.eq g0x0 h.bi h.q.hv.1 lm d1x0 ut h.q.hL y y2 y3 bzero d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 15 ζ av g0x1 la d0x0 ut high.eq h.b0 h.q.he.2 h.so h.pay.pos h.q.hi h.q.hv.1 h.q.hL y y2 y3 bzero g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 16 ζ h.pay.pos g0x1 h.q.hi av la high.eq lm h.b0 h.q.he.2 g0x0 h.so ut d0x1 y y2 y3 bzero d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 17 ζ d0x0 g0x0 h.q.hv.1 lm h.q.he.2 ut h.pay.floor h.bi av cm high.w2 high.eq h.q.hv.2 h.q.hL y y2 y3 bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 18 ζ av high.eq la high.w2 g0x1 lm h.b0 h.q.he.2 h.so h.pay.pos h.q.hi ut h.q.hL y y2 y3 bzero g0x0
