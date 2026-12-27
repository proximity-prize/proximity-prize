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
private noncomputable def fg73r2:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r4:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r5:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fg73r6:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r7:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r8:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r9:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 2))
private noncomputable def fg73r11:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r13:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r14:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r15:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r16:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r17:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-3) (.k 128))
private noncomputable def fg73r20:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r21:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r22:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r23:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r25:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r27:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r28:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r29:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r30:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r31:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r33:FQ.R:=.le (.mul (4) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r34:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.v 1)) (.v 2))
private noncomputable def fg73r35:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 31))
private noncomputable def fg73r36:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r37:FQ.R:=.le (.add (.add (.v 4) (.v 2)) (.v 5)) (.k 1)
private noncomputable def fg73r38:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 3)) (.v 1))) (.mul (-2) (.k 128))
private noncomputable def fg73r39:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r40:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 31))
private noncomputable def fg73r41:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.v 3)) (.k 1)
private noncomputable def fg73r42:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (-2) (.k 128))
private noncomputable def fg73r43:FQ.R:=.le (.add (.add (.v 4) (.v 2)) (.v 3)) (.k 1)
private noncomputable def fg73r44:FQ.R:=.le (.sub (.v 5) (.v 4)) (.mul (2) (.k 31))
private noncomputable def fg73r45:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (-2) (.k 128))
private noncomputable def fg73r46:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r47:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r48:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r49:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r50:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r51:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r52:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def fg73r53:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 0)) (.k 1)) (.v 4)) (.v 5)) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r54:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r55:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r56:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r57:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r58:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 0)) (.mul (2) (.v 5)))
private noncomputable def fg73r59:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 0)))
private noncomputable def fg73r60:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r61:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fg73r62:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 4) (.v 1))) (.v 5))
private noncomputable def fg73r63:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 2)) (.v 6)) (.v 5)) (.v 4))
private noncomputable def fg73r64:FQ.R:=.eq (.v 3) (.mul (2) (.k 128))
private noncomputable def fg73r65:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 2))
private noncomputable def fg73r66:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r67:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r68:FQ.R:=.le (.sub (.mul (2) (.v 0)) (.mul (2) (.v 2))) (.v 4)
private noncomputable def fg73r69:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 0))) (.v 4)) (.v 3)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r70:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r71:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r72:FQ.R:=.le (.add (.v 2) (.v 7)) (.k 1)
private noncomputable def fg73r73:FQ.R:=.le (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 5)) (.v 0))
private noncomputable def fg73r74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 1)) (.v 0))) (.k 128)
private noncomputable def fg73r75:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r76:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r77:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r78:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r80:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r81:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r82:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r83:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r84:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r86:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r87:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r89:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r90:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r91:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r92:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r93:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.k 1)) (.v 3)) (.v 2)))) (.mul (2) (.v 6))
private noncomputable def fg73r94:FQ.R:=.le (.add (.v 4) (.v 7)) (.k 1)
private noncomputable def fg73r95:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.v 3)) (.v 2))
private noncomputable def fg73r96:FQ.R:=.le (.v 6) (.k 373)
private noncomputable def fg73r97:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 8)) (.v 2)) (.v 5))
private noncomputable def fg73r98:FQ.R:=.eq (.v 8) (.k 128)
private noncomputable def fg73r99:FQ.R:=.le (.sub (.v 5) (.v 3)) (.mul (2) (.k 42))
private noncomputable def fg73r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (6) (.k 128))
private noncomputable def fg73r101:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (257319011253087488) (.sub (.v 0) (.v 1))) (.mul (257319011253087488) (.v 1))) (.mul (-377127034153337600) (.v 2))) (.mul (68575634832811364) (.v 3))) (.mul (175014684848645276) (.sub (.v 4) (.v 5)))) (.mul (-243590319681456640) (.v 6))) (.mul (-40306468573463580) (.sub (.v 7) (.v 5)))) (.mul (6236055000412442) (.v 8))) (.mul (5664054078596608) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-67354108137590848) (.v 11))) (.mul (6825355986729767) (.v 12))) (.mul (10185319065043167) (.v 13))) (.mul (1467070342204794) (.v 14))) (.mul (10076617143365895) (.v 15))) (.k 0)
private noncomputable def fg73r102:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r103:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r104:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r105:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r106:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r107:FQ.R:=.le (.sub (.v 11) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r108:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r109:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r110:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r111:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r112:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r113:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r114:FQ.R:=.le (.sub (.v 11) (.k 2)) (.v 10)
private noncomputable def fg73r115:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 11) (.mul (2) (.v 5)))
private noncomputable def fg73r116:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def fg73r117:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fg73r118:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r119:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r120:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r121:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r122:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fg73r123:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def fg73r124:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fg73r125:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r126:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r127:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fg73r128:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r129:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r130:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r131:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r132:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r133:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r134:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 3)))
private noncomputable def fg73r135:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r136:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r137:FQ.R:=.le (.mul (128) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r138:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r139:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r140:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r141:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-3) (.k 128))
private noncomputable def fg73r142:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fg73r143:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r144:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r145:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r146:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r147:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r148:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 11))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r149:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r150:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fg73r151:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r152:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r153:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r154:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r155:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r156:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r157:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r158:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r159:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r161:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r162:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r163:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r164:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r165:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r166:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r168:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r169:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r170:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r171:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r172:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r173:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r174:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r175:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r176:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r177:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r178:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fg73r179:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r180:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r181:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r182:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r183:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (257319011253087488) (.sub (.v 0) (.v 1))) (.mul (257319011253087488) (.v 1))) (.mul (-377127034153337600) (.v 2))) (.mul (68575634832811364) (.v 3))) (.mul (175014684848645276) (.sub (.v 4) (.v 5)))) (.mul (-243590319681456640) (.v 6))) (.mul (-40306468573463580) (.sub (.v 7) (.v 5)))) (.mul (6236055000412442) (.v 8))) (.mul (377127034153337600) (.v 6))) (.mul (5664054078596608) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-67354108137590848) (.v 11))) (.mul (-105602190146982420) (.v 12))) (.mul (6825355986729767) (.v 13))) (.mul (10185319065043167) (.v 14))) (.mul (1467070342204794) (.v 15))) (.mul (10076617143365895) (.v 16))) (.k 0)
private noncomputable def fg73r184:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r185:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r186:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r187:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r188:FQ.R:=.le (.mul (-6) (.k 128)) (.v 16)
private noncomputable def fg73r189:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r190:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r191:FQ.R:=.eq (.v 12) (.k 128)
private noncomputable def fg73r192:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fg73r193:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def fg73r194:FQ.R:=.le (.mul (2) (.k 128)) (.v 14)
private noncomputable def fg73r195:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def fg73r196:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 8)
private noncomputable def fg73r197:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r198:FQ.R:=.le (.mul (3) (.k 128)) (.v 15)
private noncomputable def fg73r199:FQ.R:=.le (.mul (6) (.k 128)) (.v 16)
private noncomputable def fg73r200:FQ.R:=.le (.mul (4) (.k 128)) (.v 14)
private noncomputable def fg73r201:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r202:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r203:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fg73r204:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r205:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r206:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r207:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r208:FQ.R:=.le (.add (.k 91) (.k 1)) (.v 4)
private noncomputable def fg73r209:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r210:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r211:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r212:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r213:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r214:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r215:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r216:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r217:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fg73r218:FQ.R:=.le (.neg (.k 128)) (.v 15)
private noncomputable def fg73r219:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def fg73r220:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 14)
private noncomputable def fg73r221:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def fg73r222:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 15)
private noncomputable def fg73r223:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 12)) (.k 128))
private noncomputable def fg73r224:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r225:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def fg73r226:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fg73r227:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def fg73r228:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r229:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r230:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 17)) (.v 4))
private noncomputable def fg73r231:FQ.R:=.le (.mul (-3) (.k 128)) (.v 16)
private noncomputable def fg73r232:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r233:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def fg73r234:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r235:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r236:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r237:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r238:FQ.R:=.le (.v 4) (.k 91)
private noncomputable def fg73r239:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r240:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r241:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 11))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r242:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r244:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r245:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r246:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fg73r247:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r248:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def fg73r249:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r250:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r251:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def fg73r252:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r253:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r254:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r255:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r256:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r257:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fg73r258:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r259:FQ.R:=.eq (.v 12) (.mul (2) (.k 128))
private noncomputable def fg73r260:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r261:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r262:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fg73r263:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r264:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r265:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 8))
private noncomputable def fg73r266:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r267:FQ.R:=.eq (.v 12) (.mul (3) (.k 128))
private noncomputable def fg73r268:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 128))
private noncomputable def fg73r269:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r270:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r271:FQ.R:=.le (.mul (4) (.k 128)) (.v 12)
private noncomputable def fg73r272:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r273:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def fg73r274:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 14)
private noncomputable def fg73r275:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def fg73r276:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 128))) (.v 15)
private noncomputable def fg73r277:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def fg73r278:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 17) (.v 18))
private noncomputable def fg73r279:FQ.R:=.le (.sub (.v 17) (.v 18)) (.v 17)
private noncomputable def fg73r280:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def fg73r281:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r282:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r283:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def fg73r284:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fg73r285:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r286:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
private noncomputable def fg73r287:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r288:FQ.R:=.le (.mul (4) (.v 12)) (.v 17)
private noncomputable def fg73r289:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def fg73r290:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r291:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r292:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 128))) (.v 15)
private noncomputable def fg73r293:FQ.R:=.le (.sub (.v 19) (.k 128)) (.v 14)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r2,fg73r3],[1,2,1]⟩,⟨[fg73r4,fg73r5,fg73r6],[1,1,4]⟩,⟨[fg73r4,fg73r7,fg73r6],[1,1,4]⟩,⟨[fg73r8,fg73r9,fg73r10],[1,1,1]⟩,⟨[fg73r4,fg73r11,fg73r6],[1,1,4]⟩,⟨[fg73r12,fg73r13,fg73r1],[1,2,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r14,fg73r15],[1,1]⟩,⟨[fg73r16,fg73r17],[1,1]⟩,⟨[fg73r18,fg73r19],[-1,1]⟩,⟨[fg73r18,fg73r20],[-1,1]⟩,⟨[fg73r21,fg73r22],[1,1]⟩,⟨[fg73r23,fg73r24],[1,-1]⟩,⟨[fg73r23,fg73r25],[1,1]⟩,⟨[fg73r26,fg73r23],[-1,1]⟩,⟨[fg73r26,fg73r24],[1,-1]⟩,⟨[fg73r26,fg73r25],[1,1]⟩,⟨[fg73r27,fg73r28],[1,1]⟩,⟨[fg73r23,fg73r28],[1,1]⟩,⟨[fg73r24,fg73r25],[1,1]⟩,⟨[fg73r27,fg73r25],[1,1]⟩,⟨[fg73r23,fg73r29],[1,1]⟩,⟨[fg73r27,fg73r29],[1,1]⟩,⟨[fg73r24,fg73r29],[1,1]⟩,⟨[fg73r23,fg73r30],[1,1]⟩,⟨[fg73r27,fg73r30],[1,1]⟩,⟨[fg73r24,fg73r30],[1,1]⟩,⟨[fg73r31,fg73r32],[1,-1]⟩,⟨[fg73r32,fg73r33],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r34,fg73r35,fg73r36,fg73r37,fg73r38],[4,4,4,4,1]⟩,⟨[fg73r34,fg73r39,fg73r40,fg73r41,fg73r42],[4,4,4,4,1]⟩,⟨[fg73r34,fg73r39,fg73r43,fg73r44,fg73r45],[4,4,4,4,1]⟩,⟨[fg73r46,fg73r47,fg73r48,fg73r49,fg73r50,fg73r51],[1,1,1,2,-3,1]⟩,⟨[fg73r52,fg73r53,fg73r54,fg73r55,fg73r56,fg73r50],[1,1,1,2,-3,1]⟩,⟨[fg73r57,fg73r58,fg73r36,fg73r49,fg73r59,fg73r51],[-3,1,1,2,1,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 6 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r46,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66],[3,3,9,1,1,-6,-1,5]⟩]
private theorem fg73k4:WidePrice73.allOkay73 7 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r67,fg73r39,fg73r68,fg73r69,fg73r70,fg73r71,fg73r72,fg73r73,fg73r74],[4,1,1,1,2,51,43,2,-1]⟩,⟨[fg73r75,fg73r76,fg73r70,fg73r77,fg73r78,fg73r54,fg73r46,fg73r60,fg73r79],[2,4,1,1,1,2,51,43,-1]⟩,⟨[fg73r75,fg73r76,fg73r70,fg73r77,fg73r78,fg73r54,fg73r46,fg73r60,fg73r80],[2,4,1,1,1,2,51,43,1]⟩,⟨[fg73r81,fg73r82,fg73r66,fg73r83,fg73r70,fg73r84,fg73r39,fg73r85,fg73r86],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r46,fg73r13,fg73r87,fg73r88,fg73r70,fg73r89,fg73r90,fg73r91,fg73r92],[14,1,6,1,2,5,2,-1,2]⟩]
private theorem fg73k5:WidePrice73.allOkay73 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r93,fg73r71,fg73r94,fg73r95,fg73r96,fg73r97,fg73r98,fg73r49,fg73r99,fg73r100],[1,42,42,15,2,25,50,20,5,-10]⟩]
private theorem fg73k6:WidePrice73.allOkay73 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r101,fg73r102,fg73r46,fg73r103,fg73r54,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110,fg73r111,fg73r112],[1,-68575634832811364,148436907846812544,108882103406274944,110053605209575680,6236055000412442,134708216275181696,5664054078596608,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,141601351964915200]⟩,⟨[fg73r101,fg73r102,fg73r113,fg73r103,fg73r105,fg73r104,fg73r46,fg73r106,fg73r114,fg73r36,fg73r108,fg73r109,fg73r110,fg73r111,fg73r115],[1,-68575634832811364,55026802604787840,108882103406274944,79681413670393856,6236055000412442,148436907846812544,5664054078596608,141601351964915200,173149098720254720,6825355986729767,10185319065043167,1467070342204794,10076617143365895,74247243827324352]⟩,⟨[fg73r101,fg73r102,fg73r36,fg73r46,fg73r103,fg73r104,fg73r113,fg73r105,fg73r106,fg73r114,fg73r109,fg73r110,fg73r116,fg73r112,fg73r117],[1,-68575634832811364,24654611065606016,148436907846812544,108882103406274944,6236055000412442,55026802604787840,79681413670393856,5664054078596608,67354108137590848,10185319065043167,1467070342204794,10076617143365895,74247243827324352,6825355986729767]⟩,⟨[fg73r101,fg73r117,fg73r118,fg73r119,fg73r104,fg73r46,fg73r120,fg73r106,fg73r121,fg73r114,fg73r122,fg73r123,fg73r124,fg73r125,fg73r112,fg73r126],[3,20476067960189301,730770959044369920,404124648825545088,18708165001237326,771957033759262464,218935708615850624,16992162235789824,185188940209694464,202062324412772544,30555957195129501,4401211026614382,30229851430097685,107710601602974208,222741731481973056,131261013636483957]⟩,⟨[fg73r101,fg73r117,fg73r118,fg73r119,fg73r104,fg73r46,fg73r120,fg73r106,fg73r121,fg73r114,fg73r122,fg73r127,fg73r116,fg73r125,fg73r112,fg73r126],[3,20476067960189301,730770959044369920,404124648825545088,18708165001237326,771957033759262464,218935708615850624,16992162235789824,185188940209694464,202062324412772544,30555957195129501,4401211026614382,30229851430097685,107710601602974208,222741731481973056,131261013636483957]⟩,⟨[fg73r101,fg73r128,fg73r117,fg73r129,fg73r104,fg73r46,fg73r130,fg73r106,fg73r131,fg73r132,fg73r119,fg73r122,fg73r127,fg73r133,fg73r112,fg73r134],[1,243590319681456640,6825355986729767,67354108137590848,6236055000412442,13728691571630848,108882103406274944,5664054078596608,134708216275181696,377127034153337600,134708216275181696,10185319065043167,1467070342204794,10076617143365895,141601351964915200,33677054068795424]⟩,⟨[fg73r101,fg73r131,fg73r117,fg73r132,fg73r104,fg73r13,fg73r135,fg73r46,fg73r106,fg73r129,fg73r136,fg73r122,fg73r127,fg73r133,fg73r128,fg73r112,fg73r137],[3,404124648825545088,20476067960189301,695852688834913024,18708165001237326,108882103406274944,108882103406274944,445310723540437632,16992162235789824,202062324412772544,513006752231820032,30555957195129501,4401211026614382,30229851430097685,217764206812549888,424804055894745600,27220525851568736]⟩,⟨[fg73r101,fg73r132,fg73r128,fg73r117,fg73r104,fg73r46,fg73r115,fg73r106,fg73r114,fg73r119,fg73r122,fg73r127,fg73r133,fg73r130,fg73r36,fg73r134],[1,377127034153337600,243590319681456640,6825355986729767,6236055000412442,13728691571630848,74247243827324352,5664054078596608,141601351964915200,134708216275181696,10185319065043167,1467070342204794,10076617143365895,108882103406274944,13786271379467008,33677054068795424]⟩,⟨[fg73r101,fg73r115,fg73r36,fg73r117,fg73r132,fg73r104,fg73r13,fg73r135,fg73r46,fg73r106,fg73r114,fg73r136,fg73r122,fg73r127,fg73r133,fg73r128,fg73r137],[3,222741731481973056,41358814138401024,20476067960189301,695852688834913024,18708165001237326,108882103406274944,108882103406274944,445310723540437632,16992162235789824,424804055894745600,513006752231820032,30555957195129501,4401211026614382,30229851430097685,217764206812549888,27220525851568736]⟩,⟨[fg73r101,fg73r71,fg73r118,fg73r117,fg73r46,fg73r104,fg73r13,fg73r135,fg73r106,fg73r121,fg73r131,fg73r122,fg73r127,fg73r133,fg73r138,fg73r112,fg73r139],[1,256503376115910016,243590319681456640,6825355986729767,135523851412359168,6236055000412442,121795159840728320,121795159840728320,5664054078596608,134708216275181696,67354108137590848,10185319065043167,1467070342204794,10076617143365895,-488352141166214016,141601351964915200,33677054068795424]⟩,⟨[fg73r101,fg73r121,fg73r118,fg73r117,fg73r46,fg73r104,fg73r125,fg73r140,fg73r106,fg73r138,fg73r131,fg73r122,fg73r127,fg73r133,fg73r112,fg73r139],[1,134708216275181696,243590319681456640,6825355986729767,392027227528269184,6236055000412442,108882103406274944,134708216275181696,5664054078596608,-353643924891032320,67354108137590848,10185319065043167,1467070342204794,10076617143365895,141601351964915200,33677054068795424]⟩,⟨[fg73r101,fg73r118,fg73r119,fg73r104,fg73r46,fg73r120,fg73r106,fg73r121,fg73r114,fg73r108,fg73r122,fg73r127,fg73r133,fg73r125,fg73r112,fg73r141],[3,730770959044369920,404124648825545088,18708165001237326,771957033759262464,218935708615850624,16992162235789824,185188940209694464,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,107710601602974208,222741731481973056,101031162206386272]⟩,⟨[fg73r101,fg73r118,fg73r119,fg73r104,fg73r46,fg73r120,fg73r106,fg73r121,fg73r114,fg73r108,fg73r122,fg73r127,fg73r142,fg73r125,fg73r143,fg73r112],[3,730770959044369920,404124648825545088,18708165001237326,771957033759262464,218935708615850624,16992162235789824,185188940209694464,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,107710601602974208,131261013636483957,222741731481973056]⟩,⟨[fg73r101,fg73r118,fg73r119,fg73r104,fg73r46,fg73r120,fg73r106,fg73r121,fg73r114,fg73r108,fg73r122,fg73r123,fg73r124,fg73r125,fg73r126,fg73r112],[3,730770959044369920,404124648825545088,18708165001237326,771957033759262464,218935708615850624,16992162235789824,185188940209694464,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,107710601602974208,131261013636483957,222741731481973056]⟩,⟨[fg73r101,fg73r117,fg73r118,fg73r119,fg73r104,fg73r46,fg73r120,fg73r106,fg73r121,fg73r114,fg73r122,fg73r127,fg73r116,fg73r125,fg73r126,fg73r112],[3,20476067960189301,730770959044369920,404124648825545088,18708165001237326,771957033759262464,218935708615850624,16992162235789824,185188940209694464,202062324412772544,30555957195129501,4401211026614382,30229851430097685,107710601602974208,131261013636483957,222741731481973056]⟩]
private theorem fg73k7:WidePrice73.allOkay73 16 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r101,fg73r144,fg73r145,fg73r66,fg73r146,fg73r147,fg73r104,fg73r114,fg73r103,fg73r148,fg73r54,fg73r149,fg73r108,fg73r122,fg73r127,fg73r150,fg73r151],[3,5029266181478328,686579625121326464,78067675489215616,6893135689733504,84363355998117168,18708165001237326,424804055894745600,645810147865420800,11962896054311496,238306868760044416,78067675489215616,20476067960189301,30555957195129501,4401211026614382,30229851430097685,-221353348482506763]⟩,⟨[fg73r101,fg73r117,fg73r145,fg73r66,fg73r146,fg73r147,fg73r104,fg73r114,fg73r103,fg73r148,fg73r54,fg73r149,fg73r144,fg73r122,fg73r127,fg73r116,fg73r151],[3,20476067960189301,686579625121326464,78067675489215616,6893135689733504,84363355998117168,18708165001237326,424804055894745600,645810147865420800,11962896054311496,238306868760044416,78067675489215616,5029266181478328,30555957195129501,4401211026614382,30229851430097685,-221353348482506763]⟩,⟨[fg73r101,fg73r144,fg73r145,fg73r118,fg73r146,fg73r66,fg73r104,fg73r103,fg73r152,fg73r114,fg73r108,fg73r122,fg73r127,fg73r150,fg73r105,fg73r153,fg73r151],[9,37123621913662176,2497136508595388688,1085525630224012400,254882433536847360,282040215732933792,56124495003711978,477512165681267568,512455618453477360,1274412167684236800,61428203880567903,91667871585388503,13203633079843146,90689554290293055,420568863670006752,4617621597902432,-571707613489471649]⟩,⟨[fg73r101,fg73r153,fg73r154,fg73r118,fg73r105,fg73r131,fg73r104,fg73r155,fg73r36,fg73r70,fg73r108,fg73r122,fg73r127,fg73r150,fg73r46,fg73r112,fg73r151],[3,5664054078596608,581528743755672192,662975049524719104,234203026467646848,202062324412772544,18708165001237326,666489554934621312,64281404109748608,194727387340979072,20476067960189301,30555957195129501,4401211026614382,30229851430097685,326646310218824832,424804055894745600,-274694655644229931]⟩,⟨[fg73r101,fg73r156,fg73r105,fg73r54,fg73r103,fg73r104,fg73r145,fg73r157,fg73r131,fg73r36,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[1,2832027039298304,118790828373739072,25092794030626560,110639356111226048,6236055000412442,141015601063264832,13574384294841152,67354108137590848,102873440472296448,6825355986729767,10185319065043167,1467070342204794,10076617143365895,55469038982665344,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r159,fg73r103,fg73r152,fg73r104,fg73r145,fg73r66,fg73r70,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r154,fg73r112,fg73r151],[1,2832027039298304,189149267978319168,55469038982665344,6236055000412442,89654457785854016,21427134703249536,87160300261777728,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,28320270392983040,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r160,fg73r36,fg73r152,fg73r104,fg73r105,fg73r154,fg73r161,fg73r131,fg73r103,fg73r108,fg73r122,fg73r127,fg73r150,fg73r70,fg73r112,fg73r151],[5,13793553682686752,658877820823717760,1474121259591680,31180275002062210,666209451099813120,417472425618650240,366581513804768,336770540687954240,275871073653735040,34126779933648835,50926595325215835,7335351711023970,50383085716829475,148932982241010560,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r162,fg73r152,fg73r54,fg73r105,fg73r131,fg73r104,fg73r103,fg73r70,fg73r157,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r112,fg73r151],[1,2832027039298304,55469038982665344,137202373799257984,35587269899741056,99120946375440640,6236055000412442,193842914585224064,127441216768423680,42480405589474560,31766838237849792,6825355986729767,10185319065043167,1467070342204794,10076617143365895,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r163,fg73r152,fg73r36,fg73r104,fg73r70,fg73r103,fg73r54,fg73r105,fg73r131,fg73r108,fg73r122,fg73r127,fg73r150,fg73r154,fg73r112,fg73r151],[3,1416013519649152,166407116947996032,64281404109748608,18708165001237326,283202703929830400,496567932576723072,496567932576723072,234203026467646848,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,56640540785966080,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r164,fg73r131,fg73r154,fg73r103,fg73r54,fg73r104,fg73r70,fg73r36,fg73r152,fg73r108,fg73r122,fg73r127,fg73r150,fg73r105,fg73r112,fg73r151],[3,708006759824576,202062324412772544,28320270392983040,553208473362689152,609849014148655232,18708165001237326,339843244715796480,64281404109748608,166407116947996032,20476067960189301,30555957195129501,4401211026614382,30229851430097685,234203026467646848,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r165,fg73r66,fg73r70,fg73r103,fg73r104,fg73r105,fg73r166,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[5,3393596073710288,325055522654946880,796644821712326960,1122530942924042880,31180275002062210,336770540687954240,10766539122781232,336770540687954240,817637014001681600,34126779933648835,50926595325215835,7335351711023970,50383085716829475,209473273439120960,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r159,fg73r54,fg73r70,fg73r66,fg73r103,fg73r104,fg73r154,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r152,fg73r112,fg73r151],[1,2832027039298304,179308915571708032,176814758047631744,21427134703249536,278803725764173184,6236055000412442,28320270392983040,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,55469038982665344,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r165,fg73r167,fg73r70,fg73r66,fg73r104,fg73r105,fg73r103,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[5,3393596073710288,10766539122781232,150652474345453040,540386305110571520,31180275002062210,336770540687954240,691869378012793600,336770540687954240,171644666634807680,34126779933648835,50926595325215835,7335351711023970,50383085716829475,209473273439120960,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r154,fg73r161,fg73r66,fg73r152,fg73r104,fg73r54,fg73r103,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r70,fg73r112,fg73r151],[1,28320270392983040,2832027039298304,78067675489215616,55469038982665344,6236055000412442,9387293213809792,165522644192241024,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,6893135689733504,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r165,fg73r168,fg73r70,fg73r104,fg73r105,fg73r66,fg73r103,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r152,fg73r112,fg73r151],[1,1416013519649152,1416013519649152,9279556681074368,6236055000412442,9466488589586624,96921457292612032,165522644192241024,125241727685595072,57887619548004224,6825355986729767,10185319065043167,1467070342204794,10076617143365895,27148768589682304,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r169,fg73r66,fg73r70,fg73r103,fg73r104,fg73r105,fg73r165,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[65,21533078245562464,6809691183981805120,1689318688421358720,8563640349255067520,405343575026808730,4378017028943405120,54883288081014976,4378017028943405120,1370057536430001280,443648139137434855,662045739227805855,95359572243311610,654980114318783175,2507821772252947840,9204087877719488000,-2955171641577082265]⟩,⟨[fg73r101,fg73r163,fg73r103,fg73r152,fg73r104,fg73r54,fg73r154,fg73r70,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r66,fg73r112,fg73r151],[3,1416013519649152,496567932576723072,166407116947996032,18708165001237326,28161879641429376,56640540785966080,48999677462183552,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,234203026467646848,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r170,fg73r66,fg73r165,fg73r70,fg73r104,fg73r105,fg73r103,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[5,769038508770088,509624764759768000,4931673091250464,142962089257752160,31180275002062210,336770540687954240,691869378012793600,336770540687954240,171644666634807680,34126779933648835,50926595325215835,7335351711023970,50383085716829475,178711733088317440,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r164,fg73r70,fg73r154,fg73r103,fg73r104,fg73r54,fg73r152,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r66,fg73r112,fg73r151],[3,708006759824576,105640218248149632,28320270392983040,553208473362689152,18708165001237326,141442961213361536,166407116947996032,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,234203026467646848,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r165,fg73r171,fg73r118,fg73r103,fg73r104,fg73r46,fg73r129,fg73r121,fg73r131,fg73r108,fg73r122,fg73r127,fg73r150,fg73r172,fg73r112,fg73r151],[1,2832027039298304,304629838633079936,177188621864656256,52241562620308864,6236055000412442,263320934846906112,19626464613559040,95455287048063616,86980572751149888,6825355986729767,10185319065043167,1467070342204794,10076617143365895,84960811178949120,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r165,fg73r173,fg73r118,fg73r103,fg73r104,fg73r46,fg73r131,fg73r36,fg73r128,fg73r108,fg73r122,fg73r127,fg73r150,fg73r105,fg73r112,fg73r151],[1,2832027039298304,84960811178949120,3227476362356480,52241562620308864,6236055000412442,89359789344606336,67354108137590848,134708216275181696,39252929227118080,6825355986729767,10185319065043167,1467070342204794,10076617143365895,134708216275181696,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r174,fg73r152,fg73r131,fg73r103,fg73r104,fg73r157,fg73r118,fg73r54,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r66,fg73r112,fg73r151],[1,2832027039298304,19881769082924288,134708216275181696,193842914585224064,6236055000412442,42480405589474560,35587269899741056,66027833999775872,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,35587269899741056,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r175,fg73r131,fg73r105,fg73r70,fg73r104,fg73r145,fg73r166,fg73r66,fg73r103,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[5,1696798036855144,336770540687954240,336770540687954240,481150206738519080,31180275002062210,459722448106495120,12463337159636376,325055522654946880,730680416291753520,34126779933648835,50926595325215835,7335351711023970,50383085716829475,260377214544775280,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r154,fg73r159,fg73r118,fg73r54,fg73r70,fg73r104,fg73r66,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r103,fg73r112,fg73r151],[1,28320270392983040,2832027039298304,55469038982665344,179308915571708032,232283797030297088,6236055000412442,21427134703249536,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,278803725764173184,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r167,fg73r103,fg73r176,fg73r70,fg73r104,fg73r66,fg73r105,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[5,10766539122781232,691869378012793600,3393596073710288,235492376188210240,31180275002062210,540386305110571520,336770540687954240,336770540687954240,171644666634807680,34126779933648835,50926595325215835,7335351711023970,50383085716829475,209473273439120960,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r161,fg73r103,fg73r66,fg73r70,fg73r104,fg73r154,fg73r105,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r152,fg73r112,fg73r151],[1,2832027039298304,165522644192241024,10713567351624768,74247243827324352,6236055000412442,28320270392983040,67354108137590848,67354108137590848,144095509488991488,6825355986729767,10185319065043167,1467070342204794,10076617143365895,55469038982665344,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r175,fg73r168,fg73r70,fg73r54,fg73r104,fg73r103,fg73r66,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r152,fg73r112,fg73r151],[11,8496081117894912,22656216314386432,543108954071288704,471423740460687232,68596605004536862,2047311249258515584,858744430381371776,1481790379026998656,740895189513499328,75078915854027437,112038509715474837,16137773764252734,110842788577024845,525198617630369664,1557614871614067200,-500105970113044691]⟩,⟨[fg73r101,fg73r169,fg73r66,fg73r70,fg73r103,fg73r104,fg73r105,fg73r175,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[125,49853348638545504,14108789902999132480,4515227202679881600,16299667477548929920,779506875051555250,8419263517198856000,54883288081014976,8419263517198856000,2296982720328371840,853169498341220875,1273164883130395875,183383792775599250,1259577142920736875,6384796992023018240,17700168995614400000,-5683022387648235125]⟩,⟨[fg73r101,fg73r163,fg73r66,fg73r145,fg73r152,fg73r104,fg73r103,fg73r154,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r70,fg73r112,fg73r151],[3,1416013519649152,234203026467646848,14080939820714688,166407116947996032,18708165001237326,482486992756008384,56640540785966080,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,34918737641468864,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r170,fg73r66,fg73r70,fg73r103,fg73r104,fg73r105,fg73r175,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[5,958718243048952,555147900986695360,207453198912565920,691869378012793600,31180275002062210,336770540687954240,2655516279904096,336770540687954240,171644666634807680,34126779933648835,50926595325215835,7335351711023970,50383085716829475,250790032114285760,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r164,fg73r66,fg73r145,fg73r103,fg73r104,fg73r154,fg73r152,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r70,fg73r112,fg73r151],[3,708006759824576,234203026467646848,70721480606680768,482486992756008384,18708165001237326,28320270392983040,166407116947996032,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,34918737641468864,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r175,fg73r153,fg73r118,fg73r46,fg73r104,fg73r171,fg73r70,fg73r121,fg73r131,fg73r108,fg73r122,fg73r127,fg73r150,fg73r172,fg73r112,fg73r151],[75,166622388733655328,30519759475811648,18181411340861692800,27643859226779247360,467704125030933150,31599065074801674240,897848105799779680,10103116220638627200,5051558110319313600,511901699004732525,763898929878237525,110030275665359550,755746285752442125,12871994706555251520,10620101397368640000,-3257214635209882835]⟩]
private theorem fg73k8:WidePrice73.allOkay73 17 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r101,fg73r177,fg73r131,fg73r105,fg73r145,fg73r104,fg73r158,fg73r166,fg73r66,fg73r70,fg73r108,fg73r122,fg73r127,fg73r150,fg73r103,fg73r112,fg73r151],[15,6787192147420576,1010311622063862720,1010311622063862720,1328263403213831040,93540825006186630,832035584739980160,35693213442053984,1110910410913252160,1350126728188524320,102380339800946505,152779785975647505,22006055133071910,151149257150488425,2175073268506709120,2124020279473728000,-681962686517788215]⟩,⟨[fg73r101,fg73r177,fg73r167,fg73r66,fg73r70,fg73r104,fg73r105,fg73r103,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[15,6787192147420576,35693213442053984,1824774679754331840,536797324879116320,93540825006186630,1010311622063862720,2075608134038380800,1010311622063862720,514933999904423040,102380339800946505,152779785975647505,22006055133071910,151149257150488425,832035584739980160,2124020279473728000,-681962686517788215]⟩,⟨[fg73r101,fg73r161,fg73r70,fg73r66,fg73r154,fg73r104,fg73r105,fg73r103,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r152,fg73r112,fg73r151],[1,2832027039298304,74247243827324352,10713567351624768,28320270392983040,6236055000412442,67354108137590848,165522644192241024,67354108137590848,144095509488991488,6825355986729767,10185319065043167,1467070342204794,10076617143365895,55469038982665344,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r177,fg73r168,fg73r70,fg73r145,fg73r104,fg73r103,fg73r152,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r66,fg73r112,fg73r151],[5,4248040558947456,9912094637544064,103038324191337920,165069584999439680,31180275002062210,804144987926680640,277345194913326720,673541081375908480,336770540687954240,34126779933648835,50926595325215835,7335351711023970,50383085716829475,390338377446078080,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r169,fg73r103,fg73r70,fg73r66,fg73r104,fg73r105,fg73r177,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[5,1878590181160736,654297574389578880,163277523450032640,608258226584777280,31180275002062210,336770540687954240,2888594109527104,336770540687954240,96501059388378240,34126779933648835,50926595325215835,7335351711023970,50383085716829475,277345194913326720,708006759824576000,-227320895505929405]⟩,⟨[fg73r101,fg73r163,fg73r152,fg73r70,fg73r145,fg73r104,fg73r103,fg73r154,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r66,fg73r112,fg73r151],[3,1416013519649152,166407116947996032,34918737641468864,14080939820714688,18708165001237326,482486992756008384,56640540785966080,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,234203026467646848,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r170,fg73r103,fg73r70,fg73r66,fg73r104,fg73r105,fg73r177,fg73r131,fg73r54,fg73r108,fg73r122,fg73r127,fg73r150,fg73r158,fg73r112,fg73r151],[25,4461651680256748,3459346890063968000,924406552666905520,3041291132923886400,155901375010311050,1683852703439771200,17260855819376624,1683852703439771200,858223333174038400,170633899668244175,254632976626079175,36676758555119850,251915428584147375,1386725974566633600,3540033799122880000,-1136604477529647025]⟩,⟨[fg73r101,fg73r164,fg73r152,fg73r66,fg73r145,fg73r104,fg73r103,fg73r154,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r150,fg73r70,fg73r112,fg73r151],[3,708006759824576,166407116947996032,234203026467646848,70721480606680768,18708165001237326,482486992756008384,28320270392983040,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,34918737641468864,424804055894745600,-136392537303557643]⟩,⟨[fg73r101,fg73r177,fg73r153,fg73r118,fg73r46,fg73r104,fg73r171,fg73r70,fg73r121,fg73r131,fg73r108,fg73r122,fg73r127,fg73r150,fg73r172,fg73r112,fg73r151],[5,13885199061137944,183290756902384,1212094089390779520,1898464744696501600,31180275002062210,2328767523298318720,64484940073697960,673541081375908480,336770540687954240,34126779933648835,50926595325215835,7335351711023970,50383085716829475,969214572926120320,708006759824576000,-226404441721417485]⟩,⟨[fg73r101,fg73r117,fg73r66,fg73r118,fg73r146,fg73r145,fg73r104,fg73r103,fg73r152,fg73r114,fg73r153,fg73r122,fg73r127,fg73r116,fg73r105,fg73r112,fg73r151],[3,20476067960189301,32140702054874304,347404912663802176,84960811178949120,343584481001910912,18708165001237326,152983451574812160,73884637821041216,202062324412772544,5664054078596608,30555957195129501,4401211026614382,30229851430097685,202062324412772544,222741731481973056,-108072266910574603]⟩,⟨[fg73r101,fg73r144,fg73r145,fg73r66,fg73r146,fg73r147,fg73r104,fg73r114,fg73r103,fg73r148,fg73r54,fg73r149,fg73r108,fg73r122,fg73r127,fg73r178,fg73r179],[3,5029266181478328,686579625121326464,78067675489215616,6893135689733504,84363355998117168,18708165001237326,424804055894745600,645810147865420800,11962896054311496,238306868760044416,78067675489215616,20476067960189301,30555957195129501,4401211026614382,30229851430097685,-221353348482506763]⟩,⟨[fg73r101,fg73r144,fg73r145,fg73r118,fg73r146,fg73r66,fg73r104,fg73r103,fg73r152,fg73r114,fg73r108,fg73r122,fg73r127,fg73r178,fg73r105,fg73r153,fg73r179],[9,37123621913662176,2497136508595388688,1085525630224012400,254882433536847360,282040215732933792,56124495003711978,477512165681267568,512455618453477360,1274412167684236800,61428203880567903,91667871585388503,13203633079843146,90689554290293055,420568863670006752,4617621597902432,-571707613489471649]⟩,⟨[fg73r101,fg73r153,fg73r154,fg73r118,fg73r105,fg73r131,fg73r104,fg73r155,fg73r36,fg73r70,fg73r108,fg73r122,fg73r127,fg73r178,fg73r46,fg73r112,fg73r179],[3,5664054078596608,581528743755672192,662975049524719104,234203026467646848,202062324412772544,18708165001237326,666489554934621312,64281404109748608,194727387340979072,20476067960189301,30555957195129501,4401211026614382,30229851430097685,326646310218824832,424804055894745600,-274694655644229931]⟩,⟨[fg73r101,fg73r156,fg73r103,fg73r54,fg73r152,fg73r104,fg73r145,fg73r154,fg73r131,fg73r129,fg73r108,fg73r122,fg73r127,fg73r178,fg73r66,fg73r112,fg73r179],[1,2832027039298304,229430184484965120,80561833013291904,55469038982665344,6236055000412442,49373541279208064,28320270392983040,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,21427134703249536,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r165,fg73r105,fg73r118,fg73r103,fg73r104,fg73r46,fg73r131,fg73r36,fg73r128,fg73r108,fg73r122,fg73r127,fg73r178,fg73r154,fg73r112,fg73r179],[1,2832027039298304,134708216275181696,3227476362356480,52241562620308864,6236055000412442,4398978165657216,67354108137590848,134708216275181696,39252929227118080,6825355986729767,10185319065043167,1467070342204794,10076617143365895,84960811178949120,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r174,fg73r152,fg73r131,fg73r103,fg73r104,fg73r157,fg73r118,fg73r54,fg73r129,fg73r108,fg73r122,fg73r127,fg73r178,fg73r66,fg73r112,fg73r179],[1,2832027039298304,19881769082924288,134708216275181696,193842914585224064,6236055000412442,42480405589474560,35587269899741056,66027833999775872,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,35587269899741056,141601351964915200,-45464179101185881]⟩,⟨[fg73r101,fg73r175,fg73r153,fg73r118,fg73r46,fg73r104,fg73r105,fg73r131,fg73r36,fg73r70,fg73r108,fg73r122,fg73r127,fg73r178,fg73r154,fg73r112,fg73r179],[75,166622388733655328,30519759475811648,16574376238117977600,13164829417480280640,467704125030933150,5855075661691171200,5051558110319313600,1607035102743715200,5145888664747235680,511901699004732525,763898929878237525,110030275665359550,755746285752442125,12871994706555251520,10620101397368640000,-3257214635209882835]⟩,⟨[fg73r101,fg73r177,fg73r153,fg73r118,fg73r46,fg73r104,fg73r105,fg73r131,fg73r36,fg73r70,fg73r108,fg73r122,fg73r127,fg73r178,fg73r154,fg73r112,fg73r179],[5,13885199061137944,183290756902384,1104958415874531840,822114498254133600,31180275002062210,390338377446078080,336770540687954240,107135673516247680,347687644003528360,34126779933648835,50926595325215835,7335351711023970,50383085716829475,969214572926120320,708006759824576000,-226404441721417485]⟩,⟨[fg73r101,fg73r144,fg73r145,fg73r66,fg73r146,fg73r147,fg73r104,fg73r114,fg73r148,fg73r54,fg73r149,fg73r108,fg73r122,fg73r127,fg73r178,fg73r103,fg73r180],[3,5029266181478328,686579625121326464,78067675489215616,6893135689733504,84363355998117168,18708165001237326,424804055894745600,11962896054311496,238306868760044416,78067675489215616,20476067960189301,30555957195129501,4401211026614382,30229851430097685,645810147865420800,221353348482506763]⟩,⟨[fg73r101,fg73r153,fg73r66,fg73r118,fg73r146,fg73r145,fg73r104,fg73r103,fg73r152,fg73r114,fg73r108,fg73r122,fg73r127,fg73r178,fg73r105,fg73r112,fg73r180],[3,5664054078596608,32140702054874304,347404912663802176,84960811178949120,343584481001910912,18708165001237326,152983451574812160,73884637821041216,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,202062324412772544,222741731481973056,108072266910574603]⟩,⟨[fg73r101,fg73r128,fg73r148,fg73r136,fg73r117,fg73r46,fg73r104,fg73r181,fg73r114,fg73r149,fg73r132,fg73r122,fg73r127,fg73r133,fg73r182,fg73r112,fg73r139],[1,193842914585224064,5664054078596608,21427134703249536,6825355986729767,80468258903653248,6236055000412442,448725348122071424,90010324451977280,28320270392983040,348806763760354560,10185319065043167,1467070342204794,10076617143365895,6893135689733504,51591027512937920,28320270392983040]⟩,⟨[fg73r183,fg73r46,fg73r184,fg73r185,fg73r128,fg73r104,fg73r120,fg73r106,fg73r114,fg73r109,fg73r123,fg73r124,fg73r186,fg73r121,fg73r112,fg73r117],[1,365029612856061696,134708216275181696,351300921284430848,217764206812549888,6236055000412442,108882103406274944,5664054078596608,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,25826112868906752,74247243827324352,163814242403380972]⟩,⟨[fg73r183,fg73r135,fg73r187,fg73r185,fg73r46,fg73r104,fg73r13,fg73r184,fg73r106,fg73r121,fg73r114,fg73r109,fg73r123,fg73r124,fg73r188,fg73r70,fg73r112,fg73r117],[3,108882103406274944,3009325578528949,291728040009367936,224032011317985536,18708165001237326,108882103406274944,513006752231820032,16992162235789824,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,108882103406274944,222741731481973056,709206934022692804]⟩,⟨[fg73r183,fg73r135,fg73r151,fg73r46,fg73r104,fg73r13,fg73r185,fg73r184,fg73r106,fg73r121,fg73r114,fg73r109,fg73r123,fg73r124,fg73r188,fg73r70,fg73r112,fg73r117],[3,108882103406274944,3009325578528949,224032011317985536,18708165001237326,108882103406274944,291728040009367936,513006752231820032,16992162235789824,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,108882103406274944,222741731481973056,709206934022692804]⟩,⟨[fg73r183,fg73r106,fg73r135,fg73r184,fg73r185,fg73r46,fg73r104,fg73r13,fg73r117,fg73r121,fg73r114,fg73r109,fg73r110,fg73r124,fg73r188,fg73r70,fg73r112,fg73r179],[3,16992162235789824,108882103406274944,513006752231820032,291728040009367936,224032011317985536,18708165001237326,108882103406274944,709206934022692804,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,108882103406274944,222741731481973056,3009325578528949]⟩,⟨[fg73r183,fg73r106,fg73r135,fg73r184,fg73r185,fg73r46,fg73r104,fg73r13,fg73r117,fg73r121,fg73r114,fg73r109,fg73r123,fg73r124,fg73r188,fg73r70,fg73r112,fg73r189],[1,5664054078596608,28269166259347784,168996033691587378,105267548212533176,84708422367758342,6236055000412442,34287817416405682,232389877236192336,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,34287817416405682,74247243827324352,6018651157057898]⟩,⟨[fg73r183,fg73r185,fg73r190,fg73r191,fg73r192,fg73r193,fg73r13,fg73r106,fg73r114,fg73r136,fg73r109,fg73r121,fg73r194,fg73r195,fg73r135,fg73r54,fg73r196,fg73r112],[1,531026901747137728,-222475502426611492,99366135146569978,679463809593950272,1467070342204794,262781971000075072,5664054078596608,67354108137590848,397490187275256768,6825355986729767,134708216275181696,10185319065043167,10076617143365895,262781971000075072,1339735967869282112,6236055000412442,74247243827324352]⟩,⟨[fg73r183,fg73r190,fg73r197,fg73r70,fg73r132,fg73r191,fg73r66,fg73r46,fg73r106,fg73r107,fg73r109,fg73r198,fg73r199,fg73r200,fg73r201,fg73r196,fg73r112],[3,12037302314115796,54441051703137472,400610143415642880,1131381102460012800,298098405439709934,54441051703137472,41186074714892544,16992162235789824,202062324412772544,20476067960189301,4401211026614382,30229851430097685,30555957195129501,404124648825545088,18708165001237326,424804055894745600]⟩,⟨[fg73r183,fg73r135,fg73r190,fg73r121,fg73r191,fg73r13,fg73r46,fg73r185,fg73r106,fg73r138,fg73r107,fg73r109,fg73r198,fg73r199,fg73r200,fg73r202,fg73r196,fg73r112],[3,108882103406274944,12037302314115796,808249297651090176,298098405439709934,108882103406274944,845920866956080512,400610143415642880,16992162235789824,-1539020256695460096,202062324412772544,20476067960189301,4401211026614382,30229851430097685,30555957195129501,513006752231820032,18708165001237326,424804055894745600]⟩,⟨[fg73r183,fg73r190,fg73r197,fg73r70,fg73r115,fg73r46,fg73r191,fg73r36,fg73r185,fg73r106,fg73r114,fg73r109,fg73r198,fg73r199,fg73r200,fg73r202,fg73r196],[3,12037302314115796,54441051703137472,186360442012995200,222741731481973056,659560424943085312,298098405439709934,41358814138401024,214249701402647680,16992162235789824,424804055894745600,20476067960189301,4401211026614382,30229851430097685,30555957195129501,458565700528682560,18708165001237326]⟩,⟨[fg73r183,fg73r185,fg73r106,fg73r54,fg73r203,fg73r191,fg73r13,fg73r196,fg73r204,fg73r135,fg73r205,fg73r107,fg73r109,fg73r123,fg73r111,fg73r195,fg73r112,fg73r206],[1,133536714471880960,5664054078596608,277550647951834624,281973622318693504,99366135146569978,130285241908322816,6236055000412442,264993458183504512,130285241908322816,269416432550363392,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,141601351964915200,-22494693333714809]⟩,⟨[fg73r183,fg73r70,fg73r46,fg73r204,fg73r205,fg73r191,fg73r132,fg73r196,fg73r106,fg73r207,fg73r107,fg73r109,fg73r123,fg73r111,fg73r195,fg73r112,fg73r206],[1,133536714471880960,257319011253087488,134708216275181696,269416432550363392,99366135146569978,377127034153337600,6236055000412442,5664054078596608,108882103406274944,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,141601351964915200,10076617143365895]⟩]
private theorem fg73k9:WidePrice73.allOkay73 17 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r183,fg73r208,fg73r54,fg73r135,fg73r121,fg73r191,fg73r196,fg73r46,fg73r70,fg73r13,fg73r107,fg73r109,fg73r123,fg73r111,fg73r195,fg73r106,fg73r112,fg73r206],[3,513006752231820032,112396608816177152,108882103406274944,808249297651090176,298098405439709934,18708165001237326,445310723540437632,400610143415642880,108882103406274944,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,16992162235789824,424804055894745600,3009325578528949]⟩,⟨[fg73r183,fg73r185,fg73r115,fg73r114,fg73r203,fg73r191,fg73r13,fg73r196,fg73r204,fg73r135,fg73r36,fg73r106,fg73r109,fg73r123,fg73r111,fg73r195,fg73r54,fg73r206],[1,133536714471880960,74247243827324352,141601351964915200,281973622318693504,99366135146569978,130285241908322816,6236055000412442,264993458183504512,130285241908322816,13786271379467008,5664054078596608,6825355986729767,10185319065043167,1467070342204794,10076617143365895,277550647951834624,-22494693333714809]⟩,⟨[fg73r183,fg73r114,fg73r46,fg73r204,fg73r207,fg73r191,fg73r132,fg73r196,fg73r115,fg73r36,fg73r106,fg73r109,fg73r123,fg73r111,fg73r195,fg73r70,fg73r206],[1,141601351964915200,257319011253087488,134708216275181696,108882103406274944,99366135146569978,377127034153337600,6236055000412442,74247243827324352,13786271379467008,5664054078596608,6825355986729767,10185319065043167,1467070342204794,10076617143365895,133536714471880960,10076617143365895]⟩]
private theorem fg73k10:WidePrice73.allOkay73 17 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r183,fg73r187,fg73r209,fg73r46,fg73r135,fg73r54,fg73r104,fg73r13,fg73r70,fg73r210,fg73r106,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r186,fg73r112,fg73r117],[5,40133582286022112,513006752231820032,229177787002242688,352472423087731584,37261273816058368,31180275002062210,352472423087731584,667683572359404800,513006752231820032,28320270392983040,336770540687954240,865479175319551616,34126779933648835,50926595325215835,7335351711023970,50383085716829475,371236219136621760,498002553728727964]⟩,⟨[fg73r183,fg73r135,fg73r187,fg73r54,fg73r70,fg73r46,fg73r104,fg73r13,fg73r210,fg73r209,fg73r106,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112,fg73r117],[5,352472423087731584,90516668002851587,37261273816058368,667683572359404800,229177787002242688,31180275002062210,352472423087731584,513006752231820032,513006752231820032,28320270392983040,336770540687954240,865479175319551616,34126779933648835,50926595325215835,7335351711023970,50383085716829475,371236219136621760,498002553728727964]⟩,⟨[fg73r183,fg73r135,fg73r151,fg73r54,fg73r70,fg73r46,fg73r104,fg73r13,fg73r210,fg73r209,fg73r106,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112,fg73r117],[5,352472423087731584,90516668002851587,37261273816058368,667683572359404800,229177787002242688,31180275002062210,352472423087731584,513006752231820032,513006752231820032,28320270392983040,336770540687954240,865479175319551616,34126779933648835,50926595325215835,7335351711023970,50383085716829475,371236219136621760,498002553728727964]⟩,⟨[fg73r183,fg73r106,fg73r135,fg73r209,fg73r210,fg73r54,fg73r46,fg73r104,fg73r13,fg73r70,fg73r117,fg73r107,fg73r36,fg73r109,fg73r110,fg73r124,fg73r188,fg73r112,fg73r179],[5,28320270392983040,352472423087731584,513006752231820032,513006752231820032,37261273816058368,229177787002242688,31180275002062210,352472423087731584,667683572359404800,498002553728727964,336770540687954240,191938093943643136,34126779933648835,50926595325215835,7335351711023970,50383085716829475,708006759824576000,90516668002851587]⟩,⟨[fg73r183,fg73r115,fg73r135,fg73r209,fg73r114,fg73r54,fg73r46,fg73r104,fg73r13,fg73r70,fg73r117,fg73r36,fg73r106,fg73r109,fg73r110,fg73r124,fg73r188,fg73r210,fg73r179],[5,371236219136621760,352472423087731584,513006752231820032,708006759824576000,37261273816058368,229177787002242688,31180275002062210,352472423087731584,667683572359404800,498002553728727964,1607951613592795136,28320270392983040,34126779933648835,50926595325215835,7335351711023970,50383085716829475,513006752231820032,90516668002851587]⟩,⟨[fg73r183,fg73r211,fg73r209,fg73r210,fg73r185,fg73r46,fg73r212,fg73r213,fg73r196,fg73r128,fg73r36,fg73r114,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112,fg73r180],[1,5664054078596608,49683067573284989,55347121651881597,321779912501456003,403513247318048643,226533819922719229,12685864814225286,6236055000412442,169893279136753149,31333148680463095,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,74247243827324352,28472016865396057]⟩,⟨[fg73r183,fg73r212,fg73r211,fg73r185,fg73r210,fg73r46,fg73r104,fg73r184,fg73r117,fg73r152,fg73r121,fg73r114,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112,fg73r214],[1,176850752349434240,5664054078596608,139200768550477568,5664054078596608,223428260891146496,6236055000412442,112051999960795264,118501809774608108,114546157484871552,117716054039391872,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,74247243827324352,28472016865396057]⟩,⟨[fg73r183,fg73r211,fg73r209,fg73r210,fg73r185,fg73r213,fg73r128,fg73r212,fg73r196,fg73r46,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112,fg73r214],[1,5664054078596608,49683067573284989,55347121651881597,321779912501456003,12685864814225286,169893279136753149,226533819922719229,6236055000412442,403513247318048643,67354108137590848,31333148680463095,6825355986729767,10185319065043167,1467070342204794,10076617143365895,74247243827324352,28472016865396057]⟩,⟨[fg73r183,fg73r212,fg73r211,fg73r185,fg73r210,fg73r46,fg73r104,fg73r184,fg73r117,fg73r152,fg73r121,fg73r114,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112,fg73r215],[1,176850752349434240,5664054078596608,139200768550477568,5664054078596608,223428260891146496,6236055000412442,112051999960795264,118501809774608108,114546157484871552,117716054039391872,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,74247243827324352,28472016865396057]⟩,⟨[fg73r183,fg73r215,fg73r211,fg73r185,fg73r36,fg73r212,fg73r213,fg73r128,fg73r210,fg73r196,fg73r209,fg73r46,fg73r114,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112],[1,28472016865396057,5664054078596608,321779912501456003,31333148680463095,226533819922719229,12685864814225286,169893279136753149,55347121651881597,6236055000412442,49683067573284989,403513247318048643,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,74247243827324352]⟩,⟨[fg73r183,fg73r135,fg73r190,fg73r46,fg73r216,fg73r104,fg73r13,fg73r185,fg73r106,fg73r121,fg73r114,fg73r109,fg73r217,fg73r218,fg73r219,fg73r220,fg73r70,fg73r112,fg73r117],[3,108882103406274944,12037302314115796,224032011317985536,256503376115910016,18708165001237326,108882103406274944,291728040009367936,16992162235789824,404124648825545088,202062324412772544,20476067960189301,225947418920780515,4401211026614382,30229851430097685,30555957195129501,108882103406274944,222741731481973056,709206934022692804]⟩,⟨[fg73r183,fg73r135,fg73r190,fg73r46,fg73r216,fg73r104,fg73r13,fg73r185,fg73r106,fg73r121,fg73r114,fg73r109,fg73r221,fg73r117,fg73r195,fg73r222,fg73r70,fg73r112,fg73r194],[3,108882103406274944,12037302314115796,224032011317985536,256503376115910016,18708165001237326,108882103406274944,291728040009367936,16992162235789824,404124648825545088,202062324412772544,20476067960189301,252102165089295634,709206934022692804,30229851430097685,4401211026614382,108882103406274944,222741731481973056,30555957195129501]⟩,⟨[fg73r183,fg73r190,fg73r185,fg73r135,fg73r191,fg73r220,fg73r13,fg73r223,fg73r192,fg73r106,fg73r131,fg73r129,fg73r109,fg73r216,fg73r222,fg73r195,fg73r54,fg73r196,fg73r112],[1,-23730408788983108,133536714471880960,64036877362446688,52756577517578134,10185319065043167,64036877362446688,87720157411566231,83228528681065120,5664054078596608,134708216275181696,67354108137590848,6825355986729767,99372546818814192,1467070342204794,10076617143365895,12557189768330112,6236055000412442,141601351964915200]⟩,⟨[fg73r183,fg73r224,fg73r190,fg73r128,fg73r223,fg73r191,fg73r220,fg73r13,fg73r152,fg73r135,fg73r106,fg73r109,fg73r216,fg73r222,fg73r195,fg73r114,fg73r225,fg73r196,fg73r112],[3,404124648825545088,12037302314115796,227546516727887744,535624537965931445,158269732552734402,30555957195129501,108882103406274944,695852688834913024,108882103406274944,16992162235789824,20476067960189301,570581706187675328,4401211026614382,30229851430097685,202062324412772544,628156660143530624,18708165001237326,222741731481973056]⟩,⟨[fg73r183,fg73r190,fg73r128,fg73r225,fg73r191,fg73r220,fg73r13,fg73r152,fg73r106,fg73r223,fg73r224,fg73r109,fg73r216,fg73r222,fg73r195,fg73r135,fg73r114,fg73r196,fg73r112],[3,12037302314115796,227546516727887744,628156660143530624,158269732552734402,30555957195129501,108882103406274944,695852688834913024,16992162235789824,535624537965931445,404124648825545088,20476067960189301,570581706187675328,4401211026614382,30229851430097685,108882103406274944,202062324412772544,18708165001237326,222741731481973056]⟩,⟨[fg73r183,fg73r226,fg73r190,fg73r70,fg73r132,fg73r227,fg73r104,fg73r46,fg73r106,fg73r114,fg73r109,fg73r216,fg73r222,fg73r195,fg73r220,fg73r224,fg73r117,fg73r112],[1,108882103406274944,40306468573463580,133536714471880960,377127034153337600,55701718730342887,6236055000412442,122610794977905792,5664054078596608,67354108137590848,6825355986729767,67354108137590848,1467070342204794,10076617143365895,10185319065043167,134708216275181696,163814242403380972,74247243827324352]⟩,⟨[fg73r183,fg73r135,fg73r190,fg73r129,fg73r227,fg73r104,fg73r13,fg73r46,fg73r185,fg73r106,fg73r121,fg73r131,fg73r109,fg73r216,fg73r222,fg73r195,fg73r220,fg73r117,fg73r112],[3,108882103406274944,12037302314115796,54441051703137472,221546207894166133,18708165001237326,108882103406274944,332914114724260480,400610143415642880,16992162235789824,295242545419270144,256503376115910016,20476067960189301,256503376115910016,4401211026614382,30229851430097685,30555957195129501,709206934022692804,424804055894745600]⟩,⟨[fg73r183,fg73r228,fg73r54,fg73r114,fg73r210,fg73r185,fg73r135,fg73r104,fg73r13,fg73r229,fg73r117,fg73r230,fg73r106,fg73r109,fg73r110,fg73r124,fg73r188,fg73r112,fg73r179],[3,448430679680823744,967360160130685568,202062324412772544,134708216275181696,400610143415642880,390855725724968448,18708165001237326,390855725724968448,262781971000075072,478173804109566276,-397490187275256768,16992162235789824,20476067960189301,30555957195129501,4401211026614382,30229851430097685,222741731481973056,143996136737875701]⟩,⟨[fg73r183,fg73r54,fg73r230,fg73r135,fg73r70,fg73r46,fg73r104,fg73r13,fg73r210,fg73r117,fg73r106,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r231,fg73r112,fg73r232],[5,37261273816058368,-513006752231820032,352472423087731584,667683572359404800,229177787002242688,31180275002062210,352472423087731584,513006752231820032,498002553728727964,28320270392983040,336770540687954240,865479175319551616,34126779933648835,50926595325215835,7335351711023970,50383085716829475,371236219136621760,90516668002851587]⟩,⟨[fg73r183,fg73r13,fg73r230,fg73r135,fg73r70,fg73r46,fg73r104,fg73r54,fg73r106,fg73r210,fg73r114,fg73r36,fg73r109,fg73r110,fg73r218,fg73r233,fg73r117,fg73r112,fg73r234],[5,352472423087731584,-513006752231820032,352472423087731584,667683572359404800,229177787002242688,31180275002062210,37261273816058368,28320270392983040,513006752231820032,336770540687954240,865479175319551616,34126779933648835,50926595325215835,7335351711023970,50383085716829475,498002553728727964,371236219136621760,90516668002851587]⟩,⟨[fg73r183,fg73r54,fg73r135,fg73r235,fg73r229,fg73r230,fg73r104,fg73r13,fg73r106,fg73r117,fg73r185,fg73r210,fg73r107,fg73r109,fg73r123,fg73r111,fg73r195,fg73r112,fg73r206],[3,1102068376405867264,390855725724968448,896861359361647488,576504434405717120,-845920866956080512,18708165001237326,390855725724968448,16992162235789824,1375035163471213764,400610143415642880,269416432550363392,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,424804055894745600,143996136737875701]⟩,⟨[fg73r183,fg73r185,fg73r230,fg73r46,fg73r135,fg73r236,fg73r106,fg73r104,fg73r138,fg73r13,fg73r117,fg73r205,fg73r107,fg73r109,fg73r123,fg73r111,fg73r195,fg73r112,fg73r206],[5,667683572359404800,-513006752231820032,896861359361647488,352472423087731584,-513006752231820032,28320270392983040,31180275002062210,-191938093943643136,352472423087731584,498002553728727964,1347082162751816960,336770540687954240,34126779933648835,50926595325215835,7335351711023970,50383085716829475,708006759824576000,90516668002851587]⟩,⟨[fg73r183,fg73r230,fg73r135,fg73r237,fg73r54,fg73r104,fg73r238,fg73r185,fg73r117,fg73r13,fg73r224,fg73r107,fg73r109,fg73r123,fg73r111,fg73r195,fg73r106,fg73r112,fg73r206],[1,-281973622318693504,130285241908322816,281973622318693504,277550647951834624,6236055000412442,298953786453882496,133536714471880960,458345054490404588,130285241908322816,269416432550363392,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,5664054078596608,141601351964915200,47998712245958567]⟩,⟨[fg73r183,fg73r54,fg73r135,fg73r114,fg73r229,fg73r230,fg73r104,fg73r13,fg73r106,fg73r117,fg73r115,fg73r36,fg73r185,fg73r109,fg73r123,fg73r111,fg73r195,fg73r235,fg73r206],[1,277550647951834624,130285241908322816,141601351964915200,281973622318693504,-281973622318693504,6236055000412442,130285241908322816,5664054078596608,458345054490404588,74247243827324352,13786271379467008,133536714471880960,6825355986729767,10185319065043167,1467070342204794,10076617143365895,298953786453882496,47998712245958567]⟩,⟨[fg73r183,fg73r239,fg73r196,fg73r230,fg73r185,fg73r114,fg73r191,fg73r240,fg73r241,fg73r242,fg73r70,fg73r210,fg73r109,fg73r110,fg73r124,fg73r231,fg73r46,fg73r243],[3,11055220181343840,18708165001237326,1268108368876998656,741042725013934720,424804055894745600,1152694832277353710,420405077729088384,5936942054445984,78067675489215616,164933307309745664,78067675489215616,20476067960189301,30555957195129501,4401211026614382,30229851430097685,458690068710123648,-221353348482506763]⟩,⟨[fg73r183,fg73r210,fg73r244,fg73r245,fg73r229,fg73r230,fg73r104,fg73r117,fg73r246,fg73r152,fg73r131,fg73r54,fg73r109,fg73r110,fg73r124,fg73r231,fg73r112,fg73r243],[3,134708216275181696,1458027412678837632,3316664968773318144,2454700298863668736,-1131381102460012800,18708165001237326,1945955634479078340,16992162235789824,2144097791598412800,202062324412772544,2605452318092419328,20476067960189301,30555957195129501,4401211026614382,30229851430097685,424804055894745600,-51431726124608523]⟩,⟨[fg73r183,fg73r247,fg73r230,fg73r132,fg73r248,fg73r185,fg73r191,fg73r249,fg73r196,fg73r131,fg73r129,fg73r109,fg73r110,fg73r124,fg73r231,fg73r250,fg73r112,fg73r243],[31,262781971000075072,8257221877799138432,8630984625596024704,349978265563655296,3059953433157440896,19594793945141946182,5629402167798387712,193317705012785702,4175954704530632576,2087977352265316288,211586035588622777,315744891016338177,45479180608348614,312375131444342745,4549717452327518848,4389641910912371200,-3159280879955038791]⟩,⟨[fg73r183,fg73r230,fg73r70,fg73r132,fg73r250,fg73r191,fg73r196,fg73r251,fg73r46,fg73r131,fg73r129,fg73r109,fg73r110,fg73r124,fg73r231,fg73r249,fg73r112,fg73r243],[1,54441051703137472,268244930747062656,377127034153337600,189149267978319168,208248238552844922,6236055000412442,5664054078596608,257319011253087488,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,54441051703137472,141601351964915200,-17143908708202841]⟩,⟨[fg73r183,fg73r247,fg73r230,fg73r242,fg73r138,fg73r46,fg73r191,fg73r185,fg73r196,fg73r121,fg73r131,fg73r109,fg73r110,fg73r124,fg73r231,fg73r236,fg73r112,fg73r243],[3,8496081117894912,200736050274957568,465753504659663744,-1536367708419830144,349978265563655296,699570505989625070,400610143415642880,18708165001237326,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,115775239096008448,424804055894745600,-136392537303557643]⟩,⟨[fg73r183,fg73r252,fg73r196,fg73r229,fg73r240,fg73r191,fg73r46,fg73r253,fg73r132,fg73r131,fg73r129,fg73r109,fg73r110,fg73r124,fg73r231,fg73r230,fg73r112,fg73r243],[9,25488243353684736,56124495003711978,96422106164622912,953512690526342976,2098711517968875210,161565467408643776,378604462208627392,4282512636662360512,1212373946476635264,606186973238317632,61428203880567903,91667871585388503,13203633079843146,90689554290293055,2509233531877558656,1274412167684236800,-409177611910672929]⟩,⟨[fg73r183,fg73r254,fg73r54,fg73r196,fg73r230,fg73r240,fg73r255,fg73r191,fg73r70,fg73r131,fg73r129,fg73r109,fg73r110,fg73r124,fg73r231,fg73r185,fg73r112,fg73r243],[3,16992162235789824,183118556854869888,18708165001237326,1580379070833861120,576540428707519616,234203026467646848,1152694832277353710,576540428707519616,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,1314499659314882688,424804055894745600,-221353348482506763]⟩,⟨[fg73r183,fg73r254,fg73r70,fg73r54,fg73r255,fg73r230,fg73r191,fg73r196,fg73r240,fg73r131,fg73r129,fg73r109,fg73r110,fg73r124,fg73r231,fg73r185,fg73r112,fg73r243],[3,16992162235789824,576540428707519616,183118556854869888,234203026467646848,1580379070833861120,1152694832277353710,18708165001237326,576540428707519616,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,1314499659314882688,424804055894745600,-221353348482506763]⟩]
private theorem fg73k11:WidePrice73.allOkay73 18 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r183,fg73r239,fg73r196,fg73r230,fg73r185,fg73r114,fg73r191,fg73r240,fg73r241,fg73r242,fg73r70,fg73r210,fg73r109,fg73r123,fg73r124,fg73r188,fg73r46,fg73r215],[3,11055220181343840,18708165001237326,1268108368876998656,741042725013934720,424804055894745600,1152694832277353710,420405077729088384,5936942054445984,78067675489215616,164933307309745664,78067675489215616,20476067960189301,30555957195129501,4401211026614382,30229851430097685,458690068710123648,221353348482506763]⟩,⟨[fg73r183,fg73r247,fg73r230,fg73r46,fg73r249,fg73r70,fg73r191,fg73r196,fg73r54,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r242,fg73r112,fg73r215],[3,8496081117894912,200736050274957568,65143361244020864,115775239096008448,284834904319634432,699570505989625070,18708165001237326,268531959794608384,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,349978265563655296,424804055894745600,136392537303557643]⟩,⟨[fg73r183,fg73r252,fg73r196,fg73r229,fg73r240,fg73r191,fg73r46,fg73r253,fg73r132,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r230,fg73r112,fg73r215],[9,25488243353684736,56124495003711978,96422106164622912,953512690526342976,2098711517968875210,161565467408643776,378604462208627392,4282512636662360512,1212373946476635264,606186973238317632,61428203880567903,91667871585388503,13203633079843146,90689554290293055,2509233531877558656,1274412167684236800,409177611910672929]⟩,⟨[fg73r183,fg73r254,fg73r54,fg73r70,fg73r230,fg73r240,fg73r191,fg73r255,fg73r196,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r185,fg73r112,fg73r215],[3,16992162235789824,183118556854869888,576540428707519616,1580379070833861120,576540428707519616,1152694832277353710,234203026467646848,18708165001237326,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,1314499659314882688,424804055894745600,221353348482506763]⟩,⟨[fg73r183,fg73r254,fg73r54,fg73r196,fg73r255,fg73r70,fg73r191,fg73r230,fg73r240,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r185,fg73r112,fg73r215],[3,16992162235789824,183118556854869888,18708165001237326,234203026467646848,576540428707519616,1152694832277353710,1580379070833861120,576540428707519616,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,1314499659314882688,424804055894745600,221353348482506763]⟩,⟨[fg73r183,fg73r239,fg73r196,fg73r70,fg73r185,fg73r230,fg73r191,fg73r114,fg73r241,fg73r242,fg73r240,fg73r210,fg73r109,fg73r123,fg73r124,fg73r188,fg73r46,fg73r256],[3,11055220181343840,18708165001237326,164933307309745664,741042725013934720,1268108368876998656,1152694832277353710,424804055894745600,5936942054445984,78067675489215616,420405077729088384,78067675489215616,20476067960189301,30555957195129501,4401211026614382,30229851430097685,458690068710123648,221353348482506763]⟩,⟨[fg73r183,fg73r247,fg73r230,fg73r54,fg73r249,fg73r70,fg73r191,fg73r196,fg73r46,fg73r242,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r112,fg73r256],[3,8496081117894912,200736050274957568,268531959794608384,115775239096008448,284834904319634432,699570505989625070,18708165001237326,65143361244020864,349978265563655296,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,424804055894745600,136392537303557643]⟩,⟨[fg73r183,fg73r252,fg73r46,fg73r196,fg73r229,fg73r191,fg73r240,fg73r253,fg73r132,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r230,fg73r112,fg73r256],[9,25488243353684736,161565467408643776,56124495003711978,96422106164622912,2098711517968875210,953512690526342976,378604462208627392,4282512636662360512,1212373946476635264,606186973238317632,61428203880567903,91667871585388503,13203633079843146,90689554290293055,2509233531877558656,1274412167684236800,409177611910672929]⟩,⟨[fg73r183,fg73r254,fg73r240,fg73r70,fg73r230,fg73r255,fg73r191,fg73r54,fg73r196,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r185,fg73r112,fg73r256],[3,16992162235789824,576540428707519616,576540428707519616,1580379070833861120,234203026467646848,1152694832277353710,183118556854869888,18708165001237326,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,1314499659314882688,424804055894745600,221353348482506763]⟩,⟨[fg73r183,fg73r254,fg73r54,fg73r196,fg73r255,fg73r70,fg73r191,fg73r230,fg73r240,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r188,fg73r185,fg73r112,fg73r256],[3,16992162235789824,183118556854869888,18708165001237326,234203026467646848,576540428707519616,1152694832277353710,1580379070833861120,576540428707519616,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,1314499659314882688,424804055894745600,221353348482506763]⟩,⟨[fg73r183,fg73r210,fg73r230,fg73r70,fg73r257,fg73r54,fg73r258,fg73r13,fg73r46,fg73r135,fg73r106,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r233,fg73r112,fg73r259],[5,513006752231820032,-513006752231820032,667683572359404800,-31180275002062210,37261273816058368,90516668002851587,352472423087731584,229177787002242688,352472423087731584,28320270392983040,336770540687954240,865479175319551616,34126779933648835,50926595325215835,7335351711023970,50383085716829475,371236219136621760,-529182828730790174]⟩,⟨[fg73r183,fg73r135,fg73r46,fg73r210,fg73r257,fg73r230,fg73r70,fg73r13,fg73r106,fg73r259,fg73r54,fg73r114,fg73r36,fg73r109,fg73r110,fg73r124,fg73r233,fg73r112,fg73r260],[5,352472423087731584,229177787002242688,513006752231820032,-31180275002062210,-513006752231820032,667683572359404800,352472423087731584,28320270392983040,-529182828730790174,37261273816058368,336770540687954240,865479175319551616,34126779933648835,50926595325215835,7335351711023970,50383085716829475,371236219136621760,90516668002851587]⟩,⟨[fg73r183,fg73r239,fg73r257,fg73r46,fg73r211,fg73r70,fg73r240,fg73r242,fg73r185,fg73r259,fg73r114,fg73r210,fg73r109,fg73r123,fg73r124,fg73r233,fg73r230,fg73r261],[9,37123621913662176,-56124495003711978,535003415083856544,13852864793707296,365506517187968896,1067275126075363008,252673512859256576,2103070013496340928,2867028932300549834,1274412167684236800,280379242446671168,61428203880567903,91667871585388503,13203633079843146,90689554290293055,3120917110141436032,553237127097861921]⟩,⟨[fg73r183,fg73r247,fg73r230,fg73r262,fg73r257,fg73r185,fg73r259,fg73r244,fg73r242,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r233,fg73r263,fg73r112,fg73r261],[7,19824189275088128,651955555921105280,2004615370603570176,-43652385002887094,388283272878657408,1999474057868200406,453713663170224000,449473075756120448,942957513926271872,471478756963135936,47777491907108369,71297233455302169,10269492395433558,70536320003561265,1453901054764957312,991209463754406400,318249253708301167]⟩,⟨[fg73r183,fg73r247,fg73r249,fg73r46,fg73r257,fg73r264,fg73r244,fg73r259,fg73r230,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r233,fg73r185,fg73r112,fg73r261],[1,2832027039298304,55540796244551776,391358926611715552,-6236055000412442,174989132781827648,41380661048060256,349849590517760122,125241727685595072,134708216275181696,67354108137590848,6825355986729767,10185319065043167,1467070342204794,10076617143365895,335746373105277344,141601351964915200,45464179101185881]⟩,⟨[fg73r183,fg73r252,fg73r257,fg73r259,fg73r229,fg73r240,fg73r46,fg73r253,fg73r132,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r233,fg73r230,fg73r112,fg73r261],[9,25488243353684736,-56124495003711978,2098711517968875210,96422106164622912,953512690526342976,161565467408643776,378604462208627392,4282512636662360512,1212373946476635264,606186973238317632,61428203880567903,91667871585388503,13203633079843146,90689554290293055,2509233531877558656,1274412167684236800,409177611910672929]⟩,⟨[fg73r183,fg73r254,fg73r240,fg73r54,fg73r230,fg73r255,fg73r259,fg73r257,fg73r185,fg73r70,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r233,fg73r112,fg73r261],[3,16992162235789824,576540428707519616,183118556854869888,1580379070833861120,234203026467646848,1152694832277353710,-18708165001237326,1314499659314882688,576540428707519616,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,424804055894745600,221353348482506763]⟩,⟨[fg73r183,fg73r254,fg73r257,fg73r70,fg73r255,fg73r185,fg73r230,fg73r259,fg73r54,fg73r240,fg73r131,fg73r129,fg73r109,fg73r123,fg73r124,fg73r233,fg73r112,fg73r261],[3,16992162235789824,-18708165001237326,576540428707519616,234203026467646848,1314499659314882688,1580379070833861120,1152694832277353710,183118556854869888,576540428707519616,404124648825545088,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,424804055894745600,221353348482506763]⟩,⟨[fg73r183,fg73r210,fg73r265,fg73r70,fg73r266,fg73r54,fg73r230,fg73r13,fg73r46,fg73r135,fg73r106,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r233,fg73r112,fg73r267],[15,1539020256695460096,31180275002062210,2003050717078214400,271550004008554761,111783821448175104,-1539020256695460096,1057417269263194752,687533361006728064,1057417269263194752,84960811178949120,1010311622063862720,2596437525958654848,102380339800946505,152779785975647505,22006055133071910,151149257150488425,1113708657409865280,-1556368211190308312]⟩,⟨[fg73r183,fg73r106,fg73r265,fg73r46,fg73r210,fg73r229,fg73r230,fg73r70,fg73r13,fg73r185,fg73r267,fg73r107,fg73r135,fg73r109,fg73r110,fg73r218,fg73r233,fg73r112,fg73r268],[15,84960811178949120,31180275002062210,767687633502196096,1347082162751816960,191938093943643136,-1539020256695460096,1922896444582746368,1057417269263194752,80154272495468032,-1556368211190308312,1010311622063862720,1057417269263194752,102380339800946505,152779785975647505,22006055133071910,151149257150488425,2124020279473728000,271550004008554761]⟩,⟨[fg73r183,fg73r115,fg73r265,fg73r46,fg73r210,fg73r70,fg73r230,fg73r242,fg73r13,fg73r114,fg73r135,fg73r36,fg73r106,fg73r109,fg73r110,fg73r218,fg73r233,fg73r54,fg73r267],[3,222741731481973056,6236055000412442,282333341005908152,162977382534529480,400610143415642880,-162977382534529480,181033336005703174,102863452249217046,424804055894745600,102863452249217046,530290961741989464,16992162235789824,20476067960189301,30555957195129501,4401211026614382,30229851430097685,167183433094197560,-21620304628936584]⟩,⟨[fg73r183,fg73r269,fg73r267,fg73r46,fg73r240,fg73r185,fg73r230,fg73r211,fg73r70,fg73r196,fg73r242,fg73r210,fg73r114,fg73r109,fg73r123,fg73r124,fg73r233,fg73r112],[3,85416050596188171,427695910216987886,190709012332506240,182514806428030848,593777318970422912,429828365244700672,16992162235789824,6339793109040640,18708165001237326,100723891803602048,134708216275181696,202062324412772544,20476067960189301,30555957195129501,4401211026614382,30229851430097685,222741731481973056]⟩,⟨[fg73r183,fg73r210,fg73r230,fg73r70,fg73r46,fg73r270,fg73r240,fg73r13,fg73r185,fg73r135,fg73r106,fg73r114,fg73r36,fg73r109,fg73r123,fg73r124,fg73r233,fg73r112,fg73r271],[3,253494050537381067,18055953471173694,24693568492730918,658249915928820114,18708165001237326,90516668002851587,102863452249217046,466433242925763549,102863452249217046,16992162235789824,202062324412772544,356357502786598113,20476067960189301,30555957195129501,4401211026614382,30229851430097685,222741731481973056,9148194628111700]⟩]
private theorem fg73k12:WidePrice73.allOkay73 18 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r183,fg73r190,fg73r70,fg73r135,fg73r229,fg73r272,fg73r104,fg73r13,fg73r185,fg73r46,fg73r106,fg73r210,fg73r114,fg73r109,fg73r273,fg73r218,fg73r219,fg73r274,fg73r112,fg73r117],[15,1086200016034219044,1249355363206837888,1057417269263194752,865479175319551616,384755064173865024,93540825006186630,1057417269263194752,753695353871376512,1441228714878104576,84960811178949120,673541081375908480,1010311622063862720,102380339800946505,231975278198217519,22006055133071910,151149257150488425,152779785975647505,1113708657409865280,1494007661186183892]⟩,⟨[fg73r183,fg73r190,fg73r70,fg73r135,fg73r229,fg73r272,fg73r104,fg73r13,fg73r185,fg73r46,fg73r106,fg73r210,fg73r114,fg73r109,fg73r275,fg73r117,fg73r195,fg73r276,fg73r112,fg73r194],[15,1086200016034219044,1249355363206837888,1057417269263194752,865479175319551616,384755064173865024,93540825006186630,1057417269263194752,753695353871376512,1441228714878104576,84960811178949120,673541081375908480,1010311622063862720,102380339800946505,362749009040793114,1494007661186183892,151149257150488425,22006055133071910,1113708657409865280,152779785975647505]⟩,⟨[fg73r183,fg73r190,fg73r70,fg73r135,fg73r229,fg73r277,fg73r104,fg73r13,fg73r185,fg73r46,fg73r106,fg73r210,fg73r114,fg73r109,fg73r117,fg73r272,fg73r276,fg73r195,fg73r274,fg73r112],[15,1086200016034219044,1249355363206837888,1057417269263194752,865479175319551616,209969223065145609,93540825006186630,1057417269263194752,753695353871376512,1441228714878104576,84960811178949120,673541081375908480,1010311622063862720,102380339800946505,1494007661186183892,384755064173865024,22006055133071910,151149257150488425,152779785975647505,1113708657409865280]⟩,⟨[fg73r183,fg73r278,fg73r190,fg73r191,fg73r192,fg73r54,fg73r193,fg73r13,fg73r136,fg73r241,fg73r224,fg73r114,fg73r109,fg73r185,fg73r194,fg73r195,fg73r279,fg73r135,fg73r196,fg73r112],[1,28320270392983040,-202651313151523364,99366135146569978,619991241768685888,1587351401899371456,1467070342204794,356238863296919104,377665998000168640,5664054078596608,78067675489215616,90010324451977280,6825355986729767,539522982865032640,10185319065043167,10076617143365895,28320270392983040,356238863296919104,6236055000412442,51591027512937920]⟩,⟨[fg73r183,fg73r190,fg73r70,fg73r135,fg73r229,fg73r272,fg73r191,fg73r13,fg73r185,fg73r46,fg73r106,fg73r210,fg73r114,fg73r109,fg73r66,fg73r196,fg73r199,fg73r276,fg73r274,fg73r112],[3,105256417572099484,25903901371878928,155491661035266788,5120456611793836,34957168221743883,18441059665758870,155491661035266788,374706242043763952,680188292697226052,16992162235789824,134708216275181696,202062324412772544,20476067960189301,279958964086860812,18708165001237326,30229851430097685,4401211026614382,30555957195129501,222741731481973056]⟩,⟨[fg73r183,fg73r135,fg73r190,fg73r46,fg73r216,fg73r185,fg73r13,fg73r196,fg73r106,fg73r121,fg73r114,fg73r109,fg73r280,fg73r223,fg73r222,fg73r220,fg73r70,fg73r281,fg73r112,fg73r282],[3,108882103406274944,12037302314115796,224032011317985536,196043673255714646,291728040009367936,108882103406274944,18708165001237326,16992162235789824,404124648825545088,202062324412772544,20476067960189301,30229851430097685,161086505033970763,4401211026614382,30555957195129501,108882103406274944,60459702860195370,222741731481973056,83569078888047078]⟩,⟨[fg73r183,fg73r283,fg73r70,fg73r220,fg73r284,fg73r285,fg73r46,fg73r13,fg73r185,fg73r196,fg73r106,fg73r286,fg73r114,fg73r109,fg73r135,fg73r222,fg73r287,fg73r190,fg73r112,fg73r282],[15,92329291235831241,1249355363206837888,60450494739816264,865479175319551616,384755064173865024,1441228714878104576,1057417269263194752,753695353871376512,93540825006186630,84960811178949120,673541081375908480,1010311622063862720,102380339800946505,1057417269263194752,22006055133071910,151149257150488425,1086200016034219044,1113708657409865280,1956865651135695486]⟩,⟨[fg73r183,fg73r135,fg73r283,fg73r46,fg73r222,fg73r185,fg73r13,fg73r70,fg73r196,fg73r106,fg73r114,fg73r109,fg73r288,fg73r190,fg73r202,fg73r280,fg73r201,fg73r281,fg73r112,fg73r282],[3,108882103406274944,30555957195129501,438131638044873876,4401211026614382,315802644637599528,108882103406274944,84807498778043352,18708165001237326,16992162235789824,202062324412772544,20476067960189301,4401211026614382,12037302314115796,190025022098656748,30229851430097685,202062324412772544,60459702860195370,222741731481973056,83569078888047078]⟩]
private theorem fg73k13:WidePrice73.allOkay73 19 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r183,fg73r190,fg73r70,fg73r135,fg73r229,fg73r272,fg73r46,fg73r13,fg73r185,fg73r196,fg73r106,fg73r210,fg73r114,fg73r109,fg73r289,fg73r218,fg73r110,fg73r274,fg73r290,fg73r112,fg73r282],[15,1086200016034219044,1249355363206837888,1057417269263194752,865479175319551616,82456549872888174,1441228714878104576,1057417269263194752,753695353871376512,93540825006186630,84960811178949120,673541081375908480,1010311622063862720,102380339800946505,151149257150488425,22006055133071910,70323236102759331,82456549872888174,302298514300976850,1113708657409865280,1587548486192370522]⟩,⟨[fg73r183,fg73r196,fg73r190,fg73r216,fg73r284,fg73r291,fg73r135,fg73r13,fg73r70,fg73r185,fg73r46,fg73r114,fg73r109,fg73r287,fg73r106,fg73r66,fg73r292,fg73r286,fg73r293,fg73r112,fg73r282],[3,18708165001237326,105256417572099484,60459702860195370,5120456611793836,34957168221743883,155491661035266788,155491661035266788,25903901371878928,374706242043763952,559268886976835312,202062324412772544,20476067960189301,30229851430097685,16992162235789824,159039558366470072,4401211026614382,134708216275181696,30555957195129501,222741731481973056,223397751775022610]⟩,⟨[fg73r183,fg73r196,fg73r190,fg73r216,fg73r284,fg73r291,fg73r135,fg73r13,fg73r70,fg73r185,fg73r46,fg73r114,fg73r109,fg73r222,fg73r106,fg73r293,fg73r289,fg73r286,fg73r220,fg73r112,fg73r282],[21,130957155008661282,1372953156470576676,184658582471662482,990080546481377284,483259515101912289,1406520743979807660,1406520743979807660,1453643776534913072,1350627227374587088,2165447066806676392,1414436270889407808,143332475721325107,30808477186300674,118945135650528768,60041595080544699,211608960010683795,942957513926271872,153850105285361808,1559192120373811392,2518021612623978702]⟩]
private theorem fg73k14:WidePrice73.allOkay73 20 fg73c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Psi73psidx301a0n0Y1:JRulesB72 .d .psi 128 ⟨257319011253087488,257319011253087488,-377127034153337600,68575634832811364,175014684848645276,-243590319681456640,-40306468573463580,0,6236055000412442,377127034153337600,5664054078596608,-67354108137590848,-105602190146982420,6825355986729767,10185319065043167,1467070342204794,0⟩ 10076617143365895 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ ∧ -4*128≤yW) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 0 ζ z0x0 h.q.hi erz h.q.hv.1 h.q.hc ezr h.pay.pos d1x0 h.cz z0x1 z0x2 d0x3 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 1 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos bone un h.cz z0x1 z0x2 d0x3 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 2 ζ z0x0 un h.q.hi erz h.q.hc re ezr h.pay.pos bone z0x1 z0x2 d0x4 bzero d0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 0 hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 h.so z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 0 ζ d0x1 hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av h.cz h.q.hL h.q.hX d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 1 ζ d2x1 hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av d0x1 h.q.hL h.q.hX d2x2 z0x0
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 2 ζ d2x1 hz.hw ez az h.q.hr h.q.hc erz h.q.hv.2 bone h.cz h.q.hL h.q.hX d1x1 ezr d0x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 3 ζ d0x0 h.limit ez ezr d2x0 h.q.hc d2x1 un h.q.he.1 h.cz h.q.hL h.q.hX d1x1 h.q.hi bzero z0x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d3x0 d2x1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 4 ζ d2x3 ezr h.q.hv.1 erz h.q.hc hz.hw d2x2 d2x0 un h.cz h.q.hL h.q.hX d1x1 d3x0 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 5 ζ d3x0 erz h.q.hv.2 h.q.hc hz.hw h.q.hr h.q.he.1 d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.limit bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 6 ζ d3x0 un h.q.hv.2 h.q.hc ezr h.limit d3x1 d2x0 erz h.cz h.q.hL h.q.hX d1x1 h.q.he.1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 7 ζ d3x0 h.q.hv.2 h.q.hv.1 ezr d2x0 h.q.hc erz h.q.he.1 d2x2 ut h.cz h.q.hL h.q.hX d1x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 8 ζ d3x0 h.q.hv.2 un h.q.hc h.q.he.1 erz h.q.hv.1 ezr d2x0 h.cz h.q.hL h.q.hX d1x1 h.limit bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 9 ζ d3x0 d2x0 h.limit erz h.q.hv.1 h.q.hc h.q.he.1 un h.q.hv.2 h.cz h.q.hL h.q.hX d1x1 ezr bzero z0x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 1 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 10 ζ d2x3 h.q.hr h.q.he.1 erz h.q.hc ezr d5x0 d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d6x0 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 11 ζ d6x0 h.q.hv.1 h.q.he.1 h.q.hr erz h.q.hc h.limit d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hv.2 bzero z0x0
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 12 ζ d2x3 d5x1 h.q.he.1 h.q.hr h.q.hc ezr erz d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d6x0 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 13 ζ h.limit d6x1 h.q.hr h.q.hv.2 h.q.hc h.q.hv.1 erz d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.he.1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 14 ζ d2x3 d5x0 h.q.he.1 h.q.hc ezr h.q.hr erz d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hv.2 bzero z0x0
        ·rcases alignedPay with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 15 ζ d5x0 h.q.hr h.q.he.1 erz h.q.hc ezr d2x3 d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d6x0 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 16 ζ d6x0 erz h.q.hv.2 h.q.hc h.q.hv.1 h.limit h.q.he.1 d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hr bzero z0x0
        ·rcases alignedPay with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 17 ζ d5x0 h.q.hr d2x3 h.q.he.1 h.q.hc ezr erz d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d6x0 bzero z0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 18 ζ d6x0 h.q.he.1 h.limit erz h.q.hc h.q.hv.1 h.q.hv.2 d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hr bzero z0x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 19 ζ d2x3 vr ez erz h.q.hc h.q.hi ut uv d2x0 h.cz h.q.hL h.q.hX d1x1 d4x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 20 ζ d2x3 d3x0 ez erz h.q.hc h.q.hi d2x0 un h.q.he.2 h.cz h.q.hL h.q.hX d1x1 ezr bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 21 ζ d2x3 h.q.hv.2 d2x0 erz h.q.hc d2x2 ez h.q.hv.1 ut h.cz h.q.hL h.q.hX d1x1 h.q.hr bzero z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 22 ζ d2x3 d2x0 ezr h.q.he.1 h.q.hc hz.hw d4x0 h.q.hr erz h.cz h.q.hL h.q.hX d1x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 23 ζ h.limit d5x0 ez h.q.hv.1 h.q.he.1 h.q.hc h.q.hr d2x0 ut h.cz h.q.hL h.q.hX d1x1 erz bzero z0x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 24 ζ d4x1 erz d4x0 h.q.he.1 h.q.hc h.q.hr ezr d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 25 ζ d5x1 erz h.q.hr h.q.he.1 h.q.hc h.limit ezr d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 h.q.hv.2 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 26 ζ d2x3 d4x0 h.q.he.1 h.q.hv.1 h.q.hc erz h.q.hr d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hv.2 bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 27 ζ d4x0 h.q.hr h.q.he.1 erz h.q.hc ezr d2x3 d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 28 ζ d5x0 h.q.hr hz.hw h.q.hv.2 h.q.hc erz h.limit d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.he.1 bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 29 ζ d4x0 h.q.hr h.q.he.1 erz h.q.hc ezr d2x3 d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 30 ζ d5x0 h.q.hr hz.hw erz h.q.hc h.limit h.q.hv.2 d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.he.1 bzero z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 31 ζ d2x3 d0x0 ez h.q.hi h.q.hc vr h.q.he.1 uv d2x0 h.cz h.q.hL h.q.hX d1x1 d3x1 bzero z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 0 ζ d2x3 d2x0 ezr hz.hw h.q.hc d5x0 d4x0 h.q.hr h.q.he.1 h.cz h.q.hL h.q.hX d1x1 erz bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 23 ζ h.limit d5x0 ez h.q.hv.1 h.q.he.1 h.q.hc h.q.hr d2x0 ut h.cz h.q.hL h.q.hX d1x1 erz bzero z0x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 1 ζ d2x3 d4x1 h.q.hr h.q.he.1 h.q.hc ezr erz d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 2 ζ d5x1 h.q.he.1 h.q.hr h.limit h.q.hc ezr erz d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 h.q.hv.2 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 3 ζ d2x3 d4x0 h.q.he.1 hz.hw h.q.hc erz h.q.hv.2 d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hr bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 4 ζ d4x0 erz h.q.he.1 h.q.hr h.q.hc ezr d2x3 d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 5 ζ d5x0 h.q.hv.2 h.q.he.1 hz.hw h.q.hc erz h.limit d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hr bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 6 ζ d4x0 erz h.q.he.1 h.q.hr h.q.hc ezr d2x3 d2x0 h.q.hv.1 h.cz h.q.hL h.q.hX d1x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 7 ζ d5x0 h.q.hv.2 h.q.hr hz.hw h.q.hc erz h.limit d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.he.1 bzero z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 8 ζ d2x3 d0x0 ez h.q.hi h.q.hc vr h.q.he.1 uv d2x0 h.cz h.q.hL h.q.hX d1x1 d3x1 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 9 ζ d1x1 h.q.hr ez az hz.hw h.q.hc erz h.q.hv.2 bone d0x0 h.q.hL h.q.hX d1x2 ezr bzero z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 1 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 10 ζ d0x1 hz.hw h.q.hr az d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av h.cz h.q.hL h.q.hX d2x1 z0x0
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 11 ζ d2x1 hz.hw ez az h.q.hr h.q.hc erz h.q.hv.2 bone h.cz h.q.hL h.q.hX d1x1 ezr d0x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 12 ζ d0x0 h.limit ez ezr d2x0 h.q.hc d2x1 un h.q.he.1 h.cz h.q.hL h.q.hX d1x1 h.q.hi bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 13 ζ d2x3 erz h.q.hv.1 h.q.hv.2 h.q.hc hz.hw h.limit d2x0 ut h.cz h.q.hL h.q.hX d1x1 h.q.hr bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 14 ζ d2x3 ezr ez erz h.q.hc h.q.hi d2x0 un h.q.he.2 h.cz h.q.hL h.q.hX d1x1 h.limit bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 15 ζ d2x3 h.q.hv.2 d2x0 erz h.q.hc d2x2 ez h.q.hv.1 ut h.cz h.q.hL h.q.hX d1x1 h.q.hr bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 16 ζ d2x3 d0x0 ez h.q.hi h.q.hc ezr d2x0 un h.q.he.1 h.cz h.q.hL h.q.hX d1x1 h.limit bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 17 ζ d2x3 d0x0 ez h.q.hi h.q.hc ezr d2x0 un h.q.he.1 h.cz h.q.hL h.q.hX d1x1 h.limit bzero z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k5 2 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 18 ζ d0x1 hz.hw h.q.hr az d0x0 h.q.hc bone d1x1 h.q.hv.1 av h.cz h.q.hL h.q.hX d2x1 erz z0x0
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 19 ζ d0x0 h.q.hr ez az hz.hw h.q.hc erz h.q.hv.2 bone h.cz h.q.hL h.q.hX d1x1 ezr bzero z0x0
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|d0x0
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 3 ζ d0x0 ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL d1x1 d1x2 kz bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 4 ζ d0x0 ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL h.q.hX d1x2 kz bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f6 fg73k3 0 kwz d4x0 h.q.hv.1 ez d1x0)
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 5 ζ h.q.he.2 d0x0 ut h.q.hc h.q.hi h.q.hK h.pay.pos d3x0 d2x0 kwz h.q.hL h.q.hX d1x1 bzero d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 6 ζ d3x0 d0x0 d2x0 h.q.hc h.b0 h.so h.q.hi h.pay.pos ut d4x0 h.q.hL h.q.hX d1x1 h.q.he.2 bzero d5x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k3 1 kwz h.q.hv.1 d5x0 ez d1x0)
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d3x0 d4x0 d6x0)
         ·rcases splitMultiple53 hb0 (by decide) (-3) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 7 ζ d2x0 h.q.he.2 d0x0 h.q.hc h.q.hi d6x0 h.pay.pos bone kwz h.q.hL h.q.hX d1x1 h.q.hK un d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 8 ζ d6x0 un d0x0 d2x0 h.q.hc h.b0 h.so h.q.hi h.pay.pos bone d5x0 h.q.hL h.q.hX d1x1 h.q.he.2 d7x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d5x0)
        ·rcases splitGap53 h.q.hp (by decide) (31) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f6 fg73k3 2 kwz h.q.hv.1 ez d6x0 d1x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 20 ζ h.q.he.2 d5x1 d6x0 d0x0 h.q.hi h.q.hc d4x4 bone av d2x0 h.q.hL h.q.hX d1x1 d4x0 bzero d1x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 9 ζ d3x0 ez d0x0 h.q.hi h.q.hc h.b0 h.so h.pay.pos uv d2x4 h.q.hL h.q.hX d1x1 d2x0 bzero d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 10 ζ uv ez d0x0 h.q.hi h.q.hc kz d3x1 h.pay.pos d2x0 d2x4 h.q.hL h.q.hX d1x1 bzero d1x0
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 11 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.cz h.q.hL h.q.hX d1x1 kz bzero d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 12 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.cz h.q.hL h.q.hX d0x2 kz d0x0 bzero
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 13 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.cz h.q.hL d1x1 d1x2 kz z0x0 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 14 ζ d1x1 ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL h.q.hX d1x2 kz z0x0 bzero
    ·exact False.elim (WidePrice73.f3 fg73k2 3 d0x0 d1x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 4 d0x0 z0x0)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 21 ζ h.q.hi d0x0 ie h.q.he.2 h.q.hc uk h.pay.pos bone h.cz h.q.hL h.q.hX d1x1 uv bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 22 ζ h.so z0x0 ie h.q.hi h.q.hc h.b0 d0x0 h.pay.pos uv bone h.cz h.q.hL h.q.hX d1x2 h.q.he.1 bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 0 ζ z0x0 d0x0 h.q.hi h.so h.q.hv.1 h.q.hc h.b0 h.q.he.1 av h.pay.pos bone un h.cz h.q.hL h.q.hX d1x1 bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 1 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos bone un h.cz h.q.hL h.q.hX d1x2 bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 23 ζ h.so z0x0 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pos uv bone h.cz h.q.hL h.q.hX d1x2 h.q.he.1 bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 9 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 2 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos bone un h.cz h.q.hL h.q.hX d1x2 bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 9 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d1x0 z0x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x1 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 24 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg uv bone h.cz d1x1 h.q.hX d2x2 h.q.he.1 bzero d1x0
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d1x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 6 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x1 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 25 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg uv bone h.cz h.q.hL h.q.hX d2x1 h.q.he.1 bzero ef
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d1x0 z0x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x1 z0x0)
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 3 ζ h.pay.pos h.so d0x0 av h.q.hv.1 h.q.hi h.q.hc h.b0 h.q.he.1 hg d3x0 un h.cz d1x1 h.q.hX d2x2 bzero d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 4 ζ d3x0 h.so d0x0 bone h.q.hv.1 h.q.hi h.q.hc h.b0 h.q.he.1 hg un h.pay.pos h.cz d1x1 h.q.hX d2x2 av d1x0
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d1x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 6 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x1 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 5 ζ h.pay.floor d0x0 av ie h.q.hi hw her cm h.q.he.2 un bone h.cz h.q.hL h.q.hX d2x1 bzero d1x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 14 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 15 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 16 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 6 ζ hw h.pay.floor ie av h.q.hi h.q.hc d0x0 hg h.q.hv.2 uv bone h.cz h.q.hL h.q.hX d1x1 bzero z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 14 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 15 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 16 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 7 ζ h.pay.floor d0x0 av ie her h.q.he.2 hw cm h.q.hi bone un h.cz h.q.hL h.q.hX d1x1 bzero z0x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 17 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 18 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 19 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 8 ζ hw h.pay.floor ie av h.q.hi h.q.hc d0x0 hg h.q.hv.2 uv bone h.cz h.q.hL h.q.hX d1x1 bzero z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 17 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 18 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 19 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 9 ζ z0x0 h.pay.floor ie un hw her h.q.he.2 av cm d0x0 h.q.hi bone h.cz h.q.hL h.q.hX d1x1 bzero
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
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pos av bone h.cz wax0 hX d3x1 lmu bzero hg
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 10 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz wax0 hX d4x1 lmu h.q.he.1 bzero hg
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 wax0 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 1 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pos av bone h.cz wax0 hg d3x3 xmu bzero wax1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 11 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz wax0 hg d4x3 xmu h.q.he.1 bzero wax1
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 wax0 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 2 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 ie h.q.hi h.pay.pos av bone h.cz hg d0x0 xmu d3x3 lmu bzero
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      rcases step53 k (21) with d6x0|d6x0
      ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 12 ζ hk ie h.so g0x0 lmu h.b0 d1x0 d6x0 h.pay.pos d7x0 ut h.cz d0x0 xmu d4x3 h.q.hv.1 cm bzero
       ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d7x0 d8x0)
        ·rcases step53 a (5) with d9x0|d9x0
         ·rcases splitGap53 h.q.hp (by decide) (31) with d10x0|d10x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 13 ζ um hk h.q.he.2 d1x0 g0x0 lmu h.b0 h.q.hv.2 h.so h.pay.pos h.cz d0x0 xmu d4x3 bone d10x0 cm bzero
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 26 ζ ie hk g0x0 d6x0 wax2 h.b0 h.pay.pos bone d10x0 h.cz uv wax1 d4x3 h.so h.q.hv.1 cm bzero
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
          ·exact False.elim (WidePrice73.f2 fg73k1 3 ay d9x0 d10x0)
          ·rcases splitGap53 h.q.hp (by decide) (31) with d11x0|d11x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 14 ζ hk h.q.he.2 d11x0 g0x0 lmu h.b0 h.q.hv.2 h.pay.pos d1x0 um h.cz d0x0 xmu d4x3 h.so bone cm bzero
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 3 ζ d10x0 hk g0x0 d6x0 h.q.hv.1 wax2 h.b0 d11x0 d8x1 um bone h.cz ie wax1 d4x3 ya h.so cm bzero
      ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 15 ζ d6x0 hk h.q.he.1 d7x0 wax0 h.q.hc h.q.hi h.pay.pos bone h.cz d0x0 xmu d4x3 lmu um hg bzero
       ·have vr:=hv d7x0
        exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 16 ζ h.so hk ut wax0 h.q.hc h.b0 h.q.hi ie h.pay.pos uv d7x4 h.cz d0x0 xmu d4x3 lmu hg bzero
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact False.elim (WidePrice73.f2 fg73k1 4 d1x1 wax0 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 4 ζ hk h.q.he.1 h.so h.q.ha d0x0 g0x0 h.b0 ie h.q.hi h.pay.pos av bone h.cz h.q.hr cm d3x2 xmu lmu bzero
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 27 ζ hk h.q.hs h.q.he.1 d6x0 g0x0 h.q.hr h.q.hi h.pay.pos d5x0 h.cz wax1 d3x2 wax0 ur cm bzero
      ·have vr:=hv d6x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 28 ζ h.so hk uv g0x0 h.b0 h.q.hi ie h.pay.pos d6x0 d5x0 h.cz wax1 d3x2 wax0 rv cm bzero
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 29 ζ hk h.q.hs h.q.he.1 d5x0 h.q.hi g0x0 un ie h.pay.pos bone h.cz wax1 d3x2 wax0 rv cm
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm h.pay.pos av bone h.cz y2 hX hL lmu3 d1x0 bzero g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 1 ζ cm hk d1x0 h.q.ha d0x0 h.so h.b0 h.q.he.1 ie h.q.hi bone h.cz y2 h.pay.pos h.q.hr xmu3 av lmu3 bzero g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 2 ζ cm hk d0x0 h.q.ha d2x0 h.so h.b0 h.q.he.1 ie h.q.hi bone h.cz xmu3 h.pay.pos lmu2 y2 av lmu3 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 5 ζ h.so hk h.q.hi d0x0 ie h.b0 cm h.pay.pos uv bone h.cz y2 d1x0 xmu3 lmu3 h.q.he.1 d2x0 bzero g0x0
    ·rcases nu2 with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 6 ζ d1x0 h.q.he.1 lmu2 h.q.ha d2x0 h.q.hi h.b0 ie cm h.pay.pos av bone h.cz h.so xmu2 y2 hk bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 7 ζ h.so d1x0 h.q.hi xmu3 ie h.b0 h.q.he.1 cm h.pay.pos bone h.cz d1x1 hk rv y2 ur d2x0 bzero g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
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
  ·have fresh73:4*(k-r+w)≤2*128 ∨ 4*(k-r+w)=3*128 ∧ -3*128≤yW ∨ 4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k5 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k5 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 17 ζ hw h.q.hv.1 bone av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos h.cz wax1 h.q.hX d0x2 bzero wax0
   ·rcases fresh73 with d0x0|⟨d0x0,d0x1⟩|d0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 20 d0x0 wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 18 ζ h.q.hv.1 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.b0 av hg h.pay.pos bone un h.cz h.q.hL h.q.hX d0x1 bzero wax0
    ·exact False.elim (WidePrice73.f3 fg73k2 21 wax0 d0x0)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 19 ζ h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.q.hv.1 h.pay.pos av bone un h.cz wax1 wax2 d1x3 hg bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (89) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 20 ζ h.q.hv.1 h.so d2x0 h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg ie av d1x0 h.cz h.q.hL wax1 d0x2 bzero wax0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 30 ζ ie h.pay.pos h.q.hv.1 d5x0 g0x0 h.b0 cm d2x0 h.so d3x0 d1x0 h.cz h.q.hL wax1 d0x2 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 31 ζ h.q.he.1 h.q.hi d2x0 d3x0 g0x0 d4x0 cm h.pay.pos d5x0 d1x0 h.cz h.q.hL wax1 d0x2 bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 21 ζ ie high.eq h.q.hi h.so d4x1 h.pay.pos h.q.hc d4x0 h.b0 hg d3x0 d1x0 h.cz h.q.hL wax1 d0x2 bzero wax0
      ·rcases step53 r (91) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 22 ζ high.eq h.so d3x2 h.q.hv.1 h.q.hc d4x0 ie hg h.b0 um d1x0 h.cz h.q.hL wax1 d0x2 h.pay.pos bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 0 ζ d4x0 h.q.hv.1 h.so uv g0x0 cm h.q.hi h.q.he.1 h.b0 d1x0 h.cz h.q.hL wax1 d0x2 h.pay.pos bzero wax0
    ·rcases step53 r (89) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 23 ζ h.q.hv.1 h.so bone h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg d1x0 un ie h.cz h.q.hL wax1 d0x2 d2x0 wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (83) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 1 ζ ie d1x0 bone d4x0 g0x0 h.b0 cm d2x0 h.so un h.pay.pos h.cz h.q.hL wax1 d0x2 h.q.hv.1 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 2 ζ bone h.q.hi d2x0 d4x0 g0x0 d3x0 cm d1x0 un h.pay.pos h.cz h.q.hL wax1 d0x2 h.q.he.1 wax0
      ·exact False.elim (WidePrice73.f2 fg73k1 5 d1x0 un d3x4)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 24 ζ d0x1 cm high.eq ie bone g0x0 lm d1x1 high.w2 h.q.he.1 av h.cz wax1 h.q.hX d2x2 h.q.hi wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f9 fg73k6 0 d0x3 h.q.hv.1 h.q.hv.2 d0x1 d3x0 high.eq g0x0 h.q.he.2 d2x0 wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 25 ζ av d0x2 d2x0 h.q.ha high.eq h.q.hc hg d3x0 h.q.hv.2 d0x0 h.q.hv.1 h.cz wax1 h.q.hX d1x2 bzero wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 26 ζ d0x3 high.eq d3x0 d4x0 ie g0x0 d0x1 cm d0x0 ut h.cz wax1 h.q.hX d1x2 d2x0 bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 27 ζ high.eq h.q.he.1 d3x0 d2x0 g0x0 cm d4x0 h.q.hi d0x0 ut h.cz wax1 h.q.hX d1x2 d0x1 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 28 ζ d0x3 high.eq high.w2 d3x0 h.q.hi g0x0 ie cm uv d0x0 h.cz wax1 h.q.hX d1x2 d3x1 bzero wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 29 ζ d0x3 cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 d0x0 ut h.cz wax1 h.q.hX d2x2 high.eq bzero wax0
     ·exact False.elim (WidePrice73.f6 fg73k3 3 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 30 ζ d0x3 h.q.hv.1 cm high.eq lm d0x1 g0x0 h.q.he.1 d0x0 ut h.cz wax1 h.q.hX d1x2 ie bzero wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 31 ζ d0x3 h.q.he.1 h.q.hv.1 d0x1 high.eq g0x0 cm lm d0x0 ut h.cz wax1 h.q.hX d1x2 ie bzero wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 0 ζ d0x1 cm high.eq ie bone g0x0 lm d1x1 high.w2 h.q.he.1 av h.cz h.q.hL h.q.hX d2x1 h.q.hi wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 1 ζ d0x3 high.eq h.q.hi d0x1 h.q.he.1 g0x0 cm h.q.hv.1 d0x0 ut h.cz h.q.hL h.q.hX d1x1 high.w2 bzero wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 2 ζ d0x3 cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 d0x0 ut h.cz h.q.hL h.q.hX d2x1 high.eq bzero wax0
      ·exact False.elim (WidePrice73.f6 fg73k3 3 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 3 ζ d0x3 h.q.hv.1 h.q.he.1 high.eq lm g0x0 d0x1 cm d0x0 ut h.cz h.q.hL h.q.hX d1x1 ie bzero wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 4 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 high.eq lm d0x0 ut h.cz h.q.hL h.q.hX d1x1 ie bzero wax0
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 5 ζ d0x1 cm h.q.he.1 ie high.eq g0x0 bone d1x1 high.w2 lm av h.cz h.q.hL h.q.hX d2x1 h.q.hi ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 6 ζ d0x3 high.eq h.q.hv.1 d0x1 h.q.he.1 g0x0 cm h.q.hi high.w2 d0x0 ut h.cz h.q.hL h.q.hX d1x1 bzero ge8
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 7 ζ d0x3 h.q.hi cm h.q.ha g0x0 lm d0x1 d1x0 d0x0 ut h.cz h.q.hL h.q.hX d2x1 high.eq bzero ge8
      ·exact False.elim (WidePrice73.f6 fg73k3 4 high.w2 d0x2 h.q.hi h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 8 ζ d0x3 lm h.q.he.1 high.eq d0x1 g0x0 h.q.hv.1 cm d0x0 ut h.cz h.q.hL h.q.hX d1x1 ie bzero ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 9 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 high.eq lm d0x0 ut h.cz h.q.hL h.q.hX d1x1 ie bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 10 ζ av high.eq h.q.he.1 g0x1 h.q.hv.1 d0x0 h.b0 h.q.hi h.so h.pay.pos bone un h.cz h.q.hL h.q.hX y2 bzero g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 11 ζ h.so h.q.hi av g0x1 high.eq h.q.he.1 h.b0 h.pay.pos g0x0 h.q.hv.1 bone un h.cz d0x1 h.q.hX y2 bzero d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 12 ζ d1x1 g0x1 h.q.hi h.pay.floor h.q.he.1 lm high.w2 ie g0x0 bone av h.cz h.q.hL h.q.hX y2 high.eq d0x0
    ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f7 fg73k4 0 h.q.hv.1 h.q.hv.2 d3x0 lm d1x1 g0x0 high.eq h.q.ha)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 13 ζ d1x3 high.eq d3x0 g0x1 ie g0x0 d1x2 high.w2 d1x0 ut h.cz h.q.hL h.q.hX y2 d2x0 bzero d0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 14 ζ d1x3 d1x1 h.q.hi g0x1 d2x0 d1x2 g0x0 high.eq d1x0 ut h.cz h.q.hL h.q.hX y2 ie bzero d0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 15 ζ d1x3 g0x1 g0x0 h.q.ha lm h.q.hi d1x1 d2x0 d1x0 ut h.cz h.q.hL h.q.hX y2 high.eq bzero d0x0
     ·exact False.elim (WidePrice73.f6 fg73k3 5 d2x0 d1x2 h.q.hi h.q.he.2 high.w2 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 16 ζ d1x3 lm h.q.hv.1 high.eq d1x1 g0x0 g0x1 ie h.q.he.1 d1x0 ut h.cz h.q.hL h.q.hX y2 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 17 ζ d1x3 g0x1 h.q.he.1 d1x1 ie high.eq g0x0 h.q.hv.1 lm d1x0 ut h.cz h.q.hL h.q.hX y2 bzero d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 18 ζ av g0x1 h.q.he.1 d0x0 h.q.hv.1 high.eq h.b0 h.q.hi h.so h.pay.pos bone un h.cz h.q.hL h.q.hX y2 bzero g0x0
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 19 ζ h.pay.pos g0x1 h.q.hi av h.q.ha high.eq h.q.he.1 h.b0 ie g0x0 d1x0 h.so h.cz d0x1 d0x2 y2 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 20 ζ d1x0 g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 bone h.so un h.pay.pos h.cz d0x1 d0x2 y2 h.q.hv.1 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 21 ζ d0x0 g0x0 h.q.hi lm ie high.eq h.pay.floor h.q.he.1 cm high.w2 av bone h.cz h.q.hL h.q.hX y2 bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 22 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL h.q.hX y2 bzero g0x0
