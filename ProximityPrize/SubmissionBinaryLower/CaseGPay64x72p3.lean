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
private noncomputable def fg73r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fg73r4:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fg73r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r6:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fg73r7:FQ.R:=.le (.v 1) (.mul (2) (.k 64))
private noncomputable def fg73r8:FQ.R:=.le (.v 1) (.mul (3) (.k 64))
private noncomputable def fg73r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r11:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r12:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 64))
private noncomputable def fg73r13:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fg73r15:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fg73r17:FQ.R:=.le (.mul (5) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r18:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r19:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r20:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def fg73r21:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r22:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fg73r23:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r24:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def fg73r25:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def fg73r26:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def fg73r27:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r28:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def fg73r29:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r30:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r31:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def fg73r32:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def fg73r33:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r36:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fg73r37:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r38:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def fg73r39:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r40:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r41:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r42:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r44:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def fg73r45:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def fg73r46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 64))
private noncomputable def fg73r47:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r48:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def fg73r49:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r50:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r51:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r52:FQ.R:=.eq (.v 3) (.sub (.v 5) (.v 4))
private noncomputable def fg73r53:FQ.R:=.le (.sub (.mul (4) (.v 6)) (.mul (2) (.add (.v 5) (.v 1)))) (.v 7)
private noncomputable def fg73r54:FQ.R:=.le (.v 7) (.sub (.mul (4) (.v 6)) (.k 64))
private noncomputable def fg73r55:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fg73r56:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r57:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fg73r58:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r59:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def fg73r61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def fg73r62:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-30161760924) (.v 2))) (.mul (6559831157) (.v 3))) (.mul (33440169243) (.sub (.v 4) (.v 5)))) (.mul (-40000000000) (.v 6))) (.mul (5402911282) (.sub (.v 7) (.v 5)))) (.mul (12454048067) (.v 8))) (.mul (1942154021) (.v 9))) (.mul (9974631937) (.v 10))) (.mul (6663835798) (.v 11))) (.mul (1963134678) (.v 12))) (.mul (1050814468) (.v 13))) (.mul (301178641) (.v 14))) (.mul (1110639298) (.v 15))) (.k 0)
private noncomputable def fg73r63:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r65:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r66:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r67:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r68:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r69:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r70:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r71:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r72:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r73:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r74:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r75:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r76:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r77:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fg73r78:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fg73r79:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fg73r80:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r81:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r82:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r83:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r84:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fg73r85:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fg73r86:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r87:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r88:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r89:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r90:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fg73r91:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r93:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r94:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r95:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r96:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r97:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r98:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r99:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r100:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r101:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r102:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r103:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r104:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r105:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r106:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fg73r107:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r108:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r109:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fg73r110:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r111:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r112:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r113:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r115:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fg73r116:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def fg73r117:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r118:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r119:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r120:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r121:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r122:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r123:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r124:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r125:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r126:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r127:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r129:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r130:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r131:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r133:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r134:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r137:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r138:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r139:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r141:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r142:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r143:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r144:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r145:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r146:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r147:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r148:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def fg73r149:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fg73r150:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r151:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fg73r152:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r153:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r154:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r155:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-30161760924) (.v 2))) (.mul (6559831157) (.v 3))) (.mul (33440169243) (.sub (.v 4) (.v 5)))) (.mul (-40000000000) (.v 6))) (.mul (5402911282) (.sub (.v 7) (.v 5)))) (.mul (12454048067) (.v 8))) (.mul (23051784718) (.v 6))) (.mul (1942154021) (.v 9))) (.mul (9974631937) (.v 10))) (.mul (-30375179154) (.v 11))) (.mul (6663835798) (.v 12))) (.mul (1963134678) (.v 13))) (.mul (1050814468) (.v 14))) (.mul (301178641) (.v 15))) (.mul (1110639298) (.v 16))) (.k 0)
private noncomputable def fg73r156:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fg73r157:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r158:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def fg73r159:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r160:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r161:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r162:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fg73r163:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 49)))
private noncomputable def fg73r164:FQ.R:=.le (.v 7) (.neg (.k 646))
private noncomputable def fg73r165:FQ.R:=.le (.mul (64) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r166:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r168:FQ.R:=.le (.mul (-6) (.k 64)) (.v 16)
private noncomputable def fg73r169:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def fg73r170:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def fg73r171:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r172:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def fg73r173:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r174:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def fg73r175:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def fg73r176:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r177:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def fg73r178:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r179:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def fg73r180:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fg73r181:FQ.R:=.le (.mul (9) (.k 64)) (.v 15)
private noncomputable def fg73r182:FQ.R:=.le (.mul (3) (.k 64)) (.v 16)
private noncomputable def fg73r183:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r184:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fg73r185:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r186:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r187:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def fg73r188:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def fg73r189:FQ.R:=.le (.mul (15) (.k 64)) (.v 16)
private noncomputable def fg73r190:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r191:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fg73r192:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fg73r193:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def fg73r194:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fg73r195:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r196:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r197:FQ.R:=.le (.v 9) (.k 2509)
private noncomputable def fg73r198:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r199:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def fg73r200:FQ.R:=.le (.add (.k 2509) (.k 1)) (.v 9)
private noncomputable def fg73r201:FQ.R:=.le (.add (.neg (.k 646)) (.k 1)) (.v 7)
private noncomputable def fg73r202:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r203:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r204:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r205:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r206:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r207:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fg73r208:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fg73r209:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r210:FQ.R:=.le (.mul (5) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r211:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r212:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def fg73r213:FQ.R:=.le (.mul (-5) (.k 64)) (.v 15)
private noncomputable def fg73r214:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r215:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fg73r216:FQ.R:=.le (.mul (-2) (.k 64)) (.v 16)
private noncomputable def fg73r217:FQ.R:=.le (.mul (2) (.k 64)) (.v 15)
private noncomputable def fg73r218:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def fg73r219:FQ.R:=.le (.mul (0) (.k 64)) (.v 16)
private noncomputable def fg73r220:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def fg73r221:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 15))
private noncomputable def fg73r222:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fg73r223:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fg73r224:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r225:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r226:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def fg73r227:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def fg73r228:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def fg73r229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def fg73r230:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fg73r231:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def fg73r232:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def fg73r233:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r234:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r235:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r236:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r237:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r238:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r239:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def fg73r240:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r241:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fg73r242:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fg73r243:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r244:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r245:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r246:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r247:FQ.R:=.le (.mul (-8) (.k 64)) (.v 15)
private noncomputable def fg73r248:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r249:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r250:FQ.R:=.le (.mul (-4) (.k 64)) (.v 16)
private noncomputable def fg73r251:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r252:FQ.R:=.le (.v 18) (.k 64)
private noncomputable def fg73r253:FQ.R:=.le (.v 18) (.mul (2) (.k 64))
private noncomputable def fg73r254:FQ.R:=.le (.v 18) (.mul (3) (.k 64))
private noncomputable def fg73r255:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r256:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def fg73r257:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 13)
private noncomputable def fg73r258:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 64))) (.v 14)
private noncomputable def fg73r259:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fg73r260:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def fg73r261:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r262:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def fg73r263:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def fg73r264:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def fg73r265:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def fg73r266:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def fg73r267:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
private noncomputable def fg73r268:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def fg73r269:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r270:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r271:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def fg73r272:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def fg73r273:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:FQ.allOk 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r4,fg73r5,fg73r6],[4,1,1]⟩,⟨[fg73r4,fg73r5,fg73r7],[4,1,1]⟩,⟨[fg73r4,fg73r5,fg73r8],[4,1,1]⟩]
private theorem fg73k1:FQ.allOk 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r9,fg73r10],[1,1]⟩,⟨[fg73r11,fg73r12],[1,-1]⟩,⟨[fg73r11,fg73r13],[1,1]⟩,⟨[fg73r14,fg73r11],[-1,1]⟩,⟨[fg73r14,fg73r12],[1,-1]⟩,⟨[fg73r14,fg73r13],[1,1]⟩,⟨[fg73r15,fg73r16],[1,1]⟩,⟨[fg73r15,fg73r11],[1,1]⟩,⟨[fg73r12,fg73r13],[1,1]⟩,⟨[fg73r13,fg73r11],[1,1]⟩,⟨[fg73r13,fg73r16],[1,1]⟩,⟨[fg73r13,fg73r12],[1,1]⟩,⟨[fg73r17,fg73r11],[1,1]⟩,⟨[fg73r17,fg73r16],[1,1]⟩,⟨[fg73r17,fg73r12],[1,1]⟩,⟨[fg73r18,fg73r11],[1,1]⟩,⟨[fg73r18,fg73r16],[1,1]⟩,⟨[fg73r18,fg73r12],[1,1]⟩,⟨[fg73r19,fg73r20,fg73r21,fg73r22],[3,1,1,2]⟩]
private theorem fg73k2:FQ.allOk 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r23,fg73r24,fg73r25,fg73r26,fg73r27,fg73r28],[2,2,-1,1,1,4]⟩]
private theorem fg73k3:FQ.allOk 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r23,fg73r29,fg73r30,fg73r31,fg73r32],[4,4,4,1,4]⟩,⟨[fg73r19,fg73r33,fg73r34,fg73r35,fg73r36,fg73r37,fg73r38],[5,3,3,3,4,1,6]⟩,⟨[fg73r19,fg73r33,fg73r39,fg73r40,fg73r41,fg73r42],[2,1,1,1,-3,1]⟩]
private theorem fg73k4:FQ.allOk 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r23,fg73r33,fg73r34,fg73r35,fg73r43,fg73r44,fg73r45,fg73r46,fg73r47],[1,51,43,2,2,1,4,-1,1]⟩,⟨[fg73r23,fg73r33,fg73r34,fg73r35,fg73r43,fg73r44,fg73r45,fg73r48,fg73r47],[1,51,43,2,2,1,4,1,1]⟩,⟨[fg73r23,fg73r49,fg73r50,fg73r51,fg73r52,fg73r53,fg73r54,fg73r55],[16,8,2,2,-2,1,1,6]⟩,⟨[fg73r23,fg73r49,fg73r50,fg73r35,fg73r56,fg73r57,fg73r58,fg73r59,fg73r60],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r23,fg73r49,fg73r50,fg73r35,fg73r56,fg73r57,fg73r58,fg73r59,fg73r61],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem fg73k5:FQ.allOk 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r62,fg73r63,fg73r23,fg73r33,fg73r64,fg73r65,fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r71,fg73r72,fg73r73,fg73r74,fg73r75,fg73r76],[1,12454048067,13923963187,200,200,6663835798,1942154021,9974631937,13923960987,24919119938,13923960787,1156919275,-6559830757,1963134678,1050814468,301178641,1110639298]⟩,⟨[fg73r62,fg73r63,fg73r23,fg73r33,fg73r64,fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r71,fg73r72,fg73r73,fg73r74,fg73r75,fg73r77,fg73r78],[1,12454048067,13923963187,200,200,1942154021,9974631937,13923960987,24919119938,13923960787,1156919275,-6559830757,1963134678,1050814468,301178641,6663835798,1110639298]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r80,fg73r65,fg73r66,fg73r81,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r89,fg73r90],[4,49816192268,7852538712,160000012000,26655343192,7768616084,77686161050,29826028151,1204714564,4203257872,4442557192,37787633302,160000000000,155372332500,120647043696,160000010400]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r91,fg73r23,fg73r65,fg73r66,fg73r81,fg73r83,fg73r92,fg73r84,fg73r85,fg73r86,fg73r87,fg73r89,fg73r93],[4,49816192268,7852538712,1600,160000012000,26655343192,7768616084,77686161050,1204714564,-10173974849,4203257872,4442557192,37787633302,160000001600,120647043696,4627679500]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r94,fg73r50,fg73r33,fg73r64,fg73r65,fg73r66,fg73r81,fg73r95,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r96],[4,49816192268,7852538712,80000009600,279352949904,80000000800,80000000800,26655343192,7768616084,77686161050,79999990400,29826025551,1204714564,4203257872,4442557192,37787633302,235372322900]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r23,fg73r65,fg73r66,fg73r67,fg73r82,fg73r83,fg73r84,fg73r85,fg73r88,fg73r97,fg73r98,fg73r99,fg73r100],[4,49816192268,7852538712,160000012000,26655343192,7768616084,39898527748,29826025551,1204714564,4203257872,4442557192,235372322900,120647043696,80000000800,155372322100,160000000000]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r23,fg73r65,fg73r66,fg73r81,fg73r101,fg73r83,fg73r92,fg73r84,fg73r85,fg73r86,fg73r87,fg73r102,fg73r89],[4,49816192268,7852538712,160000010400,26655343192,7768616084,77686161050,1600,1204714564,-10173974449,4203257872,4442557192,37787633302,160000000000,4627679500,120647043696]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r23,fg73r65,fg73r66,fg73r67,fg73r103,fg73r82,fg73r83,fg73r84,fg73r85,fg73r104,fg73r97,fg73r99,fg73r100],[4,49816192268,7852538712,155372332500,26655343192,7768616084,39898527748,4627679500,29826025551,1204714564,4203257872,4442557192,155372322100,-43980637404,155372322100,160000000000]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r94,fg73r23,fg73r33,fg73r64,fg73r65,fg73r66,fg73r83,fg73r92,fg73r84,fg73r85,fg73r105,fg73r89,fg73r99,fg73r87],[12,149448576804,23557616136,9255354200,466116997500,4627679500,4627679500,79966029576,23305848252,3614143692,-28208084797,12609773616,13327671576,119695583244,343430413088,466116966300,470744645800]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r94,fg73r23,fg73r66,fg73r81,fg73r107,fg73r108,fg73r95,fg73r101,fg73r82,fg73r83,fg73r77,fg73r78],[4,49816192268,7852538712,4203257872,110300543408,49699466992,7768616084,39898527748,70947587104,4627679500,49699456592,155372322100,29826025551,1204714564,26655343192,4442557192]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r94,fg73r23,fg73r65,fg73r66,fg73r81,fg73r107,fg73r108,fg73r95,fg73r101,fg73r83,fg73r109,fg73r110],[4,49816192268,7852538712,4203257872,110300543408,49699466992,26655343192,7768616084,39898527748,70947587104,4627679500,49699456592,155372322100,1204714564,29826025551,4442557192]⟩]
private theorem fg73k6:FQ.allOk 16 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r65,fg73r66,fg73r112,fg73r81,fg73r71,fg73r113,fg73r114,fg73r115,fg73r85,fg73r116],[4,49816192268,7852538712,4203257872,699175451050,4627464128954,3185132592650,26655343192,7768616084,75575266604,39898527748,781489290000,77686161050,-161932153257,1204714564,4442557192,77686161050]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r117,fg73r65,fg73r118,fg73r119,fg73r71,fg73r113,fg73r114,fg73r115,fg73r85,fg73r120,fg73r121],[84,1046140037628,164903312952,88268415312,6671547069312,15995369863076,383534091688,559762207032,97273019708,669795163668,9215842380492,334897577424,-1769165831937,25299005844,93293701032,13236095118,149904842646]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r65,fg73r118,fg73r70,fg73r71,fg73r113,fg73r114,fg73r115,fg73r85,fg73r122,fg73r120],[108,1345037191236,212018545224,113487962544,2942992070600,17809792658694,7040961494766,719694266184,598477927560,900570498900,5813341209180,450285243780,-1275276166279,32527293228,119949044184,49968280882,59847791622]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r65,fg73r123,fg73r67,fg73r68,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r122,fg73r124],[3,37362144201,5889404034,3152443404,177531964641,99463396573,19991507394,90867690570,29923895811,315,52024608950,58264620945,-54341413799,903535923,3331917894,1942154021,120000000885]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r81,fg73r95,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r126,fg73r127],[4,49816192268,7852538712,4203257872,182562468334,362493885608,77686161260,26655343192,77686161050,85454766104,237686162020,-45402911577,1204714564,4442557192,37787633302,3884308042,38843080420]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r81,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r128],[4,49816192268,7852538712,4203257872,271901564120,401336966028,124297846524,420,26655343192,38843080420,77686161050,237686162020,-45402911577,1204714564,4442557192,37787633302,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r123,fg73r81,fg73r95,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r130],[4,49816192268,7852538712,4203257872,80827087784,3650802828,77686161260,26655343192,38843080420,77686161050,124297846524,82313840340,-45402911577,1204714564,4442557192,37787633302,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r65,fg73r81,fg73r95,fg73r70,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r131,fg73r132],[4,49816192268,7852538712,4203257872,177934789254,42493884088,26655343192,58264620420,124297846524,19421540630,121156920760,-45402911577,1204714564,4442557192,18366092672,58264620630,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r123,fg73r81,fg73r95,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r133],[12,149448576804,23557616136,12609773616,281324343772,10952408484,233058483780,79966029576,77686160840,233058483150,372893539572,246941521020,-136208734731,3614143692,13327671576,113362899906,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r123,fg73r81,fg73r95,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r134],[24,298897153608,47115232272,25219547232,562648687544,21904816968,466116967560,159932059152,77686160840,466116966300,745787079144,649255363720,-272417469462,7228287384,26655343152,226725799812,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r125,fg73r65,fg73r81,fg73r70,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r135,fg73r136,fg73r127],[20,249080961340,39262693560,21016289360,79408504875,1187847062690,133276715960,333299400600,55131404650,333883149060,-227014557885,6023572820,22212785960,133806761860,10681845763,8739694447,407852317360]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r123,fg73r81,fg73r95,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r128],[4,49816192268,7852538712,4203257872,396199410644,401336966028,420,26655343192,38843080420,77686161050,124297846524,237686162020,-45402911577,1204714564,4442557192,37787633302,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r111,fg73r125,fg73r65,fg73r67,fg73r81,fg73r70,fg73r114,fg73r115,fg73r85,fg73r137,fg73r138,fg73r127],[8,99632384536,15705077424,8406515744,30564600452,6281851528,440180047288,53310686384,41930851328,37866204168,117506117932,-90805823154,2409429128,8885114384,4115692017,3652924067,160000001180]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r67,fg73r81,fg73r70,fg73r114,fg73r115,fg73r85,fg73r139,fg73r130],[8,99632384536,15705077424,8406515744,98870800276,166281852708,150744645380,53310686384,160000001180,11366250876,68430804620,86941517480,-90805823154,2409429128,8885114384,4115692017,3652924067]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r67,fg73r81,fg73r70,fg73r129,fg73r114,fg73r115,fg73r85,fg73r135,fg73r140],[4,49816192268,7852538712,4203257872,71170780098,85454766104,63347712835,26655343192,15393895543,24504632205,53181528845,82313840340,-45402911577,1204714564,4442557192,1942154021,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r125,fg73r65,fg73r67,fg73r141,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r135,fg73r142,fg73r127],[48,597794307216,94230464544,50439094464,2244805193058,319864118304,215055867298,286687368660,263726465678,110749590508,668507466922,-544834938924,14456574768,53310686304,24694152102,3652924067,886941525740]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r141,fg73r81,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r133],[12,149448576804,23557616136,12609773616,10952408484,372893539572,141489287980,79966029576,77686160840,91569195800,233058483150,246941521020,-136208734731,3614143692,13327671576,113362899906,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r125,fg73r65,fg73r67,fg73r141,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r135,fg73r143,fg73r127],[112,1394853383504,219871083936,117691220416,5055232580452,746349609376,587031918592,961171118900,530126858352,87945921392,1645085651048,-1271281524156,33732007792,124391601376,64925536372,3652924067,2093883053840]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r141,fg73r81,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r134],[24,298897153608,47115232272,25219547232,21904816968,745787079144,282978575960,159932059152,77686160840,183138391600,466116966300,649255363720,-272417469462,7228287384,26655343152,226725799812,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r81,fg73r95,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r131,fg73r144],[4,49816192268,7852538712,4203257872,104876307494,245964644348,19421540630,26655343192,77686161050,124297846524,121156920760,-45402911577,1204714564,4442557192,37787633302,58264620630,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r81,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r145,fg73r136,fg73r127],[40,498161922680,78525387120,42032578720,956511090305,420385127180,2485956934680,266553431920,776861610500,1095040128640,-454029115770,12047145640,44425571920,377876333020,10681845763,28161234657,1136160007610]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r125,fg73r65,fg73r67,fg73r141,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r145,fg73r138,fg73r127],[16,199264769072,31410154848,16813031488,933474538451,106621372768,83861702656,29199396465,75732408336,12563703056,235012235864,-181611646308,4818858256,17770228768,4115692017,11421540151,443470762870]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r81,fg73r95,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r130],[4,49816192268,7852538712,4203257872,3650802828,80827087784,77686161260,26655343192,38843080420,77686161050,43470758740,82313840340,-45402911577,1204714564,4442557192,37787633302,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r81,fg73r71,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r145,fg73r140],[44,547978114948,86377925832,46235836592,219653914988,1250747070504,854547773860,293208775112,854547771550,148012162570,1068184724530,-499432027347,13251860204,48868129112,415663966322,11652924126,31074464336]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r111,fg73r125,fg73r65,fg73r67,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r145,fg73r142,fg73r127],[96,1195588614432,188460929088,100878188928,167449825740,5433397404966,639728236608,388954814426,568609851526,136363195616,1295858013674,-1089669877848,28913149536,106621372608,24694152102,11421540151,2432393774200]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r81,fg73r71,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r133],[12,149448576804,23557616136,12609773616,194090800084,372893539572,233058483780,79966029576,77686160840,233058483150,91569195800,155372325220,-136208734731,3614143692,13327671576,113362899906,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r125,fg73r65,fg73r67,fg73r141,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r145,fg73r143,fg73r127],[208,2590441997936,408332013024,218569409344,12078061299108,1386077845984,1090202134528,208269051780,984521308368,163328139728,3055159066232,-2360951402004,62645157328,231012973984,64925536372,11421540151,5650904515800]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r81,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r134],[24,298897153608,47115232272,25219547232,466116972120,1320415544408,745787079144,466116967560,159932059152,77686160840,466116966300,649255363720,-272417469462,7228287384,26655343152,226725799812,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r23,fg73r125,fg73r65,fg73r123,fg73r67,fg73r68,fg73r70,fg73r114,fg73r115,fg73r85,fg73r102,fg73r136],[4,49816192268,7852538712,4203257872,133382004368,113388315496,138519560172,26655343192,38843080420,39898527748,42960882436,99166602268,-45402911577,1204714564,4442557192,237686162020,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r123,fg73r67,fg73r81,fg73r70,fg73r114,fg73r115,fg73r85,fg73r102,fg73r138],[4,49816192268,7852538712,4203257872,8278479968,41984006184,116529242860,26655343192,38843080420,5683125438,34215402310,43470758740,-45402911577,1204714564,4442557192,82313840340,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r111,fg73r125,fg73r117,fg73r65,fg73r67,fg73r81,fg73r70,fg73r114,fg73r115,fg73r85,fg73r102,fg73r140],[4,49816192268,7852538712,4203257872,92968461066,3140925764,23560781794,116529241260,26655343192,20965425664,18933102084,58753058966,-45402911577,1204714564,4442557192,237686162020,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r111,fg73r125,fg73r65,fg73r123,fg73r67,fg73r81,fg73r70,fg73r114,fg73r115,fg73r85,fg73r102,fg73r142],[12,149448576804,23557616136,12609773616,26425360468,125952018552,362005448532,79966029576,77686160840,4631656362,115063926882,117994556268,-136208734731,3614143692,13327671576,246941521020,1942154021]⟩]
private theorem fg73k7:FQ.allOk 17 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r111,fg73r125,fg73r65,fg73r123,fg73r67,fg73r81,fg73r70,fg73r114,fg73r115,fg73r85,fg73r102,fg73r143],[24,298897153608,47115232272,25219547232,130536881776,96531715424,801697057904,159932059152,77686160840,86949473564,152441692924,313675273376,-272417469462,7228287384,26655343152,649255363720,1942154021]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r125,fg73r65,fg73r81,fg73r71,fg73r114,fg73r115,fg73r85,fg73r86,fg73r146,fg73r136,fg73r127],[60,747242884020,117788080680,63048868080,980788190530,310122317880,4156209232540,399830147880,1165292415750,1428923277700,-681043673655,18070718460,66638357880,566814499530,21363691526,36900929104,1864467697860]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r125,fg73r65,fg73r67,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r146,fg73r138,fg73r127],[4,49816192268,7852538712,4203257872,31748414970,245372736329,26655343192,36839633149,3058894599,3140925764,74627266451,-45402911577,1204714564,4442557192,1371897339,2512410703,121156920760]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r50,fg73r111,fg73r125,fg73r65,fg73r141,fg73r81,fg73r129,fg73r114,fg73r115,fg73r85,fg73r86,fg73r146,fg73r140],[20,249080961340,39262693560,21016289360,18254014140,621489232620,297317023965,133276715960,91113782335,388430805250,605784603800,-227014557885,6023572820,22212785960,188938166510,5826462063,13595078147]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r125,fg73r65,fg73r67,fg73r141,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r146,fg73r142,fg73r127],[24,298897153608,47115232272,25219547232,1472236417974,159932059152,100668446954,19872923820,138722719534,69093768644,327394246766,-272417469462,7228287384,26655343152,8231384034,2512410703,676693310500]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r125,fg73r65,fg73r67,fg73r141,fg73r81,fg73r95,fg73r70,fg73r114,fg73r115,fg73r85,fg73r146,fg73r143,fg73r127],[160,1992647690720,314101548480,168130314880,9865157667220,1066213727680,838617026560,584720085340,757324083360,125637030560,2350122358640,-1816116463080,48188582560,177702287680,64925536372,7537232109,4846276830400]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r66,fg73r112,fg73r81,fg73r71,fg73r113,fg73r114,fg73r115,fg73r77,fg73r78,fg73r116],[4,49816192268,7852538712,4203257872,699175451050,4627464128954,3185132592650,7768616084,75575266604,39898527748,781489290000,77686161050,-161932153257,1204714564,26655343192,4442557192,77686161050]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r125,fg73r147,fg73r118,fg73r70,fg73r71,fg73r114,fg73r115,fg73r77,fg73r78,fg73r120],[36,448345730412,70672848408,37829320848,922796148478,5437295221306,1947240917866,424635268190,49968280882,149714600252,374857229702,1838224318524,-358467680917,10842431076,239898088728,39983014728,19949263874]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r67,fg73r141,fg73r81,fg73r118,fg73r71,fg73r114,fg73r115,fg73r77,fg73r78,fg73r122],[12,149448576804,23557616136,12609773616,38843085220,1437069380604,722481263352,61430961984,1260,58264621260,116529241260,480000003540,-97365654311,3614143692,79966029576,13327671576,7768616084]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r125,fg73r117,fg73r65,fg73r81,fg73r71,fg73r148,fg73r149,fg73r86,fg73r78,fg73r122],[12,149448576804,23557616136,12609773616,38843083960,1320540139344,722481263352,1260,116529241260,79966029576,233058483150,480000003540,-97365654311,3614143692,113362899906,13327671576,7768616084]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r117,fg73r65,fg73r119,fg73r71,fg73r113,fg73r148,fg73r149,fg73r105,fg73r120,fg73r121,fg73r78],[96,1195588614432,188460929088,100878188928,7457871474000,17835746039136,466116967560,639728236608,932233935120,10365637543920,466116962520,-2021903807928,28913149536,48636509854,11652929431,174793856585,106621372608]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r50,fg73r111,fg73r65,fg73r67,fg73r141,fg73r81,fg73r118,fg73r71,fg73r150,fg73r151,fg73r122,fg73r78],[12,149448576804,23557616136,12609773616,38843085220,1437069380604,722481263352,79966029576,61430961984,1260,58264621260,116529241260,480000003540,97365654311,3614143692,7768616084,13327671576]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r94,fg73r23,fg73r33,fg73r64,fg73r65,fg73r66,fg73r81,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r89,fg73r152,fg73r131],[12,149448576804,23557616136,480000000000,466116997500,4627679500,4627679500,79966029576,23305848252,233058483150,207164238103,3614143692,12609773616,13327671576,113362899906,343430413088,941489291600,470744645800]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r94,fg73r33,fg73r64,fg73r65,fg73r81,fg73r95,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r89,fg73r152,fg73r131,fg73r135],[6,74724288402,11778808068,140950161159,21735379960,21735379960,39983014788,116529241575,69917528526,108437504104,1807071846,6304886808,6663835788,56681449953,24111517178,684381588110,254793863110,5826462063]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r94,fg73r50,fg73r33,fg73r64,fg73r65,fg73r81,fg73r95,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r152,fg73r131,fg73r145],[4,49816192268,7852538712,55123693686,74559509528,27437946780,27437946780,26655343192,77686161050,85454766104,94950132981,1204714564,4203257872,4442557192,37787633302,520992859440,105124108040,3884308042]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r94,fg73r50,fg73r33,fg73r64,fg73r65,fg73r81,fg73r95,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r152,fg73r131,fg73r146],[6,74724288402,11778808068,24420919899,247790045762,60578460380,60578460380,39983014788,116529241575,186446769786,147280584524,1807071846,6304886808,6663835788,56681449953,762067748950,177107702270,5826462063]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r94,fg73r23,fg73r65,fg73r108,fg73r101,fg73r82,fg73r83,fg73r84,fg73r85,fg73r105,fg73r89,fg73r153,fg73r154,fg73r121],[4,49816192268,7852538712,121156919580,62148939072,26655343192,470744644540,420,29826025551,1204714564,4203257872,4442557192,8824063412,120647043696,393058483280,38843080420,7768616084]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r50,fg73r80,fg73r73,fg73r157,fg73r158,fg73r159,fg73r160,fg73r161,fg73r99,fg73r86,fg73r162,fg73r163],[6,74724288402,11778808068,6304886808,703757022602,421097165366,240000001770,39983014788,602067730910,3884308042,1807071846,630,6663835788,279670179654,33375601386,182251073664,5895957749]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r50,fg73r111,fg73r73,fg73r77,fg73r158,fg73r159,fg73r160,fg73r161,fg73r99,fg73r86,fg73r164,fg73r165],[12,149448576804,23557616136,12609773616,203378583384,842194330732,1204135461820,79966029576,595497859752,7768616084,3614143692,480000004800,13327671576,559340359308,66751202772,480000003540,108208085387]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r33,fg73r64,fg73r73,fg73r66,fg73r68,fg73r81,fg73r107,fg73r166,fg73r77,fg73r157,fg73r159,fg73r160,fg73r167,fg73r168],[12,23557616136,12609773616,208006231684,4627679500,4627679500,79966029576,23305848252,112076964976,119695583244,338802764788,149448576804,726435718556,4627648300,3614143692,470744645800,28208084797,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r94,fg73r23,fg73r111,fg73r33,fg73r64,fg73r73,fg73r66,fg73r81,fg73r107,fg73r166,fg73r77,fg73r114,fg73r169,fg73r75,fg73r168,fg73r160],[12,23557616136,203378583384,112076964976,116704613276,4627679500,4627679500,79966029576,23305848252,119695583244,226725799812,149448576804,726435718556,-17365653721,3614143692,12609773616,13327671576,470744645800]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r33,fg73r64,fg73r73,fg73r66,fg73r68,fg73r81,fg73r107,fg73r114,fg73r169,fg73r170,fg73r160,fg73r171,fg73r168],[12,23557616136,12609773616,203378583384,4627648300,4627679500,4627679500,79966029576,23305848252,112076964976,119695583244,338802764788,-17365653721,3614143692,726435718556,470744645800,-149448576804,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r33,fg73r64,fg73r73,fg73r66,fg73r68,fg73r81,fg73r107,fg73r114,fg73r169,fg73r160,fg73r172,fg73r173,fg73r168],[12,23557616136,12609773616,203378583384,4627648300,4627679500,4627679500,79966029576,23305848252,112076964976,119695583244,338802764788,-17365653721,3614143692,470744645800,-676619526288,49816192268,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r33,fg73r64,fg73r73,fg73r66,fg73r68,fg73r81,fg73r107,fg73r157,fg73r114,fg73r169,fg73r160,fg73r174,fg73r175,fg73r168],[12,23557616136,12609773616,208006231684,4627679500,4627679500,79966029576,23305848252,112076964976,119695583244,338802764788,4627648300,-17365653721,3614143692,470744645800,576987141752,149448576804,13327671576]⟩,⟨[fg73r155,fg73r156,fg73r94,fg73r33,fg73r64,fg73r73,fg73r66,fg73r68,fg73r81,fg73r107,fg73r166,fg73r77,fg73r157,fg73r176,fg73r177,fg73r74,fg73r168,fg73r160],[12,12609773616,208006231684,4627679500,4627679500,79966029576,23305848252,112076964976,119695583244,338802764788,149448576804,726435718556,4627648300,28208084797,3614143692,23557616136,13327671576,470744645800]⟩,⟨[fg73r155,fg73r63,fg73r50,fg73r33,fg73r64,fg73r73,fg73r66,fg73r112,fg73r81,fg73r157,fg73r178,fg73r162,fg73r179,fg73r180,fg73r181,fg73r182,fg73r183,fg73r184],[2,24908096134,292940549853,61894868243,61894868243,13327671596,3884308042,37787633302,19949263874,105684598729,-72700690807,60750358308,3926269356,2101628936,602357282,2221278596,139581029293,183370764979]⟩,⟨[fg73r155,fg73r63,fg73r23,fg73r33,fg73r64,fg73r73,fg73r66,fg73r81,fg73r107,fg73r157,fg73r178,fg73r162,fg73r179,fg73r180,fg73r181,fg73r182,fg73r183,fg73r86],[6,74724288402,366741529958,2313839750,2313839750,39983014788,11652924126,97513153907,38032175336,133683031208,-34731307442,182251074924,11778808068,6304886808,1807071846,6663835788,235372322900,37665362285]⟩,⟨[fg73r155,fg73r63,fg73r23,fg73r73,fg73r66,fg73r67,fg73r81,fg73r119,fg73r69,fg73r178,fg73r185,fg73r186,fg73r162,fg73r187,fg73r188,fg73r181,fg73r189],[6,74724288402,83543779122,39983014788,11652924126,41988623829,17859167793,47825427936,101689291692,-39358986942,2313839750,85857603272,182251074924,11778808068,6304886808,1807071846,6663835788]⟩]
private theorem fg73k8:FQ.allOk 17 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r62,fg73r63,fg73r79,fg73r106,fg73r91,fg73r23,fg73r50,fg73r117,fg73r65,fg73r190,fg73r118,fg73r191,fg73r71,fg73r150,fg73r151,fg73r120,fg73r121,fg73r78],[84,1046140037628,164903312952,88268415312,7341342224160,669795154848,17781490281884,271901560000,559762207032,4410,543803128820,4410,9885637535340,1769165831937,25299005844,13236095118,149904842646,93293701032]⟩,⟨[fg73r62,fg73r63,fg73r79,fg73r23,fg73r50,fg73r65,fg73r66,fg73r81,fg73r192,fg73r95,fg73r83,fg73r92,fg73r84,fg73r85,fg73r86,fg73r124,fg73r193,fg73r194],[2,24908096134,3926269356,160000006000,19676478152,13327671596,3884308042,38843080525,2313839750,80000000000,602357282,-5665447362,2101628936,2221278596,18893816651,2313839750,2313839750,82313840550]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r50,fg73r80,fg73r73,fg73r67,fg73r195,fg73r81,fg73r196,fg73r166,fg73r157,fg73r159,fg73r160,fg73r161,fg73r197,fg73r163],[16,31410154848,16813031488,4813313680100,4298614180656,1452871437112,106621372768,28144556681,119530059926,131449554311,119530059926,199264769072,4661672295514,4818858256,143369048696,17770228768,88455595590,83461840030]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r50,fg73r73,fg73r67,fg73r195,fg73r81,fg73r196,fg73r108,fg73r166,fg73r77,fg73r157,fg73r159,fg73r160,fg73r161,fg73r165],[2,3926269356,2101628936,181500130960,95048794632,13327671596,11395413539,3884308042,8553850335,3884308042,48925536254,24908096134,88455595590,151488008438,602357282,62148928882,2221278596,624219445]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r50,fg73r111,fg73r198,fg73r80,fg73r73,fg73r67,fg73r195,fg73r158,fg73r159,fg73r160,fg73r161,fg73r99,fg73r199,fg73r171],[4,7852538712,4203257872,61896903379,206049312090,326696355786,5895957749,112832339188,26655343192,24917261068,5895957749,624219445,1204714564,94335324404,4442557192,162862955440,-116986124460,-49816192268]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r50,fg73r111,fg73r198,fg73r80,fg73r73,fg73r67,fg73r195,fg73r158,fg73r159,fg73r160,fg73r161,fg73r99,fg73r172,fg73r173],[12,23557616136,12609773616,185690710137,618147936270,980089067358,17687873247,338497017564,79966029576,74751783204,17687873247,1872658335,3614143692,283005973212,13327671576,488588866320,-301142181112,49816192268]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r50,fg73r111,fg73r198,fg73r80,fg73r73,fg73r67,fg73r195,fg73r158,fg73r159,fg73r160,fg73r161,fg73r99,fg73r174,fg73r175],[4,7852538712,4203257872,61896903379,206049312090,326696355786,5895957749,112832339188,26655343192,24917261068,5895957749,624219445,1204714564,94335324404,4442557192,162862955440,67169932192,49816192268]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r198,fg73r80,fg73r73,fg73r67,fg73r195,fg73r166,fg73r159,fg73r160,fg73r161,fg73r200,fg73r99,fg73r201,fg73r89,fg73r163],[24,47115232272,25219547232,406757165168,1600,744946449356,159932059152,239391166488,1600,298897153608,7228287384,215053573044,26655343152,46611694904,932233932600,717180353156,723882262176,125192760045]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r198,fg73r80,fg73r73,fg73r67,fg73r195,fg73r166,fg73r77,fg73r159,fg73r160,fg73r161,fg73r200,fg73r99,fg73r89,fg73r165],[6,11778808068,6304886808,101689291292,400,6941524050,39983014788,59847791622,400,74724288402,358590176578,1807071846,233058481550,6663835788,11652923726,233058483150,180970565544,13525582061]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r73,fg73r67,fg73r195,fg73r108,fg73r166,fg73r77,fg73r158,fg73r159,fg73r160,fg73r161,fg73r99,fg73r97,fg73r202],[4,7852538712,4203257872,61896903379,326696355786,26655343192,24917261068,5895957749,112832339188,49816192268,116986124460,624219445,1204714564,94335324404,4442557192,50030616252,-206049312090,-5895957749]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r198,fg73r80,fg73r73,fg73r166,fg73r77,fg73r159,fg73r160,fg73r161,fg73r200,fg73r99,fg73r105,fg73r89,fg73r203],[10,19631346780,10508144680,146939515385,180341073480,22542637435,282080847970,66638357980,124540480670,417309200150,3011786410,298260255510,11106392980,14913012723,343345530380,18592824604,121276535760,4508527487]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r73,fg73r112,fg73r108,fg73r166,fg73r77,fg73r159,fg73r160,fg73r161,fg73r200,fg73r105,fg73r204,fg73r89,fg73r203],[10,19631346780,10508144680,146939515385,180341073480,66638357980,61264682410,282080847970,124540480670,417309200150,3011786410,298260255510,11106392980,14913012723,18592824604,22542637435,121276535760,4508527487]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r166,fg73r77,fg73r205,fg73r159,fg73r206,fg73r161],[12,23557616136,12609773616,203378583384,183670210020,188537625652,127074465380,98776608660,98776608660,79966029576,23305848252,119695583244,155372322100,149448576804,349840001916,18866379783,3614143692,282446787480,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r166,fg73r77,fg73r205,fg73r159,fg73r206,fg73r168],[12,23557616136,12609773616,203378583384,183670210020,188537625652,127074465380,98776608660,98776608660,79966029576,23305848252,119695583244,155372322100,149448576804,349840001916,18866379783,3614143692,282446787480,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r166,fg73r77,fg73r114,fg73r169,fg73r75,fg73r168,fg73r206],[12,23557616136,203378583384,183670210020,188537625652,127074465380,98776608660,98776608660,79966029576,23305848252,119695583244,155372322100,149448576804,349840001916,29708810859,3614143692,12609773616,13327671576,282446787480]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r114,fg73r169,fg73r170,fg73r206,fg73r171,fg73r168],[12,23557616136,12609773616,203378583384,183670210020,188537625652,127074465380,98776608660,98776608660,79966029576,23305848252,119695583244,155372322100,29708810859,3614143692,349840001916,282446787480,-149448576804,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r114,fg73r169,fg73r206,fg73r172,fg73r173,fg73r168],[12,23557616136,12609773616,203378583384,183670210020,188537625652,127074465380,98776608660,98776608660,79966029576,23305848252,119695583244,155372322100,29708810859,3614143692,282446787480,-300023809648,49816192268,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r114,fg73r169,fg73r206,fg73r174,fg73r175,fg73r168],[12,23557616136,12609773616,203378583384,183670210020,188537625652,127074465380,98776608660,98776608660,79966029576,23305848252,119695583244,155372322100,29708810859,3614143692,282446787480,200391425112,149448576804,13327671576]⟩,⟨[fg73r155,fg73r156,fg73r23,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r81,fg73r196,fg73r166,fg73r77,fg73r207,fg73r208,fg73r176,fg73r177,fg73r74,fg73r168,fg73r206],[4,4203257872,106310844916,17896389028,17896389028,26655343192,7768616084,35804598074,4093929674,49061487584,49816192268,33791325652,7352874832,67792861128,1225780335,1204714564,7852538712,4442557192,49061487584]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r73,fg73r195,fg73r112,fg73r81,fg73r107,fg73r196,fg73r166,fg73r207,fg73r208,fg73r209,fg73r177,fg73r150,fg73r168],[4,7852538712,4203257872,7410911628,80827086604,26655343192,7768616084,20218077344,39898527748,32051341008,7768616084,49816192268,71684524348,52613333416,97851072508,1204714564,25711207017,4442557192]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r73,fg73r195,fg73r112,fg73r81,fg73r107,fg73r196,fg73r166,fg73r207,fg73r208,fg73r209,fg73r210,fg73r85,fg73r168],[4,7852538712,4203257872,7410911628,80827086604,26655343192,7768616084,20218077344,39898527748,32051341008,7768616084,49816192268,71684524348,52613333416,97851072508,22097063325,1204714564,4442557192]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r111,fg73r73,fg73r195,fg73r112,fg73r81,fg73r107,fg73r196,fg73r166,fg73r207,fg73r208,fg73r209,fg73r211,fg73r169,fg73r168],[4,7852538712,4203257872,7410911628,80827086604,26655343192,7768616084,20218077344,39898527748,32051341008,7768616084,49816192268,71684524348,52613333416,97851072508,22097063325,1204714564,4442557192]⟩,⟨[fg73r155,fg73r63,fg73r94,fg73r23,fg73r111,fg73r33,fg73r64,fg73r73,fg73r66,fg73r81,fg73r107,fg73r77,fg73r178,fg73r74,fg73r212,fg73r213,fg73r214,fg73r215,fg73r216],[3,37362144201,50844645846,28019241244,29176153319,1156919875,1156919875,19991507394,5826462063,29923895811,56681449953,144246785438,-17365653721,5889404034,3152443404,903535923,58843080725,58843080725,3331917894]⟩,⟨[fg73r155,fg73r63,fg73r94,fg73r23,fg73r111,fg73r33,fg73r64,fg73r73,fg73r66,fg73r81,fg73r107,fg73r77,fg73r178,fg73r179,fg73r75,fg73r217,fg73r214,fg73r218,fg73r219],[3,37362144201,50844645846,28019241244,29176153319,1156919875,1156919875,19991507394,5826462063,29923895811,56681449953,144246785438,-17365653721,5889404034,3152443404,903535923,58843080725,58843080725,3331917894]⟩,⟨[fg73r155,fg73r63,fg73r94,fg73r73,fg73r66,fg73r81,fg73r157,fg73r178,fg73r162,fg73r179,fg73r180,fg73r181,fg73r214,fg73r220,fg73r182,fg73r221,fg73r222,fg73r86],[2,24908096134,156857319210,13327671596,3884308042,38843080525,60323521848,-10805822564,60750358308,3926269356,2101628936,602357282,70161763924,70161763924,2221278596,62637366798,2313839750,18893816651]⟩,⟨[fg73r155,fg73r63,fg73r91,fg73r23,fg73r73,fg73r66,fg73r112,fg73r196,fg73r178,fg73r162,fg73r179,fg73r180,fg73r181,fg73r182,fg73r183,fg73r223,fg73r89,fg73r203],[18,224172865206,244488095319,720000054000,119949044364,24984140441,449809651025,49873159685,102240235664,546753224772,35336424204,18914660424,5421215538,19991507364,499682810710,619302473970,493038536947,9974631937]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r94,fg73r50,fg73r198,fg73r33,fg73r73,fg73r66,fg73r67,fg73r196,fg73r77,fg73r224,fg73r225,fg73r226,fg73r148,fg73r74,fg73r227,fg73r168],[12,149448576804,12609773616,83378574384,273431227012,17686156550,240000018000,79966029576,23305848252,119695583244,155372322100,221614825452,120000009000,53058500850,-293058487650,40320511029,23557616136,3614143692,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r73,fg73r66,fg73r67,fg73r196,fg73r77,fg73r224,fg73r226,fg73r228,fg73r78,fg73r219],[12,149448576804,23557616136,12609773616,104601974724,84893601360,188537625652,28297856720,197553217320,79966029576,23305848252,119695583244,155372322100,200391425112,98776608660,-282446787480,29708810859,3614143692,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r73,fg73r66,fg73r67,fg73r196,fg73r77,fg73r224,fg73r226,fg73r229,fg73r74,fg73r212,fg73r230,fg73r182],[12,149448576804,104601974724,84893601360,188537625652,28297856720,197553217320,79966029576,23305848252,119695583244,155372322100,200391425112,98776608660,-282446787480,29708810859,23557616136,12609773616,3614143692,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r94,fg73r23,fg73r50,fg73r33,fg73r73,fg73r66,fg73r67,fg73r68,fg73r196,fg73r77,fg73r224,fg73r226,fg73r231,fg73r75,fg73r232,fg73r216],[4,49816192268,7852538712,34867324908,28297867120,72278494124,65851072440,26655343192,7768616084,39898527748,28297856720,61223392940,66797141704,32925536220,-94148929160,9902936953,4203257872,1204714564,4442557192]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r91,fg73r23,fg73r50,fg73r73,fg73r196,fg73r233,fg73r226,fg73r234,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r203,fg73r236],[84,1046140037628,88268415312,2415365553972,941696723668,185427726484,559762207032,543803128820,3023310948840,9341834406520,543803128820,9141940066616,-1769165831937,164903312952,25299005844,93293701032,13236095118,149904842646]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r94,fg73r50,fg73r111,fg73r73,fg73r81,fg73r226,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r86,fg73r237,fg73r238,fg73r239],[4,49816192268,4203257872,543165186428,1043916703844,1164563747540,26655343192,77686161050,790744649000,1702990014616,-321932154857,7852538712,1204714564,4442557192,37787633302,475372325300,31537232370,55305848656]⟩]
private theorem fg73k9:FQ.allOk 18 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r155,fg73r63,fg73r156,fg73r73,fg73r81,fg73r233,fg73r226,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r86,fg73r240,fg73r238,fg73r89,fg73r241,fg73r1],[4,49816192268,4203257872,26655343192,77686161050,26682029816,139444585524,293661768400,-45402911577,7852538712,1204714564,4442557192,37787633302,20555415656,3884308042,100091628040,98241576916,124297846524]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r94,fg73r73,fg73r81,fg73r226,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r86,fg73r237,fg73r89,fg73r241,fg73r242,fg73r243],[4,49816192268,4203257872,70106700878,26655343192,77686161050,2313839750,126128396116,-6559831157,7852538712,1204714564,4442557192,37787633302,2313839750,120647043696,157686161850,7768616084,160000012000]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r94,fg73r111,fg73r73,fg73r67,fg73r226,fg73r234,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r238,fg73r97,fg73r202,fg73r99],[12,149448576804,12609773616,203378583384,329422780072,79966029576,119695583244,160000000760,320000002780,684502151368,-136208734731,23557616136,3614143692,13327671576,11652924126,-1247481660104,43470759500,466116966300]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r94,fg73r198,fg73r73,fg73r81,fg73r233,fg73r226,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r86,fg73r244,fg73r89,fg73r1],[12,149448576804,12609773616,392966305774,630,79966029576,233058483150,276529242650,713058486060,684502151368,-136208734731,23557616136,3614143692,13327671576,113362899906,11652924126,594999613608,372893540202]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r50,fg73r111,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r86,fg73r245,fg73r246],[12,149448576804,12609773616,1409303306124,222056720096,79966029576,233058483150,1549187717116,587273886640,1645292417400,1305991438088,-252737975991,23557616136,3614143692,13327671576,113362899906,233058483780,23305848252]⟩,⟨[fg73r155,fg73r63,fg73r156,fg73r94,fg73r50,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r162,fg73r235,fg73r74,fg73r85,fg73r168,fg73r86,fg73r245,fg73r246],[12,149448576804,12609773616,222056720096,1409303306124,79966029576,233058483150,1771244437212,587273886640,1645292417400,1305991438088,-252737975991,23557616136,3614143692,13327671576,113362899906,233058483780,23305848252]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r91,fg73r23,fg73r50,fg73r73,fg73r196,fg73r233,fg73r226,fg73r234,fg73r162,fg73r211,fg73r247,fg73r203,fg73r236,fg73r168],[84,1046140037628,164903312952,88268415312,2415365553972,941696723668,185427726484,559762207032,543803128820,3023310948840,9341834406520,543803128820,9141940066616,1769165831937,25299005844,13236095118,149904842646,93293701032]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r111,fg73r198,fg73r73,fg73r81,fg73r226,fg73r162,fg73r211,fg73r247,fg73r86,fg73r237,fg73r240,fg73r238,fg73r168],[12,149448576804,23557616136,12609773616,170860232368,244435013156,276529243280,79966029576,233058483150,160000000760,684502151368,136208734731,3614143692,113362899906,202493884848,117506117932,11652924126,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r234,fg73r248,fg73r162,fg73r211,fg73r247,fg73r86,fg73r244,fg73r168],[12,149448576804,23557616136,12609773616,765859845976,79966029576,233058483150,372893539572,165476207522,379899381306,55526518509,55526517249,684502151368,136208734731,3614143692,113362899906,11652924126,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r50,fg73r111,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r162,fg73r211,fg73r247,fg73r86,fg73r245,fg73r246,fg73r168],[12,149448576804,23557616136,12609773616,1409303306124,222056720096,79966029576,233058483150,1549187717116,587273886640,1645292417400,1305991438088,252737975991,3614143692,113362899906,233058483780,23305848252,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r50,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r162,fg73r211,fg73r247,fg73r86,fg73r245,fg73r246,fg73r168],[12,149448576804,23557616136,12609773616,222056720096,1409303306124,79966029576,233058483150,1771244437212,587273886640,1645292417400,1305991438088,252737975991,3614143692,113362899906,233058483780,23305848252,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r91,fg73r23,fg73r50,fg73r73,fg73r196,fg73r233,fg73r226,fg73r234,fg73r162,fg73r169,fg73r249,fg73r203,fg73r236,fg73r168],[84,1046140037628,164903312952,88268415312,2415365553972,941696723668,185427726484,559762207032,543803128820,3023310948840,9341834406520,543803128820,9141940066616,25299005844,1769165831937,13236095118,149904842646,93293701032]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r111,fg73r198,fg73r73,fg73r81,fg73r226,fg73r162,fg73r169,fg73r249,fg73r86,fg73r237,fg73r240,fg73r238,fg73r168],[12,149448576804,23557616136,12609773616,170860232368,244435013156,276529243280,79966029576,233058483150,160000000760,684502151368,3614143692,136208734731,113362899906,202493884848,117506117932,11652924126,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r234,fg73r248,fg73r162,fg73r169,fg73r249,fg73r86,fg73r244,fg73r168],[12,149448576804,23557616136,12609773616,765859845976,79966029576,233058483150,372893539572,165476207522,379899381306,55526518509,55526517249,684502151368,3614143692,136208734731,113362899906,11652924126,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r50,fg73r111,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r162,fg73r169,fg73r249,fg73r86,fg73r245,fg73r246,fg73r168],[12,149448576804,23557616136,12609773616,1409303306124,222056720096,79966029576,233058483150,1549187717116,587273886640,1645292417400,1305991438088,3614143692,252737975991,113362899906,233058483780,23305848252,13327671576]⟩,⟨[fg73r155,fg73r63,fg73r84,fg73r156,fg73r94,fg73r50,fg73r73,fg73r81,fg73r157,fg73r233,fg73r226,fg73r162,fg73r169,fg73r249,fg73r86,fg73r245,fg73r246,fg73r168],[12,149448576804,23557616136,12609773616,222056720096,1409303306124,79966029576,233058483150,1771244437212,587273886640,1645292417400,1305991438088,3614143692,252737975991,113362899906,233058483780,23305848252,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r198,fg73r33,fg73r73,fg73r66,fg73r67,fg73r68,fg73r196,fg73r233,fg73r224,fg73r226,fg73r199,fg73r171,fg73r230,fg73r250],[12,23557616136,12609773616,114504911677,174020033937,8873806359,78717973884,79966029576,23305848252,119695583244,147398583660,204505183320,49514684765,39358986942,-104193922326,-191393010668,-149448576804,3614143692,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r198,fg73r33,fg73r73,fg73r66,fg73r67,fg73r68,fg73r196,fg73r233,fg73r224,fg73r226,fg73r172,fg73r173,fg73r230,fg73r250],[12,23557616136,12609773616,114504911677,174020033937,8873806359,78717973884,79966029576,23305848252,119695583244,147398583660,204505183320,49514684765,39358986942,-104193922326,-141576818400,49816192268,3614143692,13327671576]⟩,⟨[fg73r155,fg73r84,fg73r156,fg73r94,fg73r23,fg73r198,fg73r33,fg73r73,fg73r66,fg73r67,fg73r68,fg73r196,fg73r233,fg73r224,fg73r226,fg73r174,fg73r175,fg73r230,fg73r250],[12,23557616136,12609773616,114504911677,174020033937,8873806359,78717973884,79966029576,23305848252,119695583244,147398583660,204505183320,49514684765,39358986942,-104193922326,41944433864,149448576804,3614143692,13327671576]⟩]
private theorem fg73k10:FQ.allOk 18 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r155,fg73r63,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r77,fg73r178,fg73r74,fg73r212,fg73r213,fg73r251,fg73r252,fg73r216],[6,74724288402,101689291692,91835105010,94268812826,63537232690,49388304330,49388304330,39983014788,11652924126,59847791622,77686161050,100195712556,59417621718,11778808068,6304886808,1807071846,35305848435,35305848435,6663835788]⟩,⟨[fg73r155,fg73r63,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r77,fg73r178,fg73r179,fg73r75,fg73r217,fg73r251,fg73r253,fg73r219],[6,74724288402,101689291692,91835105010,94268812826,63537232690,49388304330,49388304330,39983014788,11652924126,59847791622,77686161050,100195712556,59417621718,11778808068,6304886808,1807071846,35305848435,35305848435,6663835788]⟩,⟨[fg73r155,fg73r63,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r77,fg73r178,fg73r179,fg73r180,fg73r181,fg73r251,fg73r254,fg73r182],[6,74724288402,101689291692,91835105010,94268812826,63537232690,49388304330,49388304330,39983014788,11652924126,59847791622,77686161050,100195712556,59417621718,11778808068,6304886808,1807071846,35305848435,35305848435,6663835788]⟩,⟨[fg73r155,fg73r63,fg73r94,fg73r111,fg73r73,fg73r66,fg73r196,fg73r178,fg73r162,fg73r179,fg73r180,fg73r181,fg73r255,fg73r256,fg73r182,fg73r221,fg73r222,fg73r105,fg73r236],[2,24908096134,276765690998,44786289638,13327671596,776861600,15537232210,51343106276,60750358308,3926269356,2101628936,602357282,136971862427,136971862427,2221278596,258406492644,188760626270,7519478106,3107446442]⟩,⟨[fg73r155,fg73r63,fg73r23,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r68,fg73r196,fg73r119,fg73r69,fg73r185,fg73r186,fg73r257,fg73r258,fg73r162,fg73r181,fg73r251,fg73r189],[6,74724288402,47376389370,19679493471,19679493471,39983014788,11652924126,59847791622,108951223422,72334779504,11658038184,101689291692,6745939447,1467027184,11778808068,6304886808,37581515916,1807071846,18083694876,6663835788]⟩,⟨[fg73r155,fg73r94,fg73r73,fg73r66,fg73r68,fg73r81,fg73r107,fg73r166,fg73r157,fg73r178,fg73r185,fg73r259,fg73r260,fg73r170,fg73r261,fg73r262,fg73r214,fg73r220,fg73r255],[3,52001557921,19991507394,5826462063,28019241244,29923895811,84700691197,37362144201,1156912075,-19679493471,1156919875,5889404034,3152443404,19901770719,3331917894,903535923,56132472956,40426789730,2710607769]⟩,⟨[fg73r155,fg73r23,fg73r73,fg73r66,fg73r67,fg73r81,fg73r119,fg73r69,fg73r178,fg73r185,fg73r186,fg73r260,fg73r170,fg73r261,fg73r262,fg73r263,fg73r264,fg73r255,fg73r171],[6,83543779122,39983014788,11652924126,31146192753,28701598869,36982996860,101689291692,-39358986942,2313839750,85857603272,6304886808,39803541438,6663835788,1807071846,11778808068,19632558384,5421215538,-74724288402]⟩,⟨[fg73r155,fg73r23,fg73r73,fg73r66,fg73r67,fg73r81,fg73r119,fg73r69,fg73r178,fg73r185,fg73r186,fg73r260,fg73r261,fg73r262,fg73r263,fg73r264,fg73r255,fg73r172,fg73r173],[6,83543779122,39983014788,11652924126,31146192753,28701598869,36982996860,101689291692,-39358986942,2313839750,85857603272,6304886808,6663835788,1807071846,11778808068,19632558384,5421215538,-14895445304,24908096134]⟩,⟨[fg73r155,fg73r23,fg73r73,fg73r66,fg73r81,fg73r119,fg73r69,fg73r166,fg73r178,fg73r185,fg73r186,fg73r260,fg73r265,fg73r266,fg73r255,fg73r263,fg73r267,fg73r214,fg73r175],[12,167087558244,79966029576,23305848252,119695583244,11673608214,203378583384,69841493928,-78717973884,4627679500,171715206544,12609773616,13327671576,3614143692,18536419137,23557616136,8118924015,23452204692,79607082876]⟩]
private theorem fg73k11:FQ.allOk 19 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r155,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r166,fg73r185,fg73r212,fg73r257,fg73r258,fg73r170,fg73r265,fg73r268,fg73r251,fg73r269],[6,101689291692,91835105010,94268812826,63537232690,19679493471,19679493471,39983014788,11652924126,59847791622,77686161050,74724288402,29708810859,1526733555,11778808068,4778153253,174920000958,6663835788,1807071846,29884632897,5421215538]⟩,⟨[fg73r155,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r69,fg73r166,fg73r185,fg73r257,fg73r258,fg73r170,fg73r265,fg73r268,fg73r251,fg73r270],[18,259705528644,244349459166,205373944606,158998696418,59038480413,59038480413,119949044364,34958772378,179543374866,217937701006,45362346432,224172865206,73548504645,35336424204,18914660424,496347021738,19991507364,5421215538,94234099356,16263646614]⟩,⟨[fg73r155,fg73r94,fg73r23,fg73r198,fg73r73,fg73r66,fg73r68,fg73r81,fg73r196,fg73r166,fg73r178,fg73r185,fg73r257,fg73r258,fg73r170,fg73r271,fg73r262,fg73r270,fg73r272,fg73r251],[3,50844645846,30182968477,23831978660,19991507394,5826462063,12852076551,29923895811,23177842168,37362144201,-19679493471,16826860151,5889404034,3152443404,66911591547,3331917894,903535923,19668230035,13004394247,11752455207]⟩,⟨[fg73r155,fg73r94,fg73r23,fg73r50,fg73r198,fg73r33,fg73r64,fg73r73,fg73r66,fg73r67,fg73r196,fg73r69,fg73r166,fg73r178,fg73r257,fg73r258,fg73r170,fg73r271,fg73r262,fg73r273,fg73r251],[9,34524557328,90548905431,7659255001,63836680979,50480580453,50480580453,59974522182,17479386189,89771687433,77192781505,118009380210,112086432603,41922680493,17668212102,9457330212,200734774641,9995753682,2710607769,19991507364,35257365621]⟩]
private theorem fg73k12:FQ.allOk 20 fg73c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x261r11:MixRules62 .aux 64 ⟨40000003000,40000003000,-30161760924,6559831157,33440169243,-40000000000,5402911282,0,12454048067,23051784718,1942154021,9974631937,-30375179154,6663835798,1963134678,1050814468,301178641⟩ 1110639298:=by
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
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 1 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos um ut erz az z0x0 z0x1 d0x1 d1x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.cz av ur erz az z0x0 z0x1 d0x1 d1x1 d2x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 fg73k0 1 d2x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez hz.hw z0x0 z0x1 d0x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ez ezr hz.hw z0x0 z0x1 d0x1 d2x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez hz.hw z0x0 z0x1 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez hz.hw z0x0 z0x1 d0x1 d2x0 d3x0
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 ut ezr z0x0 z0x1 d0x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr z0x0 z0x1 d0x1 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 ut ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.pay.pole.1 re ut ez ezr z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 17 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.pay.pole.1 re ut ez ezr z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw z0x0 z0x1 d0x1 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 21 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.pay.pole.1 re ut ez ezr z0x0 z0x1 d0x1 d2x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez hz.hw z0x0 z0x1 d0x1 d2x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x1 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d5x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 26 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.pay.pole.1 re ut ez ezr z0x0 z0x1 d0x1 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 fg73k0 1 d2x0 d4x0)
       ·exact False.elim (FQ.f3 fg73k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr z0x0 z0x1 d0x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.pole.1 ut ezr z0x0 z0x1 d0x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr z0x0 z0x1 d0x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr z0x0 z0x1 d0x1 d3x0 d4x0
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x1 d2x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr z0x0 z0x1 d0x1 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz re ut hz.hw z0x0 z0x1 d0x1 d2x0 d2x3 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.pay.pole.1 re ut ez ezr z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.pay.pole.1 re ut ez ezr z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.pos um ut erz az z0x0 z0x1 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.pay.floor av ezr erz z0x0 z0x1 d0x1 d0x2 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.pole.1 re ut av erz z0x0 z0x1 d0x1 d0x2 d1x0
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 fg73k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.cz ur erz az z0x0 z0x1 d0x0 d0x2 d1x1 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz h.oddLimit av yn erz z0x0 z0x1 d0x1 d1x1 d2x1
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 re ut av erz z0x0 z0x1 d0x0 d1x1
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d5x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (16) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 2 ζ h.q.hc h.q.hL h.q.hK h.cz h.pay.pos ut z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.cz h.pay.pos ut ay ez z0x1 d0x0 d0x1 d0x2 d1x0 d5x1 d6x0 d7x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 13 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2 d5x3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 5 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d4x3 d4x5 ve
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 7 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d3x1 d4x0 d4x5 ve
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 fg73k4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d1x1 d2x0 d3x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz uk kwz z0x0 z0x1 d0x1 d0x2 d1x0 d1x1 d2x0 d2x2 d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut uv uk ez kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases step53 p (2509) with d2x0|d2x0
     ·rcases splitMultiple53 hb0 (by decide) (-49) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hK h.cz h.pay.pole.1 h.pay.floor ut av cm ie z0x1 d0x0 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.pay.pole.1 h.pay.floor ut av uk cm hg ie z0x1 d0x0 d1x1 d3x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases step53 w (-646) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hK h.cz ie lf z0x1 d0x0 d1x1 d3x0 d4x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz hg lf z0x1 d0x0 d1x1 d3x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor lf z0x1 d0x0 d1x1 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor lf z0x1 d0x0 d1x1 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor lf z0x1 d0x0 d1x1 d3x0 d6x0 d6x1
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor cm z0x1 d0x0 d1x1 d2x0 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor cm hg z0x1 d0x0 d1x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uk cm hg lf z0x1 d0x0 d1x1 d3x0 d6x0 d6x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.q.hK h.cz cm hg z0x1 d0x0 d1x1 d2x0 d3x0 d4x0 d4x1 d4x2
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 fg73k0 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz um uk cm hg z0x1 d0x0 d1x1 d2x0 d3x1 d3x2 d4x1 d4x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 19 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos un ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
    ·exact False.elim (FQ.f3 fg73k2 1 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 2 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
    ·exact False.elim (FQ.f3 fg73k2 1 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 2 z0x0 d1x0)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 20 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d1x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d0x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos un ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos un ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 23 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos un ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d0x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 fg73k2 3 z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 fg73k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 5 z0x0 d3x0)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 fg73k2 6 z0x0 d0x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 7 z0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 6 z0x0 d1x1)
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 24 ζ h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos un ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 18 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg gr her z0x0 z0x2 d0x1 d1x2 d2x0
    ·exact False.elim (FQ.f3 fg73k2 8 d0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 9 d0x0 d1x0)
    ·exact False.elim (FQ.f3 fg73k2 10 d0x0 d1x1)
    ·exact False.elim (FQ.f3 fg73k2 11 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor um ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 fg73k2 12 z0x0 d0x0)
   ·exact False.elim (FQ.f3 fg73k2 13 z0x0 d0x1)
   ·exact False.elim (FQ.f3 fg73k2 14 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor um ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 fg73k2 15 z0x0 d0x0)
   ·exact False.elim (FQ.f3 fg73k2 16 z0x0 d0x1)
   ·exact False.elim (FQ.f3 fg73k2 17 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor um ut uv av cm gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 fg73k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 23 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 fg73k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
      ·rcases step53 k (9) with d5x0|d5x0
       ·exact False.elim (FQ.f8 fg73k5 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hk d0x0 d1x0 d5x0)
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 24 ζ h.q.hc h.q.he.2 h.cz h.pay.pos ut ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.cz h.pay.pos av hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x0 d6x1
      ·rcases step53 k (10) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 25 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 26 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 25 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos um av hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x1 d6x2
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 fg73k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur ue hs rv lmu xmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 27 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 ut ur ue hk hs rv g0x0 wax0 wax1 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 2 ζ h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos un ut av cm hk hs lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 5 ζ h.q.he.2 h.cz h.pay.pos un ut uv cm ie hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 fg73k0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 6 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 ut ur ue hk hs rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 7 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 ut ur ue hk hs rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 8 ζ h.q.hi h.cz h.pay.pos ut ur ue cm hk hs rv xmu y2 y d0x0 d1x0 d1x1 d2x0 d3x1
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
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 fg73k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 fg73k5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x1 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (FQ.f6 fg73k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (42) with d4x0|d4x0
       ·exact False.elim (FQ.f5 fg73k3 0 h.q.ha hg high.eq d1x1 d2x0 d4x0)
       ·rcases step53 p (158) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 0 ζ h.q.hc h.q.hX h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 1 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d3x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0
      ·exact False.elim (FQ.f3 fg73k2 18 h.q.he.2 d1x1 d2x0 d3x0)
     ·exact False.elim (FQ.f6 fg73k4 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.cz ut high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.cz ut high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq g0x0 g0x1 y y2

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
