import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofA3263x288
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpa582d53137r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpa582d53137r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpa582d53137r2:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lpa582d53137r3:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lpa582d53137r4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpa582d53137r5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpa582d53137r6:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpa582d53137r7:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpa582d53137r8:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpa582d53137r9:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lpa582d53137r10:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lpa582d53137r11:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpa582d53137r12:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def lpa582d53137r13:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpa582d53137r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lpa582d53137r15:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpa582d53137r16:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpa582d53137r17:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lpa582d53137r18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpa582d53137r19:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpa582d53137r20:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpa582d53137r21:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpa582d53137r22:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpa582d53137r23:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpa582d53137r24:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpa582d53137r25:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpa582d53137r26:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa582d53137r27:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lpa582d53137r28:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpa582d53137r29:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpa582d53137r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lpa582d53137r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lpa582d53137r32:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpa582d53137r33:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpa582d53137r34:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpa582d53137r35:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def lpa582d53137r36:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpa582d53137r37:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def lpa582d53137r38:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lpa582d53137r39:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa582d53137r40:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpa582d53137r41:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpa582d53137r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def lpa582d53137r43:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def lpa582d53137r44:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpa582d53137r45:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (10600397611) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7484816471) (.v 3))) (.mul (15992632671) (.sub (.v 4) (.v 5)))) (.mul (-23477433142) (.v 6))) (.mul (769719451) (.sub (.v 7) (.v 5)))) (.mul (8024429180) (.v 8))) (.mul (854635224) (.v 9))) (.mul (2788799831) (.v 10))) (.mul (3911725813) (.v 11))) (.mul (1140340250) (.v 12))) (.mul (249998776) (.v 13))) (.mul (651954285) (.v 14))) (.k 0)
private noncomputable def lpa582d53137r46:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpa582d53137r47:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def lpa582d53137r48:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpa582d53137r49:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa582d53137r50:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpa582d53137r51:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpa582d53137r52:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpa582d53137r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lpa582d53137r54:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lpa582d53137r55:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def lpa582d53137r56:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpa582d53137r57:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpa582d53137r58:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa582d53137r59:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def lpa582d53137r60:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpa582d53137r61:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpa582d53137r62:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpa582d53137r63:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpa582d53137r64:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpa582d53137r65:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpa582d53137r66:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpa582d53137r67:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpa582d53137r68:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpa582d53137r69:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa582d53137r70:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpa582d53137r71:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpa582d53137r72:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpa582d53137r73:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpa582d53137r74:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def lpa582d53137r75:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpa582d53137r76:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpa582d53137r77:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpa582d53137r78:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def lpa582d53137r79:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def lpa582d53137r80:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def lpa582d53137r81:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpa582d53137r82:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpa582d53137r83:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpa582d53137r84:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpa582d53137r85:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpa582d53137r86:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpa582d53137r87:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpa582d53137r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lpa582d53137r89:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa582d53137r90:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpa582d53137r91:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpa582d53137r92:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpa582d53137r93:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpa582d53137r94:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpa582d53137r95:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpa582d53137r96:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa582d53137r97:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpa582d53137r98:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa582d53137r99:FQ.R:=.le (.v 15) (.k 10)
private noncomputable def lpa582d53137r100:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 15)
private noncomputable def lpa582d53137r101:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa582d53137r102:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa582d53137r103:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa582d53137r104:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa582d53137r105:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpa582d53137r106:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa582d53137r107:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpa582d53137r108:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa582d53137r109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa582d53137r110:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa582d53137r111:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa582d53137r112:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa582d53137r113:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa582d53137r114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpa582d53137r115:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpa582d53137r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpa582d53137r117:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpa582d53137r118:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpa582d53137r119:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpa582d53137r120:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpa582d53137r121:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpa582d53137r122:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa582d53137r123:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpa582d53137r124:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpa582d53137r125:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpa582d53137r126:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (10600397611) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7484816471) (.v 3))) (.mul (15992632671) (.sub (.v 4) (.v 5)))) (.mul (-23477433142) (.v 6))) (.mul (769719451) (.sub (.v 7) (.v 5)))) (.mul (8024429180) (.v 8))) (.mul (27255329671) (.v 6))) (.mul (854635224) (.v 9))) (.mul (2788799831) (.v 10))) (.mul (-15090665610) (.v 11))) (.mul (3911725813) (.v 12))) (.mul (1140340250) (.v 13))) (.mul (249998776) (.v 14))) (.mul (651954285) (.v 15))) (.k 0)
private noncomputable def lpa582d53137r127:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def lpa582d53137r128:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpa582d53137r129:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpa582d53137r130:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def lpa582d53137r131:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpa582d53137r132:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa582d53137r133:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def lpa582d53137r134:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpa582d53137r135:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpa582d53137r136:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpa582d53137r137:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def lpa582d53137r138:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lpa582d53137r139:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpa582d53137r140:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa582d53137r141:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpa582d53137r142:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpa582d53137r143:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def lpa582d53137r144:FQ.R:=.le (.mul (4) (.k 32)) (.v 13)
private noncomputable def lpa582d53137r145:FQ.R:=.le (.mul (3) (.k 32)) (.v 14)
private noncomputable def lpa582d53137r146:FQ.R:=.le (.mul (15) (.k 32)) (.v 15)
private noncomputable def lpa582d53137r147:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lpa582d53137r148:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpa582d53137r149:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def lpa582d53137r150:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa582d53137r151:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpa582d53137r152:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa582d53137r153:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def lpa582d53137r154:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpa582d53137r155:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpa582d53137r156:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpa582d53137r157:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def lpa582d53137r158:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpa582d53137r159:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpa582d53137r160:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpa582d53137r161:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpa582d53137r162:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpa582d53137r163:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpa582d53137r164:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lpa582d53137r165:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpa582d53137r166:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa582d53137r167:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def lpa582d53137r168:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lpa582d53137r169:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpa582d53137r170:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lpa582d53137r171:FQ.R:=.le (.mul (2) (.k 32)) (.v 13)
private noncomputable def lpa582d53137r172:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def lpa582d53137r173:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lpa582d53137r174:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def lpa582d53137r175:FQ.R:=.le (.mul (7) (.k 32)) (.v 15)
private noncomputable def lpa582d53137r176:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def lpa582d53137r177:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lpa582d53137r178:FQ.R:=.le (.mul (2) (.k 32)) (.v 11)
private noncomputable def lpa582d53137r179:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpa582d53137r180:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpa582d53137r181:FQ.R:=.eq (.v 11) (.mul (3) (.k 32))
private noncomputable def lpa582d53137r182:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpa582d53137r183:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 32))
private noncomputable def lpa582d53137r184:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpa582d53137r185:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpa582d53137r186:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def lpa582d53137r187:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpa582d53137r188:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpa582d53137r189:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpa582d53137r190:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lpa582d53137r191:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lpa582d53137r192:FQ.R:=.le (.mul (3) (.k 32)) (.v 15)
private noncomputable def lpa582d53137r193:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lpa582d53137r194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def lpa582d53137r195:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpa582d53137r196:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpa582d53137r197:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpa582d53137r198:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa582d53137r199:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lpa582d53137r200:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa582d53137r201:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpa582d53137r202:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpa582d53137r203:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpa582d53137r204:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def lpa582d53137r205:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpa582d53137r206:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def lpa582d53137r207:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpa582d53137r208:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpa582d53137r209:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa582d53137r210:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa582d53137r211:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpa582d53137r212:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpa582d53137r213:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa582d53137r214:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa582d53137r215:FQ.R:=.eq (.v 11) (.mul (2) (.k 32))
private noncomputable def lpa582d53137r216:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def lpa582d53137r217:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lpa582d53137r218:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpa582d53137r219:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def lpa582d53137r220:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpa582d53137r221:FQ.R:=.le (.v 17) (.mul (2) (.k 32))
private noncomputable def lpa582d53137r222:FQ.R:=.le (.v 17) (.mul (3) (.k 32))
private noncomputable def lpa582d53137r223:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def lpa582d53137r224:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lpa582d53137r225:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpa582d53137c0:List FQ.C:=[⟨[lpa582d53137r0,lpa582d53137r1],[1,1]⟩,⟨[lpa582d53137r1,lpa582d53137r0],[1,1]⟩,⟨[lpa582d53137r2,lpa582d53137r3],[1,1]⟩]
private theorem lpa582d53137k0:FQ.allOk 1 lpa582d53137c0=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c1:List FQ.C:=[⟨[lpa582d53137r4,lpa582d53137r5],[1,1]⟩]
private theorem lpa582d53137k1:FQ.allOk 3 lpa582d53137c1=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c2:List FQ.C:=[⟨[lpa582d53137r6,lpa582d53137r7,lpa582d53137r8,lpa582d53137r9,lpa582d53137r10],[4,4,4,1,4]⟩,⟨[lpa582d53137r11,lpa582d53137r12,lpa582d53137r13,lpa582d53137r14,lpa582d53137r15,lpa582d53137r16,lpa582d53137r17],[10,12,-6,1,-6,2,10]⟩,⟨[lpa582d53137r11,lpa582d53137r18,lpa582d53137r19,lpa582d53137r20,lpa582d53137r21,lpa582d53137r22],[2,1,1,1,-3,1]⟩]
private theorem lpa582d53137k2:FQ.allOk 6 lpa582d53137c2=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c3:List FQ.C:=[⟨[lpa582d53137r6,lpa582d53137r23,lpa582d53137r24,lpa582d53137r25,lpa582d53137r26,lpa582d53137r27,lpa582d53137r28,lpa582d53137r29,lpa582d53137r30],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa582d53137r6,lpa582d53137r23,lpa582d53137r24,lpa582d53137r25,lpa582d53137r26,lpa582d53137r27,lpa582d53137r28,lpa582d53137r29,lpa582d53137r31],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpa582d53137k3:FQ.allOk 8 lpa582d53137c3=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c4:List FQ.C:=[⟨[lpa582d53137r11,lpa582d53137r18,lpa582d53137r32,lpa582d53137r25,lpa582d53137r33,lpa582d53137r34,lpa582d53137r35,lpa582d53137r36,lpa582d53137r37,lpa582d53137r38],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpa582d53137r6,lpa582d53137r18,lpa582d53137r24,lpa582d53137r39,lpa582d53137r27,lpa582d53137r40,lpa582d53137r41,lpa582d53137r42,lpa582d53137r43,lpa582d53137r44],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem lpa582d53137k4:FQ.allOk 9 lpa582d53137c4=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c5:List FQ.C:=[⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r6,lpa582d53137r48,lpa582d53137r49,lpa582d53137r50,lpa582d53137r51,lpa582d53137r52,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r56,lpa582d53137r57,lpa582d53137r58,lpa582d53137r59],[12,96293150160,13684083000,73483995172,205934876588,26860388080,46940709756,10255622688,100574112732,-9024255373,2999985312,7823451420,252558411680,67108514760,281729197704,53720584160]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r6,lpa582d53137r60,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r52,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r56,lpa582d53137r57,lpa582d53137r58,lpa582d53137r61],[4,32097716720,4561361000,42401526444,64000,77598421556,15646903252,3418540896,33524704244,-7484800471,999995104,2607817140,119999988000,22369504920,93909732568,26860324080]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r62,lpa582d53137r24,lpa582d53137r48,lpa582d53137r49,lpa582d53137r50,lpa582d53137r51,lpa582d53137r52,lpa582d53137r63,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r57,lpa582d53137r64],[4,32097716720,4561361000,42401526444,119327811260,30643523272,46954898284,15646903252,3418540896,33524704244,51508206124,15992632671,999995104,2607817140,22369504920,114004306772]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r62,lpa582d53137r6,lpa582d53137r48,lpa582d53137r49,lpa582d53137r50,lpa582d53137r51,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r56,lpa582d53137r65,lpa582d53137r66,lpa582d53137r58],[12,96293150160,13684083000,53720584160,73483995172,205934876588,26860388080,46940709756,10255622688,-9024255373,2999985312,7823451420,252558411680,33465597972,201148225464,228008613544]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r6,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r67,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r68,lpa582d53137r69,lpa582d53137r66,lpa582d53137r70,lpa582d53137r71],[4,32097716720,4561361000,42401590444,77598421556,15646903252,3418540896,11155199324,15992632671,999995104,2607817140,119999988000,46954898284,67049408488,93909732568,114004306772]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r6,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r67,lpa582d53137r72,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r68,lpa582d53137r66,lpa582d53137r70,lpa582d53137r73],[4,32097716720,4561361000,15541202364,77598421556,15646903252,3418540896,11155199324,26860388080,15992632671,999995104,2607817140,-770196648,67049408488,93909732568,67049408488]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r6,lpa582d53137r48,lpa582d53137r51,lpa582d53137r52,lpa582d53137r75,lpa582d53137r76,lpa582d53137r63,lpa582d53137r72,lpa582d53137r77,lpa582d53137r53,lpa582d53137r78,lpa582d53137r79],[4,32097716720,4561361000,999995104,42401526444,77598421556,3418540896,11155199324,20615832984,24123176856,93909732568,2737211224,67049408488,15992632671,15646903252,2607817140]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r6,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r52,lpa582d53137r75,lpa582d53137r76,lpa582d53137r63,lpa582d53137r72,lpa582d53137r77,lpa582d53137r80,lpa582d53137r81],[4,32097716720,4561361000,999995104,42401526444,77598421556,15646903252,3418540896,11155199324,20615832984,24123176856,93909732568,2737211224,67049408488,15992632671,2607817140]⟩]
private theorem lpa582d53137k5:FQ.allOk 15 lpa582d53137c5=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c6:List FQ.C:=[⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r84,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r85,lpa582d53137r86,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r89],[12,96293150160,13684083000,2999985312,376488169185,943158548114,53773186824,25217411023,232795264668,46940709756,1889223195,16614586442,33820235604,582565133820,-106118444343,7823451420,8366399493]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r49,lpa582d53137r50,lpa582d53137r90,lpa582d53137r51,lpa582d53137r52,lpa582d53137r63,lpa582d53137r88,lpa582d53137r55,lpa582d53137r91,lpa582d53137r57,lpa582d53137r92],[2,16048858360,2280680500,499997552,1461439494729,1567429252614,38799210778,7823451626,294814094327,1709270448,16762352122,1472232403502,-139410730828,1303908570,36161957511,11184752460,330976051838]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r93,lpa582d53137r86,lpa582d53137r94,lpa582d53137r88,lpa582d53137r55,lpa582d53137r95,lpa582d53137r96,lpa582d53137r97],[4,32097716720,4561361000,999995104,16541363696,83150967318,77598421556,15646903252,11155199324,103677352168,85363380328,38983049548,-24577520951,2607817140,45216782706,1709270448,107526269892]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r98,lpa582d53137r99],[4,32097716720,4561361000,999995104,227835969968,211513398136,77598421556,15646903252,16431999764,33524704244,106865565176,129416614960,-24577520951,2607817140,22369504920,1709270448,660704716]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r51,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r98,lpa582d53137r100],[76,609856617680,86665859000,18999906976,45737117138,1474370009564,297291161788,576599743186,52878349534,636969380636,655608650460,872565198220,-202581150399,49548525660,425020593480,6036963745,516230105736]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r101],[4,32097716720,4561361000,999995104,125940447804,109617875972,32863999528,77598421556,15646903252,17092704480,33524704244,107526269892,61045797040,-24577520951,2607817140,22369504920,1709270448]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r95,lpa582d53137r102],[4,32097716720,4561361000,999995104,177218561244,143803284932,7224942808,77598421556,15646903252,33524704244,107526269892,78138501520,-24577520951,2607817140,22369504920,25639056720,1709270448]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r103],[4,32097716720,4561361000,999995104,131638015964,109617875972,32863999528,77598421556,15646903252,11395136320,33524704244,107526269892,61045797040,-24577520951,2607817140,22369504920,284878408]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r104],[4,32097716720,4561361000,999995104,143033152284,132408148612,32863999528,77598421556,15646903252,5697568160,33524704244,107526269892,72440933360,-24577520951,2607817140,22369504920,142439204]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r105,lpa582d53137r106,lpa582d53137r97],[4,32097716720,4561361000,999995104,14929611014,106762816337,77598421556,15646903252,11155199324,43986187814,25725257932,55517798151,-24577520951,2607817140,1617707687,91562761,49446858220]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r105,lpa582d53137r98],[20,160488583600,22806805000,4999975520,584205001585,1034442325620,534327825880,387992107780,78234516260,88767045980,167623521220,633868980480,-122887604755,13039085700,111847524600,165176179,8381176061]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r105,lpa582d53137r102],[4,32097716720,4561361000,999995104,104574567204,92525171492,49956704008,77598421556,15646903252,33524704244,90433565412,61045797040,-24577520951,2607817140,22369504920,854635224,854635224]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r107,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r105,lpa582d53137r108,lpa582d53137r97],[4,32097716720,4561361000,999995104,107220630142,77598421556,15646903252,11155199324,6091364092,23562811140,29387768372,45306109814,-24577520951,2607817140,1526144926,183125522,47615603000]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r105,lpa582d53137r98],[20,160488583600,22806805000,4999975520,1118532827465,1034442325620,387992107780,78234516260,88767045980,167623521220,534327825880,633868980480,-122887604755,13039085700,111847524600,165176179,8381176061]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r101],[4,32097716720,4561361000,999995104,18414177912,109617875972,107526269892,32863999528,77598421556,15646903252,17092704480,33524704244,61045797040,-24577520951,2607817140,22369504920,1709270448]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r105,lpa582d53137r102],[4,32097716720,4561361000,999995104,14141001792,92525171492,90433565412,49956704008,77598421556,15646903252,33524704244,61045797040,-24577520951,2607817140,22369504920,854635224,854635224]⟩]
private theorem lpa582d53137k6:FQ.allOk 16 lpa582d53137c6=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c7:List FQ.C:=[⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r103],[4,32097716720,4561361000,999995104,24111746072,109617875972,107526269892,32863999528,77598421556,15646903252,11395136320,33524704244,61045797040,-24577520951,2607817140,22369504920,284878408]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r104],[4,32097716720,4561361000,999995104,35506882392,132408148612,107526269892,32863999528,77598421556,15646903252,5697568160,33524704244,72440933360,-24577520951,2607817140,22369504920,142439204]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r105,lpa582d53137r109],[4,32097716720,4561361000,999995104,104574567204,92525171492,49956704008,77598421556,15646903252,33524704244,90433565412,61045797040,-24577520951,2607817140,22369504920,854635224,854635224]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r107,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r105,lpa582d53137r110,lpa582d53137r97],[12,96293150160,13684083000,2999985312,321661890426,232795264668,46940709756,33465597972,15527209446,68857178200,89994560336,135002701832,-73732562853,7823451420,4578434778,91562761,141015553780]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r111],[4,32097716720,4561361000,999995104,143033152284,132408148612,32863999528,77598421556,15646903252,5697568160,33524704244,107526269892,72440933360,-24577520951,2607817140,22369504920,142439204]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r95,lpa582d53137r112],[4,32097716720,4561361000,999995104,100301391084,143803284932,7224942808,77598421556,15646903252,33524704244,107526269892,78138501520,-24577520951,2607817140,22369504920,25639056720,1709270448]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r113,lpa582d53137r106,lpa582d53137r97],[12,96293150160,13684083000,2999985312,34225352524,423568249882,232795264668,46940709756,33465597972,184232191620,12467466316,192690208542,-73732562853,7823451420,3235415374,1892395970,277757189620]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r113,lpa582d53137r98],[20,160488583600,22806805000,4999975520,1084671710770,984889471920,387992107780,78234516260,108588187460,167623521220,534327825880,607440791840,-122887604755,13039085700,111847524600,330352358,8215999882]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r114,lpa582d53137r101],[100,802442918000,114034025000,24999877600,1504243055520,1369689368060,1939960538900,391172581300,975406991860,838117606100,2140067367440,429966166280,-614438023775,65195428500,559237623000,27404468993,15327292207]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r113,lpa582d53137r102],[44,353074883920,50174971000,10999946144,1616096436324,1428001793932,361503994808,853582637116,172115935772,368771746684,1131510855372,808245403280,-270352730461,28685988540,246064554120,5127811344,13674163584]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r107,lpa582d53137r93,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r113,lpa582d53137r108,lpa582d53137r97],[4,32097716720,4561361000,999995104,29387768372,112171122605,77598421556,15646903252,11155199324,16402320889,23562811140,45306109814,-24577520951,2607817140,763072463,946197985,70507776890]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r115,lpa582d53137r98],[20,160488583600,22806805000,4999975520,1122662231940,1034442325620,387992107780,78234516260,88767045980,167623521220,534327825880,633868980480,-122887604755,13039085700,111847524600,165176179,8381176061]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r113,lpa582d53137r102],[44,353074883920,50174971000,10999946144,484585580952,1428001793932,1131510855372,361503994808,853582637116,172115935772,368771746684,808245403280,-270352730461,28685988540,246064554120,5127811344,13674163584]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r113,lpa582d53137r109],[44,353074883920,50174971000,10999946144,484585580952,1428001793932,1131510855372,361503994808,853582637116,172115935772,368771746684,808245403280,-270352730461,28685988540,246064554120,5127811344,13674163584]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r107,lpa582d53137r93,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r113,lpa582d53137r110,lpa582d53137r97],[24,192586300320,27368166000,5999970624,195250569932,654102775930,465590529336,93881419512,66931195944,88951945484,122452907140,262374679034,-147465125706,15646902840,4578434778,946197985,404122701640]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r110,lpa582d53137r98],[60,481465750800,68420415000,14999926560,3371290219400,3123148118340,1163976323340,234703548780,253087043620,502870563660,1612894048380,1901606941440,-368662814265,39117257100,335542573800,165176179,24647999646]⟩]
private theorem lpa582d53137k7:FQ.allOk 16 lpa582d53137c7=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c8:List FQ.C:=[⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r111],[4,32097716720,4561361000,999995104,35506882392,132408148612,107526269892,32863999528,77598421556,15646903252,5697568160,33524704244,72440933360,-24577520951,2607817140,22369504920,142439204]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r116,lpa582d53137r106,lpa582d53137r97],[20,160488583600,22806805000,4999975520,19295741510,781440108530,387992107780,78234516260,55775996620,242345345220,63917982180,288796193830,-122887604755,13039085700,6470830748,2075521492,473713367280]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r116,lpa582d53137r98],[20,160488583600,22806805000,4999975520,1094582281510,1001407089820,387992107780,78234516260,105284663880,167623521220,537631349460,614047839000,-122887604755,13039085700,111847524600,330352358,8215999882]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r116,lpa582d53137r102],[20,160488583600,22806805000,4999975520,770717050980,719016424660,164319997640,387992107780,78234516260,167623521220,537631349460,390692507600,-122887604755,13039085700,111847524600,2563905672,5982446568]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r107,lpa582d53137r93,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r116,lpa582d53137r108,lpa582d53137r97],[12,96293150160,13684083000,2999985312,88163305116,363220904020,232795264668,46940709756,33465597972,68283774242,70688433420,135918329442,-73732562853,7823451420,3052289852,2075521492,234415504560]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r116,lpa582d53137r102],[20,160488583600,22806805000,4999975520,233085701520,719016424660,537631349460,164319997640,387992107780,78234516260,167623521220,390692507600,-122887604755,13039085700,111847524600,2563905672,5982446568]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r116,lpa582d53137r109],[20,160488583600,22806805000,4999975520,770717050980,719016424660,164319997640,387992107780,78234516260,167623521220,537631349460,390692507600,-122887604755,13039085700,111847524600,2563905672,5982446568]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r116,lpa582d53137r110,lpa582d53137r97],[36,288879450480,41052249000,8999955936,90771415002,1263381212406,698385794004,140822129268,100396793916,191310085340,285245130268,397377380866,-221197688559,23470354260,9156869556,1037760746,682491298760]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r84,lpa582d53137r48,lpa582d53137r50,lpa582d53137r85,lpa582d53137r87,lpa582d53137r117,lpa582d53137r88,lpa582d53137r55,lpa582d53137r118,lpa582d53137r89],[12,96293150160,13684083000,2999985312,379636874510,1062055754795,150123569769,10134589114,232795264668,46940709756,39161410178,616385369424,1982114148,-112415854993,7823451420,629741065,8366399493]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r88,lpa582d53137r55,lpa582d53137r118,lpa582d53137r57,lpa582d53137r92],[4,32097716720,4561361000,999995104,53499514444,21711690852,32863999528,77598421556,15646903252,78138501520,33524704244,141711678852,-42687754291,2607817140,1139513632,22369504920,95231206000]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r114,lpa582d53137r101],[4,32097716720,4561361000,999995104,55870060558,41888589734,77598421556,15646903252,47615603000,12026395930,77003371372,21498308314,-24577520951,2607817140,871196606,1526144926,183125522]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r52,lpa582d53137r63,lpa582d53137r87,lpa582d53137r94,lpa582d53137r88,lpa582d53137r55,lpa582d53137r57,lpa582d53137r105,lpa582d53137r98],[20,160488583600,22806805000,4999975520,601311664655,387992107780,78234516260,88767045980,167623521220,534327825880,116647817670,517221162810,-122887604755,13039085700,111847524600,165176179,8381176061]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r83,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r93,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r105,lpa582d53137r108,lpa582d53137r97],[4,32097716720,4561361000,999995104,77832861770,226623988468,29387768372,77598421556,15646903252,11155199324,250186799608,158618104048,-24577520951,2607817140,1526144926,183125522,47615603000]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r6,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r67,lpa582d53137r93,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r119,lpa582d53137r106],[4,32097716720,4561361000,999995104,68646488312,21890345068,51002507048,77598421556,15646903252,17092704480,11155199324,87135988472,77092698480,-24577520951,2607817140,129416614960,1709270448]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r24,lpa582d53137r83,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r67,lpa582d53137r93,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r119,lpa582d53137r108],[4,32097716720,4561361000,999995104,11743723108,46480472852,51278177440,77598421556,15646903252,17092704480,11155199324,18213829768,42631619128,-24577520951,2607817140,61045797040,1709270448]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r84,lpa582d53137r48,lpa582d53137r50,lpa582d53137r67,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r119,lpa582d53137r109],[4,32097716720,4561361000,999995104,66247668018,14418277794,51278113440,77598421556,15646903252,11155199324,23562811140,29387768372,45306109814,-24577520951,2607817140,129416614960,1709270448]⟩]
private theorem lpa582d53137k8:FQ.allOk 16 lpa582d53137c8=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c9:List FQ.C:=[⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r67,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r119,lpa582d53137r110],[4,32097716720,4561361000,999995104,46306179458,57150038994,77598421556,15646903252,11395136320,11155199324,6470106660,46480472852,36759757574,-24577520951,2607817140,61045797040,284878408]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r33,lpa582d53137r48,lpa582d53137r50,lpa582d53137r90,lpa582d53137r67,lpa582d53137r93,lpa582d53137r63,lpa582d53137r86,lpa582d53137r88,lpa582d53137r55,lpa582d53137r119,lpa582d53137r111],[4,32097716720,4561361000,999995104,40608611298,62847607154,77598421556,15646903252,5697568160,11155199324,17865242980,35085336532,42457325734,-24577520951,2607817140,72440933360,142439204]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r24,lpa582d53137r33,lpa582d53137r48,lpa582d53137r51,lpa582d53137r67,lpa582d53137r120,lpa582d53137r107,lpa582d53137r85,lpa582d53137r86,lpa582d53137r87,lpa582d53137r88,lpa582d53137r78,lpa582d53137r79],[172,1380201818960,196138523000,42999789472,375024907872,139873573276,3336732126908,131456056164,479673570932,15541202364,1262835703306,15541202364,1418250478946,1341491115808,-352929512981,672816839836,112136137020]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r74,lpa582d53137r82,lpa582d53137r24,lpa582d53137r48,lpa582d53137r50,lpa582d53137r120,lpa582d53137r52,lpa582d53137r121,lpa582d53137r63,lpa582d53137r86,lpa582d53137r87,lpa582d53137r117,lpa582d53137r122,lpa582d53137r79],[84,674052051120,95788581000,20999897184,3964864373984,5692925435228,1629566852676,328584968292,43407242484,7202255148,9460705444,3574197847628,753580766640,1565782901160,43407242484,338602685299,54764159940]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r62,lpa582d53137r6,lpa582d53137r48,lpa582d53137r49,lpa582d53137r50,lpa582d53137r51,lpa582d53137r52,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r56,lpa582d53137r57,lpa582d53137r123,lpa582d53137r95],[12,96293150160,13684083000,281729197704,73483995172,205934876588,26860388080,46940709756,10255622688,100574112732,104980051399,2999985312,7823451420,252558411680,67108514760,456017227088,228008613544]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r62,lpa582d53137r24,lpa582d53137r48,lpa582d53137r49,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r57,lpa582d53137r123,lpa582d53137r95,lpa582d53137r113],[12,96293150160,13684083000,45835241788,94438123356,171749467628,61045797040,46940709756,100574112732,210254899196,139165460359,2999985312,7823451420,67108514760,729500498768,159637795624,5127811344]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r62,lpa582d53137r24,lpa582d53137r48,lpa582d53137r49,lpa582d53137r50,lpa582d53137r52,lpa582d53137r63,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r57,lpa582d53137r123,lpa582d53137r95,lpa582d53137r116],[12,96293150160,13684083000,11649832828,196994350236,154656763148,78138501520,46940709756,100574112732,244440308156,143438636479,2999985312,7823451420,67108514760,712407794288,176730500104,5127811344]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r62,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r76,lpa582d53137r63,lpa582d53137r77,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r56,lpa582d53137r124,lpa582d53137r125,lpa582d53137r89],[4,32097716720,4561361000,50767925937,77598421556,15646903252,629741065,194188377940,29197807476,11273411868,15992632671,999995104,2607817140,90802180524,155026967762,13943999155,2788799831]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r83,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r129,lpa582d53137r52,lpa582d53137r75,lpa582d53137r130,lpa582d53137r78,lpa582d53137r131,lpa582d53137r132,lpa582d53137r133,lpa582d53137r134],[12,13684083000,2999985312,109189860024,205934876588,26860388080,46940709756,10255622688,36183236212,33465597972,98033793308,96293150160,371222389928,45334758348,9024255373,7823451420,228008613544]⟩,⟨[lpa582d53137r126,lpa582d53137r127,lpa582d53137r6,lpa582d53137r48,lpa582d53137r128,lpa582d53137r51,lpa582d53137r52,lpa582d53137r75,lpa582d53137r130,lpa582d53137r78,lpa582d53137r131,lpa582d53137r135,lpa582d53137r136,lpa582d53137r137,lpa582d53137r138,lpa582d53137r139,lpa582d53137r133],[4,999995104,70656889464,70883324536,15646903252,3418540896,11155199324,44739009840,32097716720,18925652844,48400590080,6715097020,47190598564,26573906944,-4127267961,4561361000,2607817140]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r6,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r76,lpa582d53137r140,lpa582d53137r131,lpa582d53137r141,lpa582d53137r142,lpa582d53137r143,lpa582d53137r144,lpa582d53137r145,lpa582d53137r146],[6,48146575080,13092766085,110908329676,5489302658,23470354878,5127811344,16732798986,23822674146,38375719293,22667379174,-10107619364,67687696097,90543993660,6842041500,1499992656,3911725710]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r54,lpa582d53137r82,lpa582d53137r6,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r143,lpa582d53137r147,lpa582d53137r148,lpa582d53137r149,lpa582d53137r56,lpa582d53137r66,lpa582d53137r150],[12,96293150160,13684083000,273343371892,73483995172,205934876588,26860388080,46940709756,10255622688,33465597972,181087987320,-9024255373,2999985312,7823451420,252558411680,201148225464,228008613544]⟩]
private theorem lpa582d53137k9:FQ.allOk 16 lpa582d53137c9=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c10:List FQ.C:=[⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r67,lpa582d53137r151,lpa582d53137r107,lpa582d53137r93,lpa582d53137r152,lpa582d53137r153,lpa582d53137r86,lpa582d53137r87,lpa582d53137r154,lpa582d53137r128,lpa582d53137r139,lpa582d53137r148],[1,8024429180,19399605389,3911725813,854635224,2788799831,8000,4592150051,3692735429,3885284591,8000,8284901480,6715097020,-7484816471,1140340250,249998776,651954285]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r48,lpa582d53137r51,lpa582d53137r67,lpa582d53137r151,lpa582d53137r107,lpa582d53137r93,lpa582d53137r152,lpa582d53137r153,lpa582d53137r86,lpa582d53137r87,lpa582d53137r154,lpa582d53137r128,lpa582d53137r139,lpa582d53137r78,lpa582d53137r79],[1,8024429180,19399605389,854635224,2788799831,8000,4592150051,3692735429,3885284591,8000,8284901480,6715097020,-7484816471,1140340250,249998776,3911725813,651954285]⟩,⟨[lpa582d53137r45,lpa582d53137r46,lpa582d53137r47,lpa582d53137r62,lpa582d53137r6,lpa582d53137r48,lpa582d53137r50,lpa582d53137r51,lpa582d53137r52,lpa582d53137r155,lpa582d53137r53,lpa582d53137r54,lpa582d53137r55,lpa582d53137r56,lpa582d53137r57,lpa582d53137r92,lpa582d53137r156,lpa582d53137r157],[4,32097716720,4561361000,93909732568,42401590444,77598421556,15646903252,3418540896,33524704244,26860388080,-14199913491,999995104,2607817140,119999988000,22369504920,26860388080,26860388080,120770184648]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r6,lpa582d53137r83,lpa582d53137r48,lpa582d53137r128,lpa582d53137r51,lpa582d53137r158,lpa582d53137r52,lpa582d53137r75,lpa582d53137r159,lpa582d53137r76,lpa582d53137r130,lpa582d53137r78,lpa582d53137r131,lpa582d53137r160,lpa582d53137r134],[4,4561361000,999995104,31370173841,97016132987,77598421556,15646903252,2648821445,769719451,11155199324,6332829995,769719451,36097021492,32097716720,99676115648,15881305567,2607817140,63970530684]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r82,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r130,lpa582d53137r78,lpa582d53137r131,lpa582d53137r162,lpa582d53137r160,lpa582d53137r163],[60,68420415000,14999926560,138076540512,73086689444,348778798192,801665769396,362310553944,234703548780,51278113440,167327989860,335247042440,481465750800,944077495464,88597251228,68883029907,39117257100,684025840632]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r82,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r130,lpa582d53137r78,lpa582d53137r131,lpa582d53137r164,lpa582d53137r133,lpa582d53137r163],[60,68420415000,14999926560,138076540512,73086689444,348778798192,801665769396,362310553944,234703548780,51278113440,167327989860,335247042440,481465750800,944077495464,88597251228,68883029907,39117257100,684025840632]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r83,lpa582d53137r48,lpa582d53137r128,lpa582d53137r67,lpa582d53137r158,lpa582d53137r52,lpa582d53137r75,lpa582d53137r159,lpa582d53137r130,lpa582d53137r131,lpa582d53137r136,lpa582d53137r137,lpa582d53137r165,lpa582d53137r166,lpa582d53137r133],[4,4561361000,999995104,19932751136,77598421556,15646903252,9262441310,3418540896,1892758014,53008269772,3418540896,32097716720,43640426196,28264945720,25110299184,67882878832,14321898263,2607817140]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r83,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r129,lpa582d53137r52,lpa582d53137r75,lpa582d53137r78,lpa582d53137r131,lpa582d53137r141,lpa582d53137r139,lpa582d53137r167,lpa582d53137r168,lpa582d53137r149,lpa582d53137r169],[3,24073287540,27297465006,51483719147,6715097020,11735177439,2563905672,9045809053,8366399493,24508448327,68732309942,11333689587,-9024255373,3421020750,749996328,28501076693,1955862855,28501076693]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r83,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r129,lpa582d53137r52,lpa582d53137r75,lpa582d53137r78,lpa582d53137r131,lpa582d53137r141,lpa582d53137r170,lpa582d53137r171,lpa582d53137r148,lpa582d53137r172,lpa582d53137r169],[3,24073287540,27297465006,51483719147,6715097020,11735177439,2563905672,9045809053,8366399493,24508448327,68732309942,11333689587,-9024255373,28501076693,3421020750,749996328,1955862855,28501076693]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r83,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r129,lpa582d53137r52,lpa582d53137r75,lpa582d53137r78,lpa582d53137r131,lpa582d53137r141,lpa582d53137r173,lpa582d53137r171,lpa582d53137r174,lpa582d53137r175,lpa582d53137r169],[3,24073287540,27297465006,51483719147,6715097020,11735177439,2563905672,9045809053,8366399493,24508448327,68732309942,11333689587,-9024255373,28501076693,3421020750,749996328,1955862855,28501076693]⟩,⟨[lpa582d53137r126,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r52,lpa582d53137r75,lpa582d53137r140,lpa582d53137r152,lpa582d53137r131,lpa582d53137r141,lpa582d53137r142,lpa582d53137r176,lpa582d53137r177,lpa582d53137r178,lpa582d53137r179,lpa582d53137r169,lpa582d53137r180],[6,102967438294,13430194040,23470354878,5127811344,16732798986,3686835093,27078405608,9264868451,31932247625,-18048510746,45330061561,6842041500,1499992656,22264523724,3911725710,16165485576,-48146575080]⟩,⟨[lpa582d53137r126,lpa582d53137r83,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r129,lpa582d53137r52,lpa582d53137r75,lpa582d53137r131,lpa582d53137r141,lpa582d53137r176,lpa582d53137r177,lpa582d53137r179,lpa582d53137r169,lpa582d53137r181,lpa582d53137r182,lpa582d53137r183],[3,27297465006,51483719147,6715097020,11735177439,2563905672,9045809053,8366399493,24508448327,11333689587,-9024255373,3421020750,749996328,1955862855,28501076693,-3107832682,8024429180,20418333905]⟩,⟨[lpa582d53137r126,lpa582d53137r6,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r76,lpa582d53137r140,lpa582d53137r131,lpa582d53137r141,lpa582d53137r142,lpa582d53137r177,lpa582d53137r179,lpa582d53137r181,lpa582d53137r182,lpa582d53137r184,lpa582d53137r185],[6,13092766085,110908329676,5489302658,23470354878,5127811344,16732798986,23822674146,38375719293,22667379174,-10107619364,67687696097,1499992656,3911725710,-6215665364,16048858360,6842041500,9323444076]⟩,⟨[lpa582d53137r126,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r52,lpa582d53137r75,lpa582d53137r140,lpa582d53137r152,lpa582d53137r130,lpa582d53137r131,lpa582d53137r141,lpa582d53137r142,lpa582d53137r176,lpa582d53137r177,lpa582d53137r179,lpa582d53137r169,lpa582d53137r186],[6,102967438294,13430194040,23470354878,5127811344,16732798986,3686835093,27078405608,9264868451,25882051356,31932247625,-18048510746,45330061561,6842041500,1499992656,3911725710,16165485576,22264523724]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r127,lpa582d53137r24,lpa582d53137r161,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r78,lpa582d53137r131,lpa582d53137r187,lpa582d53137r188,lpa582d53137r189,lpa582d53137r138,lpa582d53137r139,lpa582d53137r133],[12,96293150160,2999985312,390514261852,3396836750,37427931564,46940709756,10255622688,33465597972,67049408488,155171836260,143018424900,97683666552,156623718318,-168129911790,45101349645,13684083000,7823451420]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r54,lpa582d53137r127,lpa582d53137r82,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r78,lpa582d53137r131,lpa582d53137r189,lpa582d53137r190,lpa582d53137r172],[60,481465750800,68420415000,14999926560,138076540512,73086689444,348778798192,801665769396,362310553944,234703548780,51278113440,167327989860,335247042440,462611744664,88597251228,-684025840632,68883029907,39117257100]⟩]
private theorem lpa582d53137k10:FQ.allOk 17 lpa582d53137c10=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c11:List FQ.C:=[⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r82,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r78,lpa582d53137r131,lpa582d53137r189,lpa582d53137r191,lpa582d53137r139,lpa582d53137r167,lpa582d53137r192],[60,481465750800,138076540512,73086689444,348778798192,801665769396,362310553944,234703548780,51278113440,167327989860,335247042440,462611744664,88597251228,-684025840632,68883029907,68420415000,14999926560,39117257100]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r54,lpa582d53137r6,lpa582d53137r48,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r187,lpa582d53137r189,lpa582d53137r143,lpa582d53137r147,lpa582d53137r148,lpa582d53137r149,lpa582d53137r193,lpa582d53137r56,lpa582d53137r66,lpa582d53137r194],[4,32097716720,4561361000,15541202364,50738033476,15646903252,3418540896,11155199324,13430194040,-13430194040,33502274360,-769719451,999995104,2607817140,82160994604,66279211840,67049408488,28541780156]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r54,lpa582d53137r82,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r129,lpa582d53137r78,lpa582d53137r131,lpa582d53137r189,lpa582d53137r147,lpa582d53137r148,lpa582d53137r149,lpa582d53137r56,lpa582d53137r65,lpa582d53137r195],[20,160488583600,22806805000,46025513504,267221923132,120770184648,78234516260,17092704480,335247042440,154203914888,29532417076,-228008613544,22961009969,4999975520,13039085700,87386784332,55775996620,228008613544]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r54,lpa582d53137r6,lpa582d53137r48,lpa582d53137r128,lpa582d53137r67,lpa582d53137r158,lpa582d53137r131,lpa582d53137r189,lpa582d53137r143,lpa582d53137r147,lpa582d53137r148,lpa582d53137r149,lpa582d53137r68,lpa582d53137r196,lpa582d53137r66,lpa582d53137r150],[4,32097716720,4561361000,144097952248,77598421556,15646903252,11155199324,3418540896,207671129580,67882878832,196128420104,-14321898263,999995104,2607817140,-87671141580,64464337936,67049408488,189141002568]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r127,lpa582d53137r82,lpa582d53137r6,lpa582d53137r48,lpa582d53137r128,lpa582d53137r158,lpa582d53137r159,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r198,lpa582d53137r143,lpa582d53137r199,lpa582d53137r139,lpa582d53137r133,lpa582d53137r200],[12,96293150160,2999985312,98180292968,48856724943,232795264668,46940709756,1889223195,39161410178,179306698670,188431012630,569852848372,35382963788,567069633544,-109896890733,13684083000,7823451420,8366399493]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r127,lpa582d53137r24,lpa582d53137r83,lpa582d53137r48,lpa582d53137r128,lpa582d53137r52,lpa582d53137r189,lpa582d53137r143,lpa582d53137r199,lpa582d53137r139,lpa582d53137r133,lpa582d53137r57,lpa582d53137r201,lpa582d53137r202,lpa582d53137r203,lpa582d53137r204],[60,481465750800,14999926560,11300767474488,11901980216948,1163976323340,234703548780,502870563660,6237423100200,13380286137000,-2526660322905,68420415000,39117257100,335542573800,2624247946820,1198787077540,241438807584,431599501728]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r127,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r128,lpa582d53137r52,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r143,lpa582d53137r199,lpa582d53137r139,lpa582d53137r133,lpa582d53137r57,lpa582d53137r203,lpa582d53137r205],[4,32097716720,999995104,3958281656,16431999764,77598421556,15646903252,33524704244,123958269656,31523500428,95231206000,124731072728,-24577520951,4561361000,2607817140,22369504920,1709270448,77323183112]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r127,lpa582d53137r83,lpa582d53137r161,lpa582d53137r48,lpa582d53137r128,lpa582d53137r52,lpa582d53137r197,lpa582d53137r189,lpa582d53137r198,lpa582d53137r143,lpa582d53137r199,lpa582d53137r139,lpa582d53137r133,lpa582d53137r57,lpa582d53137r206,lpa582d53137r207],[28,224684017040,6999965728,23868027040,132656443588,543188950892,109528322764,234672929708,38882062636,-16010255680,204032972240,234989875176,-52393715297,31929527000,18254719980,156586534440,23929786272,144663165448]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r127,lpa582d53137r62,lpa582d53137r48,lpa582d53137r128,lpa582d53137r52,lpa582d53137r197,lpa582d53137r189,lpa582d53137r208,lpa582d53137r143,lpa582d53137r199,lpa582d53137r139,lpa582d53137r133,lpa582d53137r57,lpa582d53137r209,lpa582d53137r210,lpa582d53137r56],[4,32097716720,999995104,165271727018,77598421556,15646903252,33524704244,46634090760,122809567800,1321409432,124731072728,-24577520951,4561361000,2607817140,22369504920,53763134946,1709270448,207948531906]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r127,lpa582d53137r62,lpa582d53137r24,lpa582d53137r48,lpa582d53137r128,lpa582d53137r52,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r143,lpa582d53137r199,lpa582d53137r139,lpa582d53137r133,lpa582d53137r57,lpa582d53137r211,lpa582d53137r212],[4,32097716720,999995104,31742637832,189995916788,77598421556,15646903252,33524704244,309995904788,93536045472,264836841368,215892163288,-41670225431,4561361000,2607817140,22369504920,32863999528,3418540896]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r54,lpa582d53137r127,lpa582d53137r24,lpa582d53137r83,lpa582d53137r48,lpa582d53137r128,lpa582d53137r158,lpa582d53137r52,lpa582d53137r159,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r198,lpa582d53137r143,lpa582d53137r213,lpa582d53137r133],[4,32097716720,4561361000,999995104,159408814372,108090051176,77598421556,15646903252,3418540896,11155199324,14913003280,34860467372,16330340360,37496558696,30386320136,70034418392,14321898263,2607817140]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r54,lpa582d53137r127,lpa582d53137r24,lpa582d53137r83,lpa582d53137r48,lpa582d53137r128,lpa582d53137r158,lpa582d53137r52,lpa582d53137r159,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r198,lpa582d53137r143,lpa582d53137r133,lpa582d53137r214],[4,32097716720,4561361000,999995104,159408814372,108090051176,77598421556,15646903252,3418540896,11155199324,14913003280,34860467372,16330340360,37496558696,30386320136,70034418392,2607817140,14321898263]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r82,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r93,lpa582d53137r159,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r198,lpa582d53137r215,lpa582d53137r180,lpa582d53137r216],[12,13684083000,2999985312,36799712090,187886365842,44908898826,46940709756,10255622688,33465597972,155017585809,118721937091,27189431173,18654384915,-62758782346,8613250108,-115340267192,-96293150160,7823451420]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r82,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r93,lpa582d53137r159,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r198,lpa582d53137r181,lpa582d53137r182,lpa582d53137r216],[12,13684083000,2999985312,36799712090,187886365842,44908898826,46940709756,10255622688,33465597972,155017585809,118721937091,27189431173,18654384915,-62758782346,8613250108,-83242550472,32097716720,7823451420]⟩,⟨[lpa582d53137r126,lpa582d53137r54,lpa582d53137r127,lpa582d53137r82,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r93,lpa582d53137r159,lpa582d53137r131,lpa582d53137r197,lpa582d53137r189,lpa582d53137r198,lpa582d53137r217,lpa582d53137r186,lpa582d53137r216],[12,13684083000,2999985312,36799712090,187886365842,44908898826,46940709756,10255622688,33465597972,155017585809,118721937091,27189431173,18654384915,-62758782346,8613250108,19047117032,96293150160,7823451420]⟩]
private theorem lpa582d53137k11:FQ.allOk 17 lpa582d53137c11=true:=by decide +kernel
@[reducible] private noncomputable def lpa582d53137c12:List FQ.C:=[⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r82,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r78,lpa582d53137r131,lpa582d53137r218,lpa582d53137r139,lpa582d53137r167,lpa582d53137r219,lpa582d53137r149,lpa582d53137r220],[30,240732875400,155240349,105426374629,174389399096,469715914605,112272247065,117351774390,25639056720,83663994930,167623521220,231305872332,113181655521,68883029907,34210207500,7499963280,85503230079,19558628550,85503230079]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r82,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r78,lpa582d53137r131,lpa582d53137r218,lpa582d53137r221,lpa582d53137r171,lpa582d53137r148,lpa582d53137r172,lpa582d53137r220],[30,240732875400,155240349,105426374629,174389399096,469715914605,112272247065,117351774390,25639056720,83663994930,167623521220,231305872332,113181655521,68883029907,85503230079,34210207500,7499963280,19558628550,85503230079]⟩,⟨[lpa582d53137r126,lpa582d53137r46,lpa582d53137r82,lpa582d53137r24,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r78,lpa582d53137r131,lpa582d53137r218,lpa582d53137r222,lpa582d53137r171,lpa582d53137r174,lpa582d53137r175,lpa582d53137r220],[30,240732875400,155240349,105426374629,174389399096,469715914605,112272247065,117351774390,25639056720,83663994930,167623521220,231305872332,113181655521,68883029907,85503230079,34210207500,7499963280,19558628550,85503230079]⟩,⟨[lpa582d53137r126,lpa582d53137r82,lpa582d53137r24,lpa582d53137r33,lpa582d53137r161,lpa582d53137r48,lpa582d53137r49,lpa582d53137r128,lpa582d53137r51,lpa582d53137r67,lpa582d53137r159,lpa582d53137r130,lpa582d53137r131,lpa582d53137r218,lpa582d53137r223,lpa582d53137r224,lpa582d53137r178,lpa582d53137r225,lpa582d53137r220],[6,3771689829,12357110821,6234402932,31137238060,93943182921,22454449413,23470354878,5127811344,16732798986,33524704244,48146575080,18895689345,12529725395,6842041500,1499992656,86926466028,3911725710,16165485576]⟩]
private theorem lpa582d53137k12:FQ.allOk 18 lpa582d53137c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x288:Rules53 .a 32 ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 0 ζ h.q.hc h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit re un ue yn ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 1 ζ h.q.hc h.bi h.pay.pos h.pay.pole.1 h.oddLimit re un ue yn ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa582d53137k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos av ezr erz z0x0 z0x1 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.so h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x2 d1x3 d2x0
     ·rcases step53 a (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit h.pay.pos ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 12 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa582d53137k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos av ezr erz z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa582d53137k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz av erz az z0x0 z0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x2 d1x3 d2x0
     ·rcases step53 a (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit h.pay.pos ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d1x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr z0x0 z0x1 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa582d53137k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.pos h.pay.pole.1 h.pay.floor re av ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut rb ez ezr erz az z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpa582d53137k2 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lpa582d53137k0 1 d1x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ay z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2 d3x3
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpa582d53137k2 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lpa582d53137k0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 7 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uk ez kwz z0x0 z0x1 z0x2 d0x0 d2x0 d2x2 d3x1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d0x0 d0x5 ve d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa582d53137k5 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 3 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.floor ut uv av uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 8 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 9 ζ h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 6 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa582d53137k12 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 7 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa582d53137k12 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 8 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa582d53137k12 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 9 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 10 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 uk ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa582d53137k12 3 ζ h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa582d53137k0 2 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 10 ζ h.bi h.so h.cz h.pay.pos ut uv ur ue ie hk rv lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 11 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv ie hk lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 12 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 uk ur ie hk rv xmu y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 13 ζ h.bi h.so h.cz h.pay.pos ut uv ur ue cm ie hk rv lmu xmu y d0x0 d1x1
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
   ·exact False.elim (FQ.f8 lpa582d53137k3 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpa582d53137k3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 14 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lpa582d53137k4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lpa582d53137k4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa582d53137k9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos um hg ie high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lpa582d53137k2 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpa582d53137k0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases step53 p (53) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 7 ζ h.q.hc h.q.hX h.q.hv.2 h.q.ha h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 8 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lpa582d53137k2 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 12 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 13 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa582d53137k11 14 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x288

section ProofsLocalPay71PriceProofA3263x286
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpb3c6613adar0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpb3c6613adar1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpb3c6613adar2:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lpb3c6613adar3:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lpb3c6613adar4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpb3c6613adar5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpb3c6613adar6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpb3c6613adar7:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpb3c6613adar8:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpb3c6613adar9:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpb3c6613adar10:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpb3c6613adar11:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 32))
private noncomputable def lpb3c6613adar12:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lpb3c6613adar13:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 3))
private noncomputable def lpb3c6613adar14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 32))
private noncomputable def lpb3c6613adar15:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lpb3c6613adar16:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpb3c6613adar17:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lpb3c6613adar18:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 4))
private noncomputable def lpb3c6613adar19:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpb3c6613adar20:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpb3c6613adar21:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpb3c6613adar22:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lpb3c6613adar23:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lpb3c6613adar24:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def lpb3c6613adar25:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpb3c6613adar26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lpb3c6613adar27:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpb3c6613adar28:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lpb3c6613adar29:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpb3c6613adar30:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpb3c6613adar31:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpb3c6613adar32:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpb3c6613adar33:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpb3c6613adar34:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpb3c6613adar35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpb3c6613adar36:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpb3c6613adar37:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lpb3c6613adar38:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpb3c6613adar39:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpb3c6613adar40:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lpb3c6613adar41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lpb3c6613adar42:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpb3c6613adar43:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpb3c6613adar44:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpb3c6613adar45:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def lpb3c6613adar46:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpb3c6613adar47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def lpb3c6613adar48:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lpb3c6613adar49:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpb3c6613adar50:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpb3c6613adar51:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpb3c6613adar52:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def lpb3c6613adar53:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def lpb3c6613adar54:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpb3c6613adar55:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpb3c6613adar56:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def lpb3c6613adar57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 32))
private noncomputable def lpb3c6613adar58:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpb3c6613adar59:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpb3c6613adar60:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lpb3c6613adar61:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def lpb3c6613adar62:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-23778125589) (.v 2))) (.mul (2321661048) (.v 3))) (.mul (14045419691) (.sub (.v 4) (.v 5)))) (.mul (-16367064739) (.v 6))) (.mul (2321653048) (.sub (.v 7) (.v 5)))) (.mul (7901869893) (.v 8))) (.mul (1150220487) (.v 9))) (.mul (6337804554) (.v 10))) (.mul (3857243972) (.v 11))) (.mul (671747329) (.v 12))) (.mul (268109679) (.v 13))) (.mul (642873979) (.v 14))) (.k 0)
private noncomputable def lpb3c6613adar63:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpb3c6613adar64:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpb3c6613adar65:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpb3c6613adar66:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpb3c6613adar67:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpb3c6613adar68:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpb3c6613adar69:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpb3c6613adar70:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpb3c6613adar71:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpb3c6613adar72:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpb3c6613adar73:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpb3c6613adar74:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpb3c6613adar75:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpb3c6613adar76:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def lpb3c6613adar77:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def lpb3c6613adar78:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def lpb3c6613adar79:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpb3c6613adar80:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpb3c6613adar81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lpb3c6613adar82:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lpb3c6613adar83:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def lpb3c6613adar84:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpb3c6613adar85:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb3c6613adar86:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpb3c6613adar87:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpb3c6613adar88:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpb3c6613adar89:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpb3c6613adar90:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpb3c6613adar91:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpb3c6613adar92:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpb3c6613adar93:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpb3c6613adar94:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb3c6613adar95:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def lpb3c6613adar96:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpb3c6613adar97:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpb3c6613adar98:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def lpb3c6613adar99:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpb3c6613adar100:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpb3c6613adar101:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpb3c6613adar102:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lpb3c6613adar103:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpb3c6613adar104:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpb3c6613adar105:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpb3c6613adar106:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpb3c6613adar107:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpb3c6613adar108:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar109:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpb3c6613adar110:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpb3c6613adar111:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpb3c6613adar112:FQ.R:=.le (.v 4) (.k 4)
private noncomputable def lpb3c6613adar113:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpb3c6613adar114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpb3c6613adar115:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpb3c6613adar116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpb3c6613adar117:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpb3c6613adar118:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpb3c6613adar119:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar120:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpb3c6613adar123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpb3c6613adar124:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpb3c6613adar125:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpb3c6613adar126:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpb3c6613adar127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar128:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpb3c6613adar129:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpb3c6613adar130:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpb3c6613adar131:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpb3c6613adar132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 2))
private noncomputable def lpb3c6613adar133:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb3c6613adar134:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb3c6613adar135:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpb3c6613adar136:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpb3c6613adar137:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpb3c6613adar138:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpb3c6613adar139:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-23778125589) (.v 2))) (.mul (2321661048) (.v 3))) (.mul (14045419691) (.sub (.v 4) (.v 5)))) (.mul (-16367064739) (.v 6))) (.mul (2321653048) (.sub (.v 7) (.v 5)))) (.mul (7901869893) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1150220487) (.v 9))) (.mul (6337804554) (.v 10))) (.mul (-13134422033) (.v 11))) (.mul (3857243972) (.v 12))) (.mul (671747329) (.v 13))) (.mul (268109679) (.v 14))) (.mul (642873979) (.v 15))) (.k 0)
private noncomputable def lpb3c6613adar140:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def lpb3c6613adar141:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpb3c6613adar142:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def lpb3c6613adar143:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpb3c6613adar144:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb3c6613adar145:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def lpb3c6613adar146:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpb3c6613adar147:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lpb3c6613adar148:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpb3c6613adar149:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpb3c6613adar150:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpb3c6613adar151:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def lpb3c6613adar152:FQ.R:=.le (.mul (4) (.k 32)) (.v 13)
private noncomputable def lpb3c6613adar153:FQ.R:=.le (.mul (3) (.k 32)) (.v 14)
private noncomputable def lpb3c6613adar154:FQ.R:=.le (.mul (15) (.k 32)) (.v 15)
private noncomputable def lpb3c6613adar155:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lpb3c6613adar156:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def lpb3c6613adar157:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lpb3c6613adar158:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def lpb3c6613adar159:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb3c6613adar160:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpb3c6613adar161:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 5))
private noncomputable def lpb3c6613adar162:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 4)
private noncomputable def lpb3c6613adar163:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpb3c6613adar164:FQ.R:=.le (.mul (2) (.add (.k 5) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def lpb3c6613adar165:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpb3c6613adar166:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpb3c6613adar167:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpb3c6613adar168:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpb3c6613adar169:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpb3c6613adar170:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lpb3c6613adar171:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpb3c6613adar172:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpb3c6613adar173:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def lpb3c6613adar174:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpb3c6613adar175:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb3c6613adar176:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def lpb3c6613adar177:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lpb3c6613adar178:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpb3c6613adar179:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lpb3c6613adar180:FQ.R:=.le (.mul (2) (.k 32)) (.v 13)
private noncomputable def lpb3c6613adar181:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def lpb3c6613adar182:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lpb3c6613adar183:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def lpb3c6613adar184:FQ.R:=.le (.mul (7) (.k 32)) (.v 15)
private noncomputable def lpb3c6613adar185:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpb3c6613adar186:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def lpb3c6613adar187:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lpb3c6613adar188:FQ.R:=.le (.mul (2) (.k 32)) (.v 11)
private noncomputable def lpb3c6613adar189:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpb3c6613adar190:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpb3c6613adar191:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpb3c6613adar192:FQ.R:=.eq (.v 11) (.mul (3) (.k 32))
private noncomputable def lpb3c6613adar193:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpb3c6613adar194:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 32))
private noncomputable def lpb3c6613adar195:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpb3c6613adar196:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpb3c6613adar197:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def lpb3c6613adar198:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpb3c6613adar199:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpb3c6613adar200:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpb3c6613adar201:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpb3c6613adar202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lpb3c6613adar203:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lpb3c6613adar204:FQ.R:=.le (.mul (3) (.k 32)) (.v 15)
private noncomputable def lpb3c6613adar205:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpb3c6613adar206:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpb3c6613adar207:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpb3c6613adar208:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpb3c6613adar209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lpb3c6613adar210:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpb3c6613adar211:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpb3c6613adar212:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpb3c6613adar213:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lpb3c6613adar214:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def lpb3c6613adar215:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpb3c6613adar216:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar217:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb3c6613adar218:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpb3c6613adar219:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar220:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpb3c6613adar221:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpb3c6613adar222:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar223:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpb3c6613adar224:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def lpb3c6613adar225:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpb3c6613adar226:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 7)
private noncomputable def lpb3c6613adar227:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpb3c6613adar228:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpb3c6613adar229:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb3c6613adar230:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb3c6613adar231:FQ.R:=.eq (.v 11) (.mul (2) (.k 32))
private noncomputable def lpb3c6613adar232:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def lpb3c6613adar233:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lpb3c6613adar234:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def lpb3c6613adar235:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpb3c6613adar236:FQ.R:=.le (.v 17) (.mul (2) (.k 32))
private noncomputable def lpb3c6613adar237:FQ.R:=.le (.v 17) (.mul (3) (.k 32))
private noncomputable def lpb3c6613adar238:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def lpb3c6613adar239:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lpb3c6613adar240:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpb3c6613adac0:List FQ.C:=[⟨[lpb3c6613adar0,lpb3c6613adar1],[1,1]⟩,⟨[lpb3c6613adar1,lpb3c6613adar0],[1,1]⟩,⟨[lpb3c6613adar2,lpb3c6613adar3],[1,1]⟩]
private theorem lpb3c6613adak0:FQ.allOk 1 lpb3c6613adac0=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac1:List FQ.C:=[⟨[lpb3c6613adar4,lpb3c6613adar5],[1,1]⟩,⟨[lpb3c6613adar6,lpb3c6613adar7,lpb3c6613adar8,lpb3c6613adar9],[3,1,1,2]⟩]
private theorem lpb3c6613adak1:FQ.allOk 3 lpb3c6613adac1=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac2:List FQ.C:=[⟨[lpb3c6613adar6,lpb3c6613adar10,lpb3c6613adar11,lpb3c6613adar12,lpb3c6613adar13],[4,4,1,4,4]⟩,⟨[lpb3c6613adar14,lpb3c6613adar15,lpb3c6613adar16,lpb3c6613adar17,lpb3c6613adar18],[1,4,-4,4,4]⟩]
private theorem lpb3c6613adak2:FQ.allOk 5 lpb3c6613adac2=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac3:List FQ.C:=[⟨[lpb3c6613adar19,lpb3c6613adar20,lpb3c6613adar21,lpb3c6613adar22,lpb3c6613adar23],[4,4,4,1,4]⟩,⟨[lpb3c6613adar6,lpb3c6613adar24,lpb3c6613adar25,lpb3c6613adar26,lpb3c6613adar16,lpb3c6613adar27,lpb3c6613adar28],[10,12,-6,1,-6,2,10]⟩,⟨[lpb3c6613adar6,lpb3c6613adar10,lpb3c6613adar29,lpb3c6613adar30,lpb3c6613adar31,lpb3c6613adar32],[2,1,1,1,-3,1]⟩]
private theorem lpb3c6613adak3:FQ.allOk 6 lpb3c6613adac3=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac4:List FQ.C:=[⟨[lpb3c6613adar19,lpb3c6613adar33,lpb3c6613adar34,lpb3c6613adar35,lpb3c6613adar36,lpb3c6613adar37,lpb3c6613adar38,lpb3c6613adar39,lpb3c6613adar40],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpb3c6613adar19,lpb3c6613adar33,lpb3c6613adar34,lpb3c6613adar35,lpb3c6613adar36,lpb3c6613adar37,lpb3c6613adar38,lpb3c6613adar39,lpb3c6613adar41],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpb3c6613adak4:FQ.allOk 8 lpb3c6613adac4=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac5:List FQ.C:=[⟨[lpb3c6613adar6,lpb3c6613adar10,lpb3c6613adar42,lpb3c6613adar35,lpb3c6613adar43,lpb3c6613adar44,lpb3c6613adar45,lpb3c6613adar46,lpb3c6613adar47,lpb3c6613adar48],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar34,lpb3c6613adar49,lpb3c6613adar37,lpb3c6613adar50,lpb3c6613adar51,lpb3c6613adar52,lpb3c6613adar53,lpb3c6613adar54],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpb3c6613adar6,lpb3c6613adar10,lpb3c6613adar42,lpb3c6613adar55,lpb3c6613adar56,lpb3c6613adar57,lpb3c6613adar58,lpb3c6613adar59,lpb3c6613adar60,lpb3c6613adar61],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpb3c6613adak5:FQ.allOk 9 lpb3c6613adac5=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac6:List FQ.C:=[⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar19,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar68,lpb3c6613adar69,lpb3c6613adar70,lpb3c6613adar71,lpb3c6613adar72,lpb3c6613adar73,lpb3c6613adar74,lpb3c6613adar75],[2,15803739786,51043954111,7714487944,2300440974,12675609108,23778093589,8956019889,23778109589,16000,16000,-4643290096,1343494658,536219358,1285747958]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar19,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar68,lpb3c6613adar69,lpb3c6613adar70,lpb3c6613adar71,lpb3c6613adar72,lpb3c6613adar73,lpb3c6613adar74,lpb3c6613adar76,lpb3c6613adar77],[2,15803739786,51043954111,2300440974,12675609108,23778093589,8956019889,23778109589,16000,16000,-4643290096,1343494658,536219358,7714487944,1285747958]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar19,lpb3c6613adar79,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar81,lpb3c6613adar82,lpb3c6613adar83,lpb3c6613adar84,lpb3c6613adar85,lpb3c6613adar86,lpb3c6613adar87],[2,15803739786,1343494658,59999974000,32000,7714487944,2300440974,16367072739,-1160822524,536219358,1285747958,16000,32734129478,47556251178,3691463631]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar19,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar81,lpb3c6613adar82,lpb3c6613adar83,lpb3c6613adar84,lpb3c6613adar88,lpb3c6613adar89,lpb3c6613adar90,lpb3c6613adar91],[4,31607479572,2686989316,120000012000,15428975888,4600881948,25351218216,14045419691,1072438716,2571495916,98202452434,95112502356,32734161478,65468290956,65468258956]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar19,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar71,lpb3c6613adar81,lpb3c6613adar82,lpb3c6613adar83,lpb3c6613adar92,lpb3c6613adar87,lpb3c6613adar85,lpb3c6613adar86],[2,15803739786,1343494658,59999974000,7714487944,2300440974,16367072739,32000,-1160822524,536219358,1285747958,16000,3691463631,32734129478,47556251178]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar81,lpb3c6613adar82,lpb3c6613adar83,lpb3c6613adar92,lpb3c6613adar88,lpb3c6613adar90,lpb3c6613adar94],[1,7901869893,671747329,16000,30000003000,3857243972,1150220487,6337804554,-580415262,268109679,642873979,8000,23778125589,16367072739,16367080739]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar97,lpb3c6613adar70,lpb3c6613adar71,lpb3c6613adar81,lpb3c6613adar76,lpb3c6613adar77],[4,31607479572,2686989316,1072438716,14878324876,134878272876,4600881948,25351218216,14765854524,80346583832,32000,65468290956,14045419691,15428975888,2571495916]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar97,lpb3c6613adar70,lpb3c6613adar71,lpb3c6613adar98,lpb3c6613adar99],[4,31607479572,2686989316,1072438716,14878324876,134878272876,15428975888,4600881948,25351218216,14765854524,80346583832,32000,65468290956,14045419691,2571495916]⟩]
private theorem lpb3c6613adak6:FQ.allOk 15 lpb3c6613adac6=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac7:List FQ.C:=[⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar100,lpb3c6613adar69,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar103,lpb3c6613adar104],[43,339780405399,28885135147,11528716197,545025713189,1390584059390,216154782746,165861490796,34319170062,84575534215,149327208171,1014906754580,-194108924696,27643581097,8873979820,15140310879]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar103,lpb3c6613adar87,lpb3c6613adar106],[2,15803739786,1343494658,536219358,611050008299,579860813860,7714487944,180037816129,2300440974,16367072739,627417065038,-82996198219,1285747958,16367072739,3691463631,196404888868]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar107,lpb3c6613adar108,lpb3c6613adar109],[2,15803739786,1343494658,536219358,30716537983,44838469134,26700256029,7714487944,16367072739,57699565026,-12663035394,1285747958,3691463631,5656840097,1150220487,22815885064]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar111,lpb3c6613adar112],[2,15803739786,1343494658,536219358,93790140092,90281714586,22815885064,7714487944,11502204870,16367072739,69013245220,-12663035394,1285747958,3691463631,1150220487,13274674002]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar113,lpb3c6613adar114],[100,790186989300,67174732900,26810967900,813475836280,928109399540,699171640560,385724397200,787795097160,818353636950,724851579680,-633151769700,64287397900,184573181550,10634242683,46876781667]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar64,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar115,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar107,lpb3c6613adar116],[2,15803739786,1343494658,536219358,44236382348,29225751972,37863028198,7714487944,16367072739,19459487476,15047143134,-12663035394,1285747958,3691463631,9729735738,1150220487]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar117],[4,31607479572,2686989316,1072438716,57221958324,42536970732,45631770128,19459471476,15428975888,15336273160,32734145478,46008851480,-25326070788,2571495916,7382927262,383406829]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar118],[8,63214959144,5373978632,2144877432,145116462968,146419034104,91263540256,38918942952,30857951776,15336273160,65468290956,122690249280,-50652141576,5142991832,14765854524,383406829]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar103,lpb3c6613adar87,lpb3c6613adar119],[6,47411219358,4030483974,1608658074,165782577548,98311806708,86700239564,23143463832,97768745395,49101218217,240980560242,-49491303052,3857243874,5751098435,11074390893,3450661461]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar64,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar115,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar107,lpb3c6613adar120],[2,15803739786,1343494658,536219358,30339488631,29225751972,7714487944,16367072739,37863028198,19459487476,15047143134,-12663035394,1285747958,3691463631,9729735738,1150220487]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar110,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar103,lpb3c6613adar87,lpb3c6613adar121,lpb3c6613adar122],[19350,152901182429550,12998310816150,5187922288650,483147866739435,74637670858200,536292249048705,1143240870140,158351428749825,62113854107855,-137211274352660,12439611493650,10206305633205,35714910629925,6299013241648,4257749535007]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar123],[2,15803739786,1343494658,536219358,24776910872,21268485366,22815885064,9729735738,7714487944,11502204870,16367072739,23004425740,-12663035394,1285747958,3691463631,1150220487]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar121,lpb3c6613adar124],[22,173841137646,14778441238,5898412938,462332399947,383482002336,216468121094,107027093118,84859367384,180037800129,345066322100,-139293389334,14143227538,40606099941,3450661461,9201763896]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar125],[4,31607479572,2686989316,1072438716,57221958324,42536970732,45631770128,19459471476,15428975888,15336273160,32734145478,46008851480,-25326070788,2571495916,7382927262,383406829]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar126],[8,63214959144,5373978632,2144877432,145116462968,146419034104,91263540256,38918942952,30857951776,15336273160,65468290956,122690249280,-50652141576,5142991832,14765854524,383406829]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar103,lpb3c6613adar87,lpb3c6613adar127,lpb3c6613adar122],[8,63214959144,5373978632,2144877432,179975990649,30857951776,217467553934,65468290956,193429770268,15424559412,-55517200148,5142991832,2432529286,14765854524,2898187729,1702694219]⟩]
private theorem lpb3c6613adak7:FQ.allOk 16 lpb3c6613adac7=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac8:List FQ.C:=[⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar127,lpb3c6613adar124],[20,158037397860,13434946580,5362193580,437555489075,442728951060,228158850640,97297357380,77144879440,163670727390,345066306100,-126630353940,12857479580,36914636310,3450661461,8051543409]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar43,lpb3c6613adar128,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar129,lpb3c6613adar69,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar104],[86,679560810798,57770270294,23057432394,1343778029023,3119470255640,178582962847,169151068430,331722981592,50890380484,17747959640,552381018987,2029813509160,-388217849392,55287162194,30280621758]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar64,lpb3c6613adar130,lpb3c6613adar97,lpb3c6613adar69,lpb3c6613adar101,lpb3c6613adar115,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar131,lpb3c6613adar104],[1,7901869893,671747329,268109679,49004879889,68954208243,3857243972,3116334471,31830152114,4864867869,25586222990,5751102435,-6761818572,642873979,266040078,352100253]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar69,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar131,lpb3c6613adar87,lpb3c6613adar106],[2,15803739786,1343494658,536219358,17788211803,8861757551,7714487944,34506630610,15499094552,45820294804,867978187,-20331175974,1285747958,766813658,2823485444,46008835480]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar110,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar111,lpb3c6613adar132],[2,15803739786,1343494658,536219358,80515466090,90281714586,22815885064,7714487944,11502204870,16367072739,69013245220,-12663035394,1285747958,3691463631,1150220487,13274674002]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar129,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar111,lpb3c6613adar133],[832,6574355750976,558893777728,223067252928,11178903755808,3209226984704,311646190116,537781045890,6808702259424,1498831617788,9680065482020,-2096248635654,534871150528,1535648870496,53778104589,10390718243508]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar113,lpb3c6613adar114],[100,790186989300,67174732900,26810967900,1741585235820,699171640560,385724397200,787795097160,818353636950,928109399540,724851579680,-633151769700,64287397900,184573181550,10634242683,46876781667]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar117],[4,31607479572,2686989316,1072438716,102853728452,42536970732,19459471476,15428975888,15336273160,32734145478,45631770128,46008851480,-25326070788,2571495916,7382927262,383406829]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar43,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar66,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar69,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar131,lpb3c6613adar119],[18,142233658074,12091451922,4825974222,33569608657,79755817959,69430391496,172533169050,112615137444,1465344528,136329640356,145838310123,-102465121676,11571731622,2300439374,6901325322]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar110,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar131,lpb3c6613adar87,lpb3c6613adar121,lpb3c6613adar122],[460,3634860150780,309003771340,123330452340,2516780218670,5592377147600,1774332227120,7717686412380,3764426729970,3791699921540,-2704574685830,295722030340,41584690958,849036635130,90281714586,111891960987]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar131,lpb3c6613adar87,lpb3c6613adar127,lpb3c6613adar122],[180,1422336580740,120914519220,48259742220,3268009756475,694303914960,3451746361560,1473036546510,2345333170080,1405202826180,-1091022599740,115717316220,9730117144,332231726790,45140857293,43783810821]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar43,lpb3c6613adar128,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar129,lpb3c6613adar69,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar76,lpb3c6613adar77],[86,679560810798,57770270294,23057432394,76217118223,802650590900,463784167777,59999990000,38918971882,545051191644,59999990000,703784127777,720000568000,-169915692532,331722981592,55287162194]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar130,lpb3c6613adar80,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar115,lpb3c6613adar134,lpb3c6613adar77,lpb3c6613adar103],[2,15803739786,1343494658,536219358,791087824428,923569373379,7714487944,2300440974,7382927262,12675609108,643784137777,163670743390,16367072739,33894976002,1285747958,16367072739]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar128,lpb3c6613adar64,lpb3c6613adar129,lpb3c6613adar100,lpb3c6613adar97,lpb3c6613adar69,lpb3c6613adar101,lpb3c6613adar134,lpb3c6613adar77,lpb3c6613adar104],[1,7901869893,671747329,268109679,48472799733,75532802356,2364989258,3857243972,798120234,193632241,25445190242,6132586743,30703465988,5697658260,642873979,352100253]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar128,lpb3c6613adar64,lpb3c6613adar80,lpb3c6613adar100,lpb3c6613adar97,lpb3c6613adar101,lpb3c6613adar115,lpb3c6613adar134,lpb3c6613adar77,lpb3c6613adar131],[2,15803739786,1343494658,536219358,61156599964,77695547206,2403892115,7714487944,12675609108,2460975754,57322499674,32734161478,6637337001,8828967104,1285747958,766813658]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar135,lpb3c6613adar19,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar100,lpb3c6613adar136,lpb3c6613adar81,lpb3c6613adar82,lpb3c6613adar83,lpb3c6613adar85,lpb3c6613adar86,lpb3c6613adar137,lpb3c6613adar104],[85,671658940905,57098522965,245505291085,1567975690660,327865737620,81401676656,81835323695,982024564340,32500196425,22789322715,54644288215,1063859888035,1939305351370,244106221788,16367064739]⟩]
private theorem lpb3c6613adak8:FQ.allOk 16 lpb3c6613adac8=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac9:List FQ.C:=[⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar135,lpb3c6613adar19,lpb3c6613adar64,lpb3c6613adar67,lpb3c6613adar100,lpb3c6613adar71,lpb3c6613adar81,lpb3c6613adar82,lpb3c6613adar83,lpb3c6613adar92,lpb3c6613adar86,lpb3c6613adar104,lpb3c6613adar138],[28,221252357004,18808925212,297246944512,472626642220,108002831216,346876304208,161030868180,1746525206132,98317937837,7507071012,18000471412,1932370642160,504756648312,3473845212,28732328424]⟩,⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar19,lpb3c6613adar110,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar142,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar144,lpb3c6613adar145,lpb3c6613adar146],[3,2015241987,804329037,101158712657,19361133091,8000,8000,11571731916,3450661461,19013413662,11074390893,23705609679,82504796014,40898820783,1741241786,1928621937,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar140,lpb3c6613adar19,lpb3c6613adar110,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar142,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar147,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar146],[3,804329037,101158712657,19361133091,8000,8000,11571731916,3450661461,19013413662,11074390893,23705609679,82504796014,40898820783,-1741241786,2015241987,1928621937,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar19,lpb3c6613adar43,lpb3c6613adar148,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar149,lpb3c6613adar68,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar151,lpb3c6613adar152,lpb3c6613adar153,lpb3c6613adar154],[6,47411219358,243131949333,18665670233,8000,23143463832,6901322922,38026827324,18665662233,60871111968,142668753534,-13929934288,78806532198,4030483974,1608658074,3857243874]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar151,lpb3c6613adar155,lpb3c6613adar75,lpb3c6613adar156,lpb3c6613adar157,lpb3c6613adar86,lpb3c6613adar90,lpb3c6613adar158],[3,23705609679,2015241987,89999985000,8000,8000,11571731916,3450661461,19013413662,39403266099,-1741241786,804329037,1928621937,90000047000,71334344767,49101218217,40898820783]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar151,lpb3c6613adar155,lpb3c6613adar75,lpb3c6613adar156,lpb3c6613adar86,lpb3c6613adar90,lpb3c6613adar159],[3,23705609679,2015241987,90000047000,89999985000,8000,8000,11571731916,3450661461,19013413662,39403266099,-1741241786,804329037,1928621937,71334344767,49101218217,49101226217]⟩]
private theorem lpb3c6613adak9:FQ.allOk 16 lpb3c6613adac9=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac10:List FQ.C:=[⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar64,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar160,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar87,lpb3c6613adar111,lpb3c6613adar161,lpb3c6613adar162],[62,489915933366,41648334398,16622800098,2285241932182,1525756705482,239149126264,11313680194,507379254909,299999950000,1800000196000,-335985696244,39858186698,114435372561,29999995000,299999950000,414758609818]⟩,⟨[lpb3c6613adar62,lpb3c6613adar63,lpb3c6613adar78,lpb3c6613adar95,lpb3c6613adar93,lpb3c6613adar64,lpb3c6613adar105,lpb3c6613adar65,lpb3c6613adar163,lpb3c6613adar80,lpb3c6613adar101,lpb3c6613adar102,lpb3c6613adar83,lpb3c6613adar103,lpb3c6613adar87,lpb3c6613adar111,lpb3c6613adar164],[808,6384710873544,542771841832,216632620632,5891386348097,3116653129376,1409237443427,617411028848,3342027960263,6612297386556,11166198361196,-2330007514562,519442175032,150598179813,1491351306924,155983562324,3342027960263]⟩,⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar19,lpb3c6613adar110,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar165,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar136,lpb3c6613adar142,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar167,lpb3c6613adar146],[2,1343494658,536219358,28389034740,17968717608,7714487944,1139614450,5014743299,1160826524,7660865809,1160826524,13929934288,15803739786,45716574484,28426707046,1285747958,28090839382]⟩,⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar166,lpb3c6613adar142,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar168,lpb3c6613adar167,lpb3c6613adar169],[10,6717473290,2681096790,127687309066,210439591110,32734177478,32734177478,38572439720,11502204870,63378045540,130936629912,98202452434,79018698930,144079383468,8642093544,10562936119,6428739790,98202452434]⟩,⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar166,lpb3c6613adar142,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar170,lpb3c6613adar145,lpb3c6613adar169],[10,6717473290,2681096790,127687309066,210439591110,32734177478,32734177478,38572439720,11502204870,63378045540,130936629912,98202452434,79018698930,144079383468,8642093544,10562936119,6428739790,98202452434]⟩,⟨[lpb3c6613adar139,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar166,lpb3c6613adar142,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar171,lpb3c6613adar147,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar169],[14,3753535506,152574890710,360083782510,32734177478,54001415608,16103086818,88729263756,163670775390,130936597912,110626178502,188617465864,71020450422,32734177478,8241275071,9404462606,9000235706,130936597912]⟩,⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar135,lpb3c6613adar19,lpb3c6613adar73,lpb3c6613adar165,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar166,lpb3c6613adar142,lpb3c6613adar143,lpb3c6613adar172,lpb3c6613adar173,lpb3c6613adar174,lpb3c6613adar175,lpb3c6613adar145],[1,671747329,268109679,1070303533,16730270835,3857243972,1150220487,6337804554,240802170,1150220487,7901869893,22387102932,5232552140,6533638651,13802653844,2880856236,642873979]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar19,lpb3c6613adar110,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar74,lpb3c6613adar176,lpb3c6613adar177,lpb3c6613adar156,lpb3c6613adar178],[6,47411219358,202317425314,38722266182,16000,16000,23143463832,6901322922,38026827324,22148781786,117598372670,81797641566,-13929934288,4030483974,1608658074,49101226217,3857243874,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar19,lpb3c6613adar110,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar179,lpb3c6613adar180,lpb3c6613adar75,lpb3c6613adar181,lpb3c6613adar178],[6,47411219358,202317425314,38722266182,16000,16000,23143463832,6901322922,38026827324,22148781786,117598372670,81797641566,-13929934288,49101226217,4030483974,1608658074,3857243874,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar19,lpb3c6613adar110,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar182,lpb3c6613adar180,lpb3c6613adar183,lpb3c6613adar184,lpb3c6613adar178],[6,47411219358,202317425314,38722266182,16000,16000,23143463832,6901322922,38026827324,22148781786,117598372670,81797641566,-13929934288,49101226217,4030483974,1608658074,3857243874,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar149,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar185,lpb3c6613adar186,lpb3c6613adar187,lpb3c6613adar188,lpb3c6613adar189,lpb3c6613adar178,lpb3c6613adar190],[6,59970555930,164045405151,16000,16000,23143463832,6901322922,38026827324,11074390893,21827085636,-13929934288,60420801949,4030483974,1608658074,22019206344,3857243874,13353629796,-47411219358]⟩,⟨[lpb3c6613adar139,lpb3c6613adar19,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar80,lpb3c6613adar96,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar191,lpb3c6613adar186,lpb3c6613adar187,lpb3c6613adar189,lpb3c6613adar178,lpb3c6613adar192,lpb3c6613adar193,lpb3c6613adar194],[6,163595159132,23143463832,6901322922,19361133091,18665694233,60871047968,81797641566,-13929966288,16000,4030483974,1608658074,3857243874,49101226217,-6215466558,15803739786,35747596421]⟩,⟨[lpb3c6613adar139,lpb3c6613adar19,lpb3c6613adar43,lpb3c6613adar148,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar149,lpb3c6613adar68,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar187,lpb3c6613adar189,lpb3c6613adar192,lpb3c6613adar193,lpb3c6613adar195,lpb3c6613adar196],[6,243131949333,18665670233,8000,23143463832,6901322922,38026827324,18665662233,60871111968,142668753534,-13929934288,1608658074,3857243874,-6215466558,15803739786,4030483974,9323145822]⟩,⟨[lpb3c6613adar139,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar149,lpb3c6613adar142,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar185,lpb3c6613adar186,lpb3c6613adar187,lpb3c6613adar189,lpb3c6613adar178,lpb3c6613adar197],[6,59970555930,164045405151,16000,16000,23143463832,6901322922,38026827324,11074390893,25392013014,21827085636,-13929934288,60420801949,4030483974,1608658074,3857243874,13353629796,22019206344]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar34,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar198,lpb3c6613adar199,lpb3c6613adar200,lpb3c6613adar147,lpb3c6613adar74,lpb3c6613adar145],[6,47411219358,1608658074,380926595598,172617120738,1914652306,23143463832,6901322922,38026827324,7382927262,106661790758,167148875782,85351234216,169063450088,-92734161478,40150451689,4030483974,3857243874]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar201,lpb3c6613adar10,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar198,lpb3c6613adar200,lpb3c6613adar202,lpb3c6613adar181],[10,79018698930,6717473290,2681096790,74523912880,263602987296,53163396186,65468354956,38572439720,11502204870,63378045540,12304878770,65060684538,94539667208,32734177478,-98202452434,10562936119,6428739790]⟩]
private theorem lpb3c6613adak10:FQ.allOk 17 lpb3c6613adac10=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac11:List FQ.C:=[⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar201,lpb3c6613adar10,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar198,lpb3c6613adar200,lpb3c6613adar203,lpb3c6613adar74,lpb3c6613adar176,lpb3c6613adar204],[10,79018698930,74523912880,263602987296,53163396186,65468354956,38572439720,11502204870,63378045540,12304878770,65060684538,94539667208,32734177478,-98202452434,10562936119,6717473290,2681096790,6428739790]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar130,lpb3c6613adar76,lpb3c6613adar200,lpb3c6613adar155,lpb3c6613adar75,lpb3c6613adar156,lpb3c6613adar86,lpb3c6613adar137,lpb3c6613adar205],[10,79018698930,6717473290,136329402610,201797497566,32734177478,32734177478,38572439720,11502204870,163670727390,65060684538,-98202452434,10562936119,2681096790,6428739790,106844545978,63378045540,98202452434]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar19,lpb3c6613adar73,lpb3c6613adar66,lpb3c6613adar165,lpb3c6613adar143,lpb3c6613adar200,lpb3c6613adar151,lpb3c6613adar155,lpb3c6613adar75,lpb3c6613adar156,lpb3c6613adar88,lpb3c6613adar206,lpb3c6613adar90,lpb3c6613adar159],[1,7901869893,671747329,48497827130,3857243972,6337804554,1150220487,54154659227,13802653844,40739729721,-2880856236,268109679,642873979,-30376533638,12652433357,16367072739,39371498479]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar73,lpb3c6613adar166,lpb3c6613adar143,lpb3c6613adar207,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar151,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar210,lpb3c6613adar211],[21,165939267753,5630303259,520829578157,630875242650,81002123412,34054075083,329070261954,442834943495,1415223906537,34054075083,1334930901787,-253735022772,14106693909,13500353559,2605383909,21549246318]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar34,lpb3c6613adar201,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar76,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar212,lpb3c6613adar213,lpb3c6613adar214],[2,15803739786,536219358,24443828822,59999990000,7714487944,16367072739,45731151934,-35999998000,12000022000,-1160830524,1343494658,1285747958,3691463631,23999992000,75265864522,2300440974]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar19,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar143,lpb3c6613adar200,lpb3c6613adar151,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar215,lpb3c6613adar212,lpb3c6613adar216,lpb3c6613adar217],[4,31607479572,1072438716,102653041071,15428975888,32734145478,89832184897,57511040350,167559768832,-25326070788,2686989316,2571495916,7382927262,29226313151,5280317459,2300440974,53966102086]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar135,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar207,lpb3c6613adar200,lpb3c6613adar151,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar218,lpb3c6613adar219,lpb3c6613adar86,lpb3c6613adar220],[12,94822438716,3217316148,110308340137,46286927664,98202436434,147756226178,414079471320,394747102324,-75978212364,8060967948,7714487748,22148781786,48535644189,6901322922,471899609697,39824022006]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar19,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar200,lpb3c6613adar151,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar218,lpb3c6613adar86,lpb3c6613adar221,lpb3c6613adar212,lpb3c6613adar222],[18,142233658074,4825974222,111325999130,69430391496,147303654651,177850528446,592120653486,-113967318546,12091451922,11571731622,33223172679,239283635482,431060905210,161898306258,236228990874,10351984383]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar135,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar207,lpb3c6613adar200,lpb3c6613adar151,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar218,lpb3c6613adar86,lpb3c6613adar223,lpb3c6613adar224],[6,47411219358,1608658074,31923490565,23143463832,49101218217,67240776088,167215713654,144274855154,-37989106182,4030483974,3857243874,11074390893,14311816593,225993799347,3450661461,39824022006]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar200,lpb3c6613adar225,lpb3c6613adar151,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar218,lpb3c6613adar86,lpb3c6613adar223,lpb3c6613adar226,lpb3c6613adar0],[6,47411219358,1608658074,23143463832,49101218217,-34506614610,50430582066,211515631242,-37989106182,4030483974,3857243874,11074390893,14877449086,226559431840,3450661461,10606560060,49299317080]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar143,lpb3c6613adar207,lpb3c6613adar200,lpb3c6613adar151,lpb3c6613adar209,lpb3c6613adar74,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar227,lpb3c6613adar228],[6,47411219358,1608658074,130144520206,260210232966,23143463832,49101218217,402878986500,145983741046,443268630534,381408829082,-72495720792,4030483974,3857243874,11074390893,29189207214,6901322922]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar135,lpb3c6613adar34,lpb3c6613adar73,lpb3c6613adar165,lpb3c6613adar166,lpb3c6613adar143,lpb3c6613adar207,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar151,lpb3c6613adar229,lpb3c6613adar145,lpb3c6613adar210],[3,23705609679,2015241987,804329037,3190006201,55246865100,11571731916,2394360702,12846070209,81505776438,29741084957,84053049159,8057348805,88545024589,17092974780,1928621937,1056300759]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar143,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar151,lpb3c6613adar229,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar215,lpb3c6613adar216],[6,47411219358,4030483974,1608658074,38126881246,92089520258,23143463832,49101218217,18893865448,59283509482,53966102086,197373551162,37989106182,3857243874,11074390893,24776894872,3450661461]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar135,lpb3c6613adar73,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar96,lpb3c6613adar143,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar225,lpb3c6613adar151,lpb3c6613adar229,lpb3c6613adar145,lpb3c6613adar219],[6,47411219358,4030483974,1608658074,30886347974,23143463832,38026827324,16747730968,114950167402,68447655192,-34506614610,7071040040,46895062046,197373551162,37989106182,3857243874,3450661461]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar34,lpb3c6613adar73,lpb3c6613adar80,lpb3c6613adar143,lpb3c6613adar207,lpb3c6613adar200,lpb3c6613adar151,lpb3c6613adar229,lpb3c6613adar145,lpb3c6613adar87,lpb3c6613adar227,lpb3c6613adar228],[6,47411219358,4030483974,1608658074,130144520206,260210232966,23143463832,49101218217,402878986500,145983741046,443268630534,381408829082,72495720792,3857243874,11074390893,29189207214,6901322922]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar135,lpb3c6613adar34,lpb3c6613adar73,lpb3c6613adar165,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar143,lpb3c6613adar207,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar151,lpb3c6613adar145,lpb3c6613adar230],[3,23705609679,2015241987,804329037,11992512526,130244218989,11571731916,3450661461,19013413662,3691463631,58619259993,2277265223,6590993499,34816968033,43476192205,1928621937,8642568708]⟩]
private theorem lpb3c6613adak11:FQ.allOk 17 lpb3c6613adac11=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac12:List FQ.C:=[⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar201,lpb3c6613adar10,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar143,lpb3c6613adar198,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar231,lpb3c6613adar190,lpb3c6613adar232],[3,2015241987,804329037,32920109983,76968308965,13836431632,6964983144,11571731916,3450661461,19013413662,3691463631,11461202372,3482491572,-21010386835,10562936119,-26323117250,-23705609679,1928621937]⟩,⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar201,lpb3c6613adar10,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar143,lpb3c6613adar198,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar192,lpb3c6613adar193,lpb3c6613adar232],[3,2015241987,804329037,32920109983,76968308965,13836431632,6964983144,11571731916,3450661461,19013413662,3691463631,11461202372,3482491572,-21010386835,10562936119,-18421247357,7901869893,1928621937]⟩,⟨[lpb3c6613adar139,lpb3c6613adar82,lpb3c6613adar140,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar201,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar143,lpb3c6613adar200,lpb3c6613adar208,lpb3c6613adar233,lpb3c6613adar197,lpb3c6613adar232],[3,2015241987,804329037,29437618411,80450800537,17318923204,3482491572,3482491572,11571731916,3450661461,19013413662,3691463631,11461202372,-21010386835,10562936119,2617507571,23705609679,1928621937]⟩]
private theorem lpb3c6613adak12:FQ.allOk 17 lpb3c6613adac12=true:=by decide +kernel
@[reducible] private noncomputable def lpb3c6613adac13:List FQ.C:=[⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar166,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar74,lpb3c6613adar176,lpb3c6613adar234,lpb3c6613adar156,lpb3c6613adar235],[20,158037397860,255374618132,420879182220,65468354956,65468354956,77144879440,23004409740,126756091080,261873259824,196404904868,130121369076,17284187088,84503488952,13434946580,5362193580,49101226217,12857479580,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar166,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar236,lpb3c6613adar180,lpb3c6613adar75,lpb3c6613adar181,lpb3c6613adar235],[20,158037397860,255374618132,420879182220,65468354956,65468354956,77144879440,23004409740,126756091080,261873259824,196404904868,130121369076,17284187088,84503488952,49101226217,13434946580,5362193580,12857479580,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar63,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar66,lpb3c6613adar67,lpb3c6613adar166,lpb3c6613adar76,lpb3c6613adar143,lpb3c6613adar150,lpb3c6613adar237,lpb3c6613adar180,lpb3c6613adar183,lpb3c6613adar184,lpb3c6613adar235],[20,158037397860,255374618132,420879182220,65468354956,65468354956,77144879440,23004409740,126756091080,261873259824,196404904868,130121369076,17284187088,84503488952,49101226217,13434946580,5362193580,12857479580,49101226217]⟩,⟨[lpb3c6613adar139,lpb3c6613adar93,lpb3c6613adar19,lpb3c6613adar201,lpb3c6613adar10,lpb3c6613adar141,lpb3c6613adar73,lpb3c6613adar65,lpb3c6613adar80,lpb3c6613adar166,lpb3c6613adar149,lpb3c6613adar142,lpb3c6613adar143,lpb3c6613adar191,lpb3c6613adar238,lpb3c6613adar239,lpb3c6613adar188,lpb3c6613adar240,lpb3c6613adar235],[9,17418603515,281388654367,78225641677,10447474716,10447474716,34715195748,10351984383,57040240986,1896137099,13767380691,71116829037,105277858834,16259808876,6045725961,2412987111,113150588292,5785865811,20030444694]⟩]
private theorem lpb3c6613adak13:FQ.allOk 18 lpb3c6613adac13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x286:Rules53 .a 32 ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr kz kwz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 1 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ue ezr kz kwz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.pos av ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb3c6613adak0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpb3c6613adak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (4) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.pos ut ay erz z0x0 z0x1 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pos h.oddLimit ut erz z0x0 z0x1 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ez erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb3c6613adak0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpb3c6613adak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb3c6613adak0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpb3c6613adak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.pos h.pay.floor ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz um ez ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb3c6613adak0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpb3c6613adak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.pay.pos h.pay.floor ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ez erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb3c6613adak0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpb3c6613adak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb3c6613adak0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpb3c6613adak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.pay.pos h.pay.pole.1 h.pay.floor ezr erz z0x0 z0x1 z0x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.pos um ut ez erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.cz h.pay.floor av ez ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.cz ut av ez erz az z0x0 z0x1 d0x0
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lpb3c6613adak3 0 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak8 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos av uk z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 3 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d2x3 d2x5 ve
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lpb3c6613adak2 0 h.q.he.2 h.q.hv.1 z0x0 d0x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lpb3c6613adak2 1 z0x0 d0x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d3x0 d3x5 d4x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpb3c6613adak0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak9 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz un av kwz z0x0 z0x1 z0x2 d0x0 d1x1 d1x2 d2x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.pay.pos ut uv ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb3c6613adak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.pos ut uv ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak9 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak9 2 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 5 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av cm hg ie ef z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb3c6613adak13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 7 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb3c6613adak13 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 8 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb3c6613adak13 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 9 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak9 3 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur ue ie hk g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb3c6613adak13 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av ur cm ie hs lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpb3c6613adak0 2 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut ur ie hk rv lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 11 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv ie hk hs lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 12 ζ h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur ue ie hk xmu y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 13 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut ur cm ie hk rv lmu xmu y d0x0 d1x1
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
   ·exact False.elim (FQ.f8 lpb3c6613adak4 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpb3c6613adak4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 14 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg ie la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lpb3c6613adak5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lpb3c6613adak5 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak9 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb3c6613adak9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lpb3c6613adak3 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpb3c6613adak0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·rcases step53 p (53) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpb3c6613adak5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.cz ut hg high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 5 ζ h.q.hc h.q.hX h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lpb3c6613adak0 0 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 6 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 7 ζ h.q.hc h.q.hX h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·rcases step53 w (44) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 8 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x3 d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 9 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x3 d3x0 d4x0
        ·exact False.elim (FQ.f3 lpb3c6613adak1 1 h.q.he.2 d0x1 d1x0 d4x0)
     ·exact False.elim (FQ.f6 lpb3c6613adak3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz h.pay.pole.1 un uv ie high.eq high.w2 high.w5 g0x0 wax0 wax1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak12 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak12 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpb3c6613adak12 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av ie high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x286

section ProofsLocalPay71PriceProofA3263x273
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpa4c16aedddr0:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lpa4c16aedddr1:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lpa4c16aedddr2:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpa4c16aedddr3:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpa4c16aedddr4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpa4c16aedddr5:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 1)
private noncomputable def lpa4c16aedddr6:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lpa4c16aedddr7:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpa4c16aedddr8:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpa4c16aedddr9:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpa4c16aedddr10:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lpa4c16aedddr11:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lpa4c16aedddr12:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpa4c16aedddr13:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def lpa4c16aedddr14:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lpa4c16aedddr15:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpa4c16aedddr16:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lpa4c16aedddr17:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def lpa4c16aedddr18:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpa4c16aedddr19:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpa4c16aedddr20:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpa4c16aedddr21:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa4c16aedddr22:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lpa4c16aedddr23:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpa4c16aedddr24:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpa4c16aedddr25:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lpa4c16aedddr26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lpa4c16aedddr27:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5548128364) (.sub (.v 0) (.v 1))) (.mul (4773474819) (.v 1))) (.mul (-4592918645) (.v 2))) (.mul (1879380069) (.v 3))) (.mul (1879380069) (.sub (.v 4) (.v 5)))) (.mul (-1586109066) (.v 6))) (.mul (-361883794) (.sub (.v 7) (.v 5)))) (.mul (161005149) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1206736997) (.v 11))) (.mul (6000) (.v 10))) (.mul (579233858) (.v 12))) (.mul (83687178) (.v 13))) (.mul (96538960) (.v 14))) (.k 0)
private noncomputable def lpa4c16aedddr28:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpa4c16aedddr29:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpa4c16aedddr30:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpa4c16aedddr31:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa4c16aedddr32:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpa4c16aedddr33:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpa4c16aedddr34:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpa4c16aedddr35:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa4c16aedddr36:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lpa4c16aedddr37:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpa4c16aedddr38:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpa4c16aedddr39:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpa4c16aedddr40:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpa4c16aedddr41:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def lpa4c16aedddr42:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def lpa4c16aedddr43:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lpa4c16aedddr44:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpa4c16aedddr45:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpa4c16aedddr46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lpa4c16aedddr47:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def lpa4c16aedddr48:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa4c16aedddr49:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpa4c16aedddr50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lpa4c16aedddr51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpa4c16aedddr52:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa4c16aedddr53:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpa4c16aedddr54:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpa4c16aedddr55:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa4c16aedddr56:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpa4c16aedddr57:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpa4c16aedddr58:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpa4c16aedddr59:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpa4c16aedddr60:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lpa4c16aedddr61:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lpa4c16aedddr62:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpa4c16aedddr63:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def lpa4c16aedddr64:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpa4c16aedddr65:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5548128364) (.sub (.v 0) (.v 1))) (.mul (4773474819) (.v 1))) (.mul (-4592918645) (.v 2))) (.mul (1879380069) (.v 3))) (.mul (1879380069) (.sub (.v 4) (.v 5)))) (.mul (-1586109066) (.v 6))) (.mul (-361883794) (.sub (.v 7) (.v 5)))) (.mul (161005149) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1206736997) (.v 11))) (.mul (5000) (.v 6))) (.mul (6000) (.v 10))) (.mul (-1782827109) (.v 12))) (.mul (579233858) (.v 13))) (.mul (83687178) (.v 14))) (.mul (96538960) (.v 15))) (.k 0)
private noncomputable def lpa4c16aedddr66:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def lpa4c16aedddr67:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpa4c16aedddr68:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpa4c16aedddr69:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpa4c16aedddr70:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def lpa4c16aedddr71:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpa4c16aedddr72:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def lpa4c16aedddr73:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpa4c16aedddr74:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpa4c16aedddr75:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def lpa4c16aedddr76:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa4c16aedddr77:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def lpa4c16aedddr78:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lpa4c16aedddr79:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpa4c16aedddr80:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def lpa4c16aedddr81:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def lpa4c16aedddr82:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lpa4c16aedddr83:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpa4c16aedddr84:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa4c16aedddr85:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpa4c16aedddr86:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpa4c16aedddr87:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def lpa4c16aedddr88:FQ.R:=.le (.mul (4) (.k 32)) (.v 14)
private noncomputable def lpa4c16aedddr89:FQ.R:=.le (.mul (15) (.k 32)) (.v 15)
private noncomputable def lpa4c16aedddr90:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpa4c16aedddr91:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lpa4c16aedddr92:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpa4c16aedddr93:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 8)) (.v 4))
private noncomputable def lpa4c16aedddr94:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lpa4c16aedddr95:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def lpa4c16aedddr96:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lpa4c16aedddr97:FQ.R:=.le (.mul (3) (.k 32)) (.v 15)
private noncomputable def lpa4c16aedddr98:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lpa4c16aedddr99:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def lpa4c16aedddr100:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def lpa4c16aedddr101:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lpa4c16aedddr102:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lpa4c16aedddr103:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpa4c16aedddr104:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpa4c16aedddr105:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lpa4c16aedddr106:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lpa4c16aedddr107:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpa4c16aedddr108:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lpa4c16aedddr109:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpa4c16aedddr110:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa4c16aedddr111:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpa4c16aedddr112:FQ.R:=.le (.v 4) (.k 21)
private noncomputable def lpa4c16aedddr113:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def lpa4c16aedddr114:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpa4c16aedddr115:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lpa4c16aedddr116:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lpa4c16aedddr117:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa4c16aedddr118:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa4c16aedddr119:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def lpa4c16aedddr120:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa4c16aedddr121:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa4c16aedddr122:FQ.R:=.eq (.v 12) (.mul (2) (.k 32))
private noncomputable def lpa4c16aedddr123:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def lpa4c16aedddr124:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def lpa4c16aedddr125:FQ.R:=.eq (.v 12) (.mul (3) (.k 32))
private noncomputable def lpa4c16aedddr126:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 11))
private noncomputable def lpa4c16aedddr127:FQ.R:=.le (.mul (4) (.k 32)) (.v 12)
private noncomputable def lpa4c16aedddr128:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lpa4c16aedddr129:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lpa4c16aedddr130:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpa4c16aedddr131:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpa4c16aedddr132:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lpa4c16aedddr133:FQ.R:=.le (.mul (2) (.k 32)) (.v 14)
private noncomputable def lpa4c16aedddr134:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lpa4c16aedddr135:FQ.R:=.le (.mul (7) (.k 32)) (.v 15)
private noncomputable def lpa4c16aedddr136:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpa4c16aedddr137:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 14)
private noncomputable def lpa4c16aedddr138:FQ.R:=.le (.mul (2) (.k 32)) (.v 12)
private noncomputable def lpa4c16aedddr139:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpa4c16aedddr140:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpa4c16aedddr141:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 12)) (.k 32))
private noncomputable def lpa4c16aedddr142:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def lpa4c16aedddr143:FQ.R:=.le (.mul (4) (.v 12)) (.v 16)
@[reducible] private noncomputable def lpa4c16aedddc0:List FQ.C:=[⟨[lpa4c16aedddr0,lpa4c16aedddr1],[1,1]⟩,⟨[lpa4c16aedddr2,lpa4c16aedddr3],[1,1]⟩]
private theorem lpa4c16aedddk0:FQ.allOk 1 lpa4c16aedddc0=true:=by decide +kernel
@[reducible] private noncomputable def lpa4c16aedddc1:List FQ.C:=[⟨[lpa4c16aedddr4,lpa4c16aedddr5,lpa4c16aedddr6],[1,1,1]⟩]
private theorem lpa4c16aedddk1:FQ.allOk 2 lpa4c16aedddc1=true:=by decide +kernel
@[reducible] private noncomputable def lpa4c16aedddc2:List FQ.C:=[⟨[lpa4c16aedddr7,lpa4c16aedddr8,lpa4c16aedddr9,lpa4c16aedddr10,lpa4c16aedddr11],[4,4,4,1,4]⟩,⟨[lpa4c16aedddr4,lpa4c16aedddr12,lpa4c16aedddr13,lpa4c16aedddr14,lpa4c16aedddr15,lpa4c16aedddr16,lpa4c16aedddr17],[7,6,8,2,3,3,12]⟩]
private theorem lpa4c16aedddk2:FQ.allOk 6 lpa4c16aedddc2=true:=by decide +kernel
@[reducible] private noncomputable def lpa4c16aedddc3:List FQ.C:=[⟨[lpa4c16aedddr7,lpa4c16aedddr18,lpa4c16aedddr19,lpa4c16aedddr20,lpa4c16aedddr21,lpa4c16aedddr22,lpa4c16aedddr23,lpa4c16aedddr24,lpa4c16aedddr25],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa4c16aedddr7,lpa4c16aedddr18,lpa4c16aedddr19,lpa4c16aedddr20,lpa4c16aedddr21,lpa4c16aedddr22,lpa4c16aedddr23,lpa4c16aedddr24,lpa4c16aedddr26],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpa4c16aedddk3:FQ.allOk 8 lpa4c16aedddc3=true:=by decide +kernel
@[reducible] private noncomputable def lpa4c16aedddc4:List FQ.C:=[⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr7,lpa4c16aedddr29,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr32,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr35,lpa4c16aedddr36,lpa4c16aedddr37,lpa4c16aedddr38,lpa4c16aedddr39,lpa4c16aedddr40],[6,7240421982,12661614587,1759626018,165393544,4482527726,3475403148,7157511017,1932097788,4702953913,966030894,4813700483,2311224962,502123068,579233760]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr7,lpa4c16aedddr29,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr35,lpa4c16aedddr36,lpa4c16aedddr37,lpa4c16aedddr38,lpa4c16aedddr39,lpa4c16aedddr41,lpa4c16aedddr42],[6,7240421982,12661614587,1759626018,165393544,4482527726,7157511017,1932097788,4702953913,966030894,4813700483,2311224962,502123068,3475403148,579233760]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr44,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr29,lpa4c16aedddr30,lpa4c16aedddr32,lpa4c16aedddr34,lpa4c16aedddr36,lpa4c16aedddr37,lpa4c16aedddr45,lpa4c16aedddr46,lpa4c16aedddr47],[4,4826947988,334748712,5011567142,10128843824,4340332232,3679037146,3098614180,2316935432,1288065192,644020596,2390947954,8965055452,-1879380069,386155840]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr44,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr29,lpa4c16aedddr30,lpa4c16aedddr34,lpa4c16aedddr36,lpa4c16aedddr37,lpa4c16aedddr45,lpa4c16aedddr46,lpa4c16aedddr41,lpa4c16aedddr42],[4,4826947988,334748712,5011567142,10128843824,4340332232,3679037146,3098614180,1288065192,644020596,2390947954,8965055452,-1879380069,2316935432,386155840]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr44,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr29,lpa4c16aedddr30,lpa4c16aedddr32,lpa4c16aedddr34,lpa4c16aedddr36,lpa4c16aedddr37,lpa4c16aedddr45,lpa4c16aedddr48,lpa4c16aedddr42],[4,4826947988,334748712,5011567142,10128843824,4340332232,3679037146,3098614180,2316935432,1288065192,644020596,2390947954,8965055452,1879380069,386155840]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr32,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr49,lpa4c16aedddr36,lpa4c16aedddr50,lpa4c16aedddr47,lpa4c16aedddr51,lpa4c16aedddr52],[4,4826947988,334748712,10403294988,2824163016,274451164,2316935432,3359806052,1288065192,8141701960,644020596,293271003,386155840,17273869924,6344436264]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr32,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr50,lpa4c16aedddr47,lpa4c16aedddr54,lpa4c16aedddr55,lpa4c16aedddr15,lpa4c16aedddr56,lpa4c16aedddr57],[4,4826947988,334748712,19093899276,3098614180,2316935432,1288065192,644020596,1879380069,386155840,18371674580,7517520276,7358026292,6344436264,13587505376]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr32,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr58,lpa4c16aedddr50,lpa4c16aedddr47,lpa4c16aedddr54,lpa4c16aedddr15,lpa4c16aedddr56,lpa4c16aedddr59],[4,4826947988,334748712,10128843824,3098614180,2316935432,1288065192,644020596,8965055452,1879380069,386155840,-5628421424,7358026292,6344436264,6069985100]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr49,lpa4c16aedddr36,lpa4c16aedddr61,lpa4c16aedddr62,lpa4c16aedddr58,lpa4c16aedddr38,lpa4c16aedddr50,lpa4c16aedddr41,lpa4c16aedddr42],[28,33788635916,2343240984,72823064916,21690299260,9016456344,3660919228,22490513672,847224944,3660919228,44411053848,40264874492,42489895700,13155660483,16218548024,2703090880]⟩,⟨[lpa4c16aedddr27,lpa4c16aedddr28,lpa4c16aedddr43,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr32,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr49,lpa4c16aedddr36,lpa4c16aedddr61,lpa4c16aedddr62,lpa4c16aedddr58,lpa4c16aedddr38,lpa4c16aedddr63,lpa4c16aedddr64],[28,33788635916,2343240984,72823064916,21690299260,16218548024,9016456344,3660919228,22490513672,847224944,3660919228,44411053848,40264874492,42489895700,13155660483,2703090880]⟩]
private theorem lpa4c16aedddk4:FQ.allOk 15 lpa4c16aedddc4=true:=by decide +kernel
@[reducible] private noncomputable def lpa4c16aedddc5:List FQ.C:=[⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr68,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr49,lpa4c16aedddr36,lpa4c16aedddr70,lpa4c16aedddr41,lpa4c16aedddr71,lpa4c16aedddr72],[1,83687178,1586104066,4120236654,3105521973,412769751,361883794,579233858,322016298,39861496,1155612481,161005149,1206736997,3182670026,96538960,1879380069]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr70,lpa4c16aedddr41,lpa4c16aedddr74,lpa4c16aedddr71,lpa4c16aedddr75],[60,5021230680,95166243960,116886837804,36335512888,57615552716,25521075312,72000288012,34754031480,19320977880,23909479540,9660308940,72404219820,128484657792,7809442971,5792337600,81525032256]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr68,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr36,lpa4c16aedddr70,lpa4c16aedddr41,lpa4c16aedddr76,lpa4c16aedddr77,lpa4c16aedddr72],[12,1004246136,19033248792,17085690380,4909114208,330787088,8965055452,6950806296,3864195576,14345687724,1932061788,14480843964,47436940160,1155612481,1158467520,27175010752]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr70,lpa4c16aedddr41,lpa4c16aedddr78,lpa4c16aedddr77,lpa4c16aedddr75],[60,5021230680,95166243960,116886837804,36335512888,57615552716,25521075312,72000288012,34754031480,19320977880,23909479540,9660308940,72404219820,128484657792,7809442971,5792337600,81525032256]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr36,lpa4c16aedddr70,lpa4c16aedddr79,lpa4c16aedddr80,lpa4c16aedddr81,lpa4c16aedddr82,lpa4c16aedddr40,lpa4c16aedddr77],[12,40580267540,330787088,8965055452,6950806296,3680433592,3864195576,18026121316,1932061788,14480843964,1228680616,6913081344,20261929408,-1155612481,1004246136,1158467520]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr36,lpa4c16aedddr70,lpa4c16aedddr80,lpa4c16aedddr81,lpa4c16aedddr83,lpa4c16aedddr84,lpa4c16aedddr77],[4,334748712,2578791612,19093899276,3098614180,2316935432,13589778672,1288065192,18371674580,644020596,4826947988,2304360448,3765624652,8965055452,1879380069,386155840]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr7,lpa4c16aedddr29,lpa4c16aedddr85,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr35,lpa4c16aedddr36,lpa4c16aedddr86,lpa4c16aedddr87,lpa4c16aedddr88,lpa4c16aedddr89,lpa4c16aedddr51],[6,7240421982,5676641340,1829617117,2241263863,4647921270,3475403148,2343780534,1932097788,9516624396,966030894,-2311224962,10696962654,502123068,579233760,27557511870]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr86,lpa4c16aedddr87,lpa4c16aedddr88,lpa4c16aedddr89,lpa4c16aedddr54,lpa4c16aedddr15,lpa4c16aedddr90],[3,3620210991,4758312198,9837896731,82696772,2241263863,1737701574,966048894,483015447,-1155612481,5348481327,251061534,289616880,4813700483,5518519719,6793752688]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr19,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr91,lpa4c16aedddr92,lpa4c16aedddr93,lpa4c16aedddr82,lpa4c16aedddr40,lpa4c16aedddr77],[84,101365907748,40716710724,145703774184,151954050292,31992886432,48655644072,27049369032,33473271356,13524432516,102221127196,92516030820,59271285088,-125989302176,22787477177,7029722952,8109272640]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr61,lpa4c16aedddr41,lpa4c16aedddr91,lpa4c16aedddr93,lpa4c16aedddr94,lpa4c16aedddr95],[60,72404219820,5021230680,27890382304,49610976148,36335512888,92796936968,4724426356,34754031480,19320977880,23909479540,9660308940,56080437972,67275861656,-81525032256,7809442971,5792337600]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr61,lpa4c16aedddr41,lpa4c16aedddr91,lpa4c16aedddr93,lpa4c16aedddr96,lpa4c16aedddr40,lpa4c16aedddr97],[60,72404219820,27890382304,49610976148,36335512888,92796936968,4724426356,34754031480,19320977880,23909479540,9660308940,56080437972,67275861656,-81525032256,7809442971,5021230680,5792337600]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr12,lpa4c16aedddr39,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr91,lpa4c16aedddr93,lpa4c16aedddr98,lpa4c16aedddr99,lpa4c16aedddr15,lpa4c16aedddr100],[4,4826947988,334748712,796287900,3820838876,2131201276,7997642548,2316935432,1288065192,644020596,8227350844,5548128364,-7679329640,894684113,386155840,7358026292,3740545816]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr87,lpa4c16aedddr98,lpa4c16aedddr99,lpa4c16aedddr15,lpa4c16aedddr101,lpa4c16aedddr51],[12,14480843964,1004246136,19033248792,39351586924,330787088,8965055452,6950806296,3864195576,1932061788,21393925308,-1155612481,1158467520,22074078876,27175010752,19254801932]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr93,lpa4c16aedddr98,lpa4c16aedddr99,lpa4c16aedddr15,lpa4c16aedddr54,lpa4c16aedddr102],[20,24134739940,1673743560,31722081320,38962279268,8507025104,24000096004,11584677160,6440325960,3220102980,18693479324,-27175010752,2603147657,1930779200,36790131460,-4142011116,-27175010752]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr103,lpa4c16aedddr61,lpa4c16aedddr41,lpa4c16aedddr93,lpa4c16aedddr98,lpa4c16aedddr99,lpa4c16aedddr104,lpa4c16aedddr105],[20,24134739940,1673743560,31722081320,38962279268,4142011116,8507025104,24000096004,11584677160,36790131460,3220102980,18693479324,-27175010752,2603147657,1930779200,6440325960,30395113732]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr60,lpa4c16aedddr61,lpa4c16aedddr106,lpa4c16aedddr107,lpa4c16aedddr87,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr51,lpa4c16aedddr104,lpa4c16aedddr109],[60,72404219820,21718420772,92960185932,46479212700,34754031480,68632780368,9660308940,19657490476,26895166356,135920330060,-28190701035,5021230680,5792337600,206942338332,67084951242,47763973362]⟩]
private theorem lpa4c16aedddk5:FQ.allOk 16 lpa4c16aedddc5=true:=by decide +kernel
@[reducible] private noncomputable def lpa4c16aedddc6:List FQ.C:=[⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr106,lpa4c16aedddr110,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr111,lpa4c16aedddr112],[12,14480843964,8904404968,57247537592,25604635564,9295842540,6950806296,4781895908,1932061788,19121449988,10128843824,26895166356,-5638140207,1004246136,1158467520,3864195576,69458274000]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr106,lpa4c16aedddr93,lpa4c16aedddr87,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr51,lpa4c16aedddr111,lpa4c16aedddr113],[36,43442531892,25422684112,76813906692,27887527620,20852418888,14345687724,5796185364,31677062264,80685499068,98844525004,-16914420621,3012738408,3475402560,150999383496,11592586728,25938490452]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr73,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr106,lpa4c16aedddr93,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr51,lpa4c16aedddr114,lpa4c16aedddr115],[4,4826947988,14167485720,10128843824,3098614180,2316935432,3679013146,644020596,397113028,6364633092,8965055452,-1879380069,334748712,386155840,18371674580,2390947954,14187702548]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr36,lpa4c16aedddr61,lpa4c16aedddr93,lpa4c16aedddr87,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr51,lpa4c16aedddr114,lpa4c16aedddr116,lpa4c16aedddr117],[4,4826947988,19093899276,3098614180,2316935432,3679013146,506805014,137215582,4551135517,16233579470,-1879380069,334748712,386155840,18371674580,2390947954,4413919935,10758336199]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr61,lpa4c16aedddr106,lpa4c16aedddr93,lpa4c16aedddr87,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr51,lpa4c16aedddr114,lpa4c16aedddr118,lpa4c16aedddr117],[36,43442531892,119679509660,27887527620,20852418888,33111118314,5796185364,24963104568,80685499068,125700355788,-16914420621,3012738408,3475402560,176706936160,21518531586,11361864940,66222236628]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr44,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr61,lpa4c16aedddr79,lpa4c16aedddr106,lpa4c16aedddr93,lpa4c16aedddr87,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr51,lpa4c16aedddr114,lpa4c16aedddr119],[12,14480843964,14248353032,9295842540,6950806296,11037039438,1932061788,11829564492,23037087440,48969245232,27184066012,-5638140207,1004246136,1158467520,43285459248,7172843862,22074078876]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr93,lpa4c16aedddr110,lpa4c16aedddr87,lpa4c16aedddr108,lpa4c16aedddr40,lpa4c16aedddr77,lpa4c16aedddr54,lpa4c16aedddr102,lpa4c16aedddr15],[12,14480843964,19033248792,33281601824,9295842540,6950806296,3864195576,1932061788,2895070352,24000096004,27184066012,-5638140207,1004246136,1158467520,-40885360276,2895070352,22074078876]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr60,lpa4c16aedddr61,lpa4c16aedddr106,lpa4c16aedddr93,lpa4c16aedddr110,lpa4c16aedddr87,lpa4c16aedddr120,lpa4c16aedddr77],[60,72404219820,5021230680,66587711396,137829476556,46479212700,34754031480,19320977880,437969388,23763489744,9660308940,28578532564,71632416888,62843414892,135920330060,28190701035,5792337600]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr60,lpa4c16aedddr61,lpa4c16aedddr106,lpa4c16aedddr93,lpa4c16aedddr110,lpa4c16aedddr87,lpa4c16aedddr77,lpa4c16aedddr121],[60,72404219820,5021230680,66587711396,137829476556,46479212700,34754031480,19320977880,437969388,23763489744,9660308940,28578532564,71632416888,62843414892,135920330060,5792337600,28190701035]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr106,lpa4c16aedddr91,lpa4c16aedddr93,lpa4c16aedddr110,lpa4c16aedddr122,lpa4c16aedddr123,lpa4c16aedddr124],[12,1004246136,7775880730,16285035750,11288159051,1968559237,6950806296,3864195576,4781895908,1932061788,1949646885,9307721177,-8240676430,1307001544,-17366859056,-14480843964,1158467520]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr106,lpa4c16aedddr91,lpa4c16aedddr93,lpa4c16aedddr110,lpa4c16aedddr125,lpa4c16aedddr126,lpa4c16aedddr124],[12,1004246136,7775880730,16285035750,11288159051,1968559237,6950806296,3864195576,4781895908,1932061788,1949646885,9307721177,-8240676430,1307001544,-12539911068,4826947988,1158467520]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr66,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr106,lpa4c16aedddr91,lpa4c16aedddr93,lpa4c16aedddr110,lpa4c16aedddr127,lpa4c16aedddr128,lpa4c16aedddr124],[12,1004246136,7775880730,16285035750,11288159051,1968559237,6950806296,3864195576,4781895908,1932061788,1949646885,9307721177,-8240676430,1307001544,2886015092,14480843964,1158467520]⟩]
private theorem lpa4c16aedddk6:FQ.allOk 16 lpa4c16aedddc6=true:=by decide +kernel
@[reducible] private noncomputable def lpa4c16aedddc7:List FQ.C:=[⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr86,lpa4c16aedddr40,lpa4c16aedddr129,lpa4c16aedddr99,lpa4c16aedddr130],[15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,7809442971,1255307670,5095314516,1448084400,5095314516]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr86,lpa4c16aedddr40,lpa4c16aedddr129,lpa4c16aedddr99,lpa4c16aedddr131],[3,3620210991,4758312198,3044144043,82696772,2241263863,1737701574,1227278552,966048894,4813700483,483015447,8239024049,-1155612481,251061534,3396876344,289616880,3396876344]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr86,lpa4c16aedddr132,lpa4c16aedddr133,lpa4c16aedddr95,lpa4c16aedddr130],[15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,7809442971,5095314516,1255307670,1448084400,5095314516]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr86,lpa4c16aedddr132,lpa4c16aedddr133,lpa4c16aedddr95,lpa4c16aedddr131],[3,3620210991,4758312198,3044144043,82696772,2241263863,1737701574,1227278552,966048894,4813700483,483015447,8239024049,-1155612481,3396876344,251061534,289616880,3396876344]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr86,lpa4c16aedddr134,lpa4c16aedddr133,lpa4c16aedddr135,lpa4c16aedddr130],[15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,7809442971,5095314516,1255307670,1448084400,5095314516]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr28,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr36,lpa4c16aedddr41,lpa4c16aedddr86,lpa4c16aedddr134,lpa4c16aedddr133,lpa4c16aedddr135,lpa4c16aedddr131],[3,3620210991,4758312198,3044144043,82696772,2241263863,1737701574,1227278552,966048894,4813700483,483015447,8239024049,-1155612481,3396876344,251061534,289616880,3396876344]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr19,lpa4c16aedddr73,lpa4c16aedddr12,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr136,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr36,lpa4c16aedddr70,lpa4c16aedddr86,lpa4c16aedddr137,lpa4c16aedddr138,lpa4c16aedddr139,lpa4c16aedddr130],[3,3499861470,6599412327,810015062,2125707199,1024363620,3348324255,1737701574,1258450728,966048894,1195473977,483015447,3620210991,1058508303,251061534,4914092016,289616880,830295294]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr35,lpa4c16aedddr36,lpa4c16aedddr61,lpa4c16aedddr86,lpa4c16aedddr140,lpa4c16aedddr137,lpa4c16aedddr138,lpa4c16aedddr139,lpa4c16aedddr131,lpa4c16aedddr123],[3,1909127472,5328121417,82696772,2241263863,1737701574,966048894,245745735,2849184726,237269712,245745735,-1155612481,2283977374,251061534,1592910840,289616880,830295294,-3620210991]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr68,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr69,lpa4c16aedddr36,lpa4c16aedddr86,lpa4c16aedddr137,lpa4c16aedddr139,lpa4c16aedddr131,lpa4c16aedddr125,lpa4c16aedddr126,lpa4c16aedddr141],[3,4758312198,4271422595,1227278552,82696772,2241263863,1737701574,966048894,3586421931,483015447,-1155612481,251061534,289616880,3396876344,-386173843,1206736997,2566581050]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr7,lpa4c16aedddr29,lpa4c16aedddr85,lpa4c16aedddr30,lpa4c16aedddr39,lpa4c16aedddr33,lpa4c16aedddr34,lpa4c16aedddr35,lpa4c16aedddr36,lpa4c16aedddr86,lpa4c16aedddr139,lpa4c16aedddr125,lpa4c16aedddr126,lpa4c16aedddr142,lpa4c16aedddr143,lpa4c16aedddr51],[6,5676641340,1829617117,2241263863,4647921270,3475403148,2343780534,1932097788,9516624396,966030894,-2311224962,579233760,-772347686,2413473994,502123068,1158467520,27557511870]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr53,lpa4c16aedddr36,lpa4c16aedddr86,lpa4c16aedddr139,lpa4c16aedddr125,lpa4c16aedddr126,lpa4c16aedddr142,lpa4c16aedddr143,lpa4c16aedddr54,lpa4c16aedddr15,lpa4c16aedddr90],[3,4758312198,9837896731,82696772,2241263863,1737701574,966048894,483015447,-1155612481,289616880,-386173843,1206736997,251061534,579233760,4813700483,5518519719,6793752688]⟩,⟨[lpa4c16aedddr65,lpa4c16aedddr67,lpa4c16aedddr7,lpa4c16aedddr30,lpa4c16aedddr31,lpa4c16aedddr39,lpa4c16aedddr34,lpa4c16aedddr60,lpa4c16aedddr35,lpa4c16aedddr36,lpa4c16aedddr61,lpa4c16aedddr70,lpa4c16aedddr86,lpa4c16aedddr140,lpa4c16aedddr137,lpa4c16aedddr139,lpa4c16aedddr131,lpa4c16aedddr128],[3,1909127472,5328121417,82696772,2241263863,1737701574,966048894,245745735,2849184726,237269712,245745735,2027300151,-1155612481,2283977374,251061534,289616880,830295294,1592910840]⟩]
private theorem lpa4c16aedddk7:FQ.allOk 17 lpa4c16aedddc7=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x273:Rules53 .a 32 ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 0 ζ h.q.hc h.q.hi h.q.hr h.bi h.so h.cz un ut ue yn ezr kwz z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 1 ζ h.q.hc h.q.hi h.q.hr h.bi h.so un ut ue yn ezr kwz z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut yn ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi ut yn ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut yn ezr erz z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lpa4c16aedddk2 0 h.q.hv.1 ez kwz z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uk yn z0x0 z0x2 d0x0 d1x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn z0x0 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn kz z0x0 z0x2 d0x0 d0x5 ve d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 8 ζ h.q.hc h.q.hL h.q.hi h.bi ut av uk yn ay ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa4c16aedddk4 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut av uk yn ay ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz ut uv uk yn cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz ut uv yn cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 4 ζ h.q.hi h.bi h.so h.cz un ut uv yn cm ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 5 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv yn cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv yn hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 6 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue yn hk g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn hk g0x0 wax0 wax2 d0x0 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz re ut av yn cm hk lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa4c16aedddk0 0 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz ut av ue yn ay hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 8 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz ut uv yn hk lmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 9 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue yn hk y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 10 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa4c16aedddk7 11 ζ h.q.he.2 h.q.hi h.bi h.so h.cz ut av ue yn ay cm hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (FQ.f8 lpa4c16aedddk3 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpa4c16aedddk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut av yn hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av ay hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av ay hg la high.eq wax0 wax1 wax3
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 yn hg la high.eq wax0 wax2 d0x0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hg high.eq wax0 wax2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um ay hg high.eq wax0 wax2 d0x1 d0x2
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk5 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz av ay lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lpa4c16aedddk0 1 d1x0 d3x0)
       ·rcases step53 r (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz av yn hg lm high.w2 wax0 wax1 wax2 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz av yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 2 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut yn hg lm high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 3 ζ h.q.hc h.q.hi h.bi h.cz ut yn ay high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d2x0
     ·rcases step53 r (21) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lpa4c16aedddk2 1 h.q.he.2 h.q.ha hg lm d0x0 d1x1 d2x0)
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact False.elim (FQ.f2 lpa4c16aedddk1 0 h.q.he.2 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 4 ζ h.q.hc h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 5 ζ h.q.hc h.q.he.1 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 5 ζ h.q.hc h.q.he.1 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av ay lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av ay lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 10 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpa4c16aedddk6 11 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x273
