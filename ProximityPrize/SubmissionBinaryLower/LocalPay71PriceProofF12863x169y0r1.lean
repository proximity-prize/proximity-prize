import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofF12863x169y0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp45e6d19260r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp45e6d19260r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp45e6d19260r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp45e6d19260r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp45e6d19260r4:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp45e6d19260r5:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp45e6d19260r6:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lp45e6d19260r7:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp45e6d19260r8:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp45e6d19260r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp45e6d19260r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp45e6d19260r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp45e6d19260r12:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp45e6d19260r13:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp45e6d19260r14:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp45e6d19260r15:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp45e6d19260r16:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp45e6d19260r17:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp45e6d19260r18:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp45e6d19260r19:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp45e6d19260r20:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp45e6d19260r21:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp45e6d19260r22:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp45e6d19260r23:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp45e6d19260r24:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp45e6d19260r25:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp45e6d19260r26:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp45e6d19260r27:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp45e6d19260r28:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp45e6d19260r29:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp45e6d19260r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp45e6d19260r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp45e6d19260r32:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (9097172272) (.v 1))) (.mul (-1974667859) (.v 2))) (.mul (1283476533) (.v 3))) (.mul (13716523867) (.sub (.v 4) (.v 5)))) (.mul (-15000000000) (.v 6))) (.mul (-691194526) (.sub (.v 7) (.v 5)))) (.mul (1151289443) (.v 8))) (.mul (651266462) (.v 9))) (.mul (2300149107) (.v 10))) (.mul (10) (.v 11))) (.mul (863153017) (.v 12))) (.mul (807793213) (.v 13))) (.mul (86399225) (.v 14))) (.k 0)
private noncomputable def lp45e6d19260r33:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp45e6d19260r34:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp45e6d19260r35:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp45e6d19260r36:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp45e6d19260r37:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp45e6d19260r38:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp45e6d19260r39:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp45e6d19260r40:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp45e6d19260r41:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp45e6d19260r42:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp45e6d19260r43:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp45e6d19260r44:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp45e6d19260r45:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp45e6d19260r46:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp45e6d19260r47:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp45e6d19260r48:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp45e6d19260r49:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp45e6d19260r50:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp45e6d19260r51:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp45e6d19260r52:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp45e6d19260r53:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp45e6d19260r54:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp45e6d19260r55:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 2)))
private noncomputable def lp45e6d19260r56:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45e6d19260r57:FQ.R:=.le (.mul (128) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45e6d19260r58:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp45e6d19260r59:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp45e6d19260r60:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp45e6d19260r61:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp45e6d19260r62:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp45e6d19260r63:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp45e6d19260r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp45e6d19260r65:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp45e6d19260r66:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp45e6d19260r67:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp45e6d19260r68:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp45e6d19260r69:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp45e6d19260r70:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp45e6d19260r71:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45e6d19260r72:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp45e6d19260r73:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp45e6d19260r74:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp45e6d19260r75:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp45e6d19260r76:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp45e6d19260r77:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp45e6d19260r78:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp45e6d19260r79:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp45e6d19260r80:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp45e6d19260r81:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp45e6d19260r82:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp45e6d19260r83:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp45e6d19260r84:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp45e6d19260r85:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp45e6d19260r86:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp45e6d19260r87:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp45e6d19260r88:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp45e6d19260r89:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp45e6d19260r90:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp45e6d19260r91:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp45e6d19260r92:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp45e6d19260r93:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp45e6d19260r94:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp45e6d19260r95:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp45e6d19260r96:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp45e6d19260r97:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp45e6d19260r98:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp45e6d19260r99:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp45e6d19260r100:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp45e6d19260r101:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp45e6d19260r102:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (9097172272) (.v 1))) (.mul (-1974667859) (.v 2))) (.mul (1283476533) (.v 3))) (.mul (13716523867) (.sub (.v 4) (.v 5)))) (.mul (-15000000000) (.v 6))) (.mul (-691194526) (.sub (.v 7) (.v 5)))) (.mul (1151289443) (.v 8))) (.mul (1974670979) (.v 6))) (.mul (651266462) (.v 9))) (.mul (2300149107) (.v 10))) (.mul (-8467968254) (.v 11))) (.mul (10) (.v 12))) (.mul (863153017) (.v 13))) (.mul (807793213) (.v 14))) (.mul (86399225) (.v 15))) (.k 0)
private noncomputable def lp45e6d19260r103:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp45e6d19260r104:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp45e6d19260r105:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp45e6d19260r106:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp45e6d19260r107:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp45e6d19260r108:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp45e6d19260r109:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp45e6d19260r110:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r111:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp45e6d19260r112:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp45e6d19260r113:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp45e6d19260r114:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp45e6d19260r115:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp45e6d19260r116:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp45e6d19260r117:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp45e6d19260r118:FQ.R:=.le (.mul (30) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r119:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp45e6d19260r120:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp45e6d19260r121:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r122:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45e6d19260r123:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def lp45e6d19260r124:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp45e6d19260r125:FQ.R:=.le (.add (.k 91) (.k 1)) (.v 4)
private noncomputable def lp45e6d19260r126:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp45e6d19260r127:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp45e6d19260r128:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp45e6d19260r129:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp45e6d19260r130:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp45e6d19260r131:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp45e6d19260r132:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp45e6d19260r133:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp45e6d19260r134:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp45e6d19260r135:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp45e6d19260r136:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp45e6d19260r137:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp45e6d19260r138:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r139:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp45e6d19260r140:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp45e6d19260r141:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp45e6d19260r142:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r143:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lp45e6d19260r144:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp45e6d19260r145:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r146:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp45e6d19260r147:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp45e6d19260r148:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp45e6d19260r149:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp45e6d19260r150:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp45e6d19260r151:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp45e6d19260r152:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp45e6d19260r153:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp45e6d19260r154:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp45e6d19260r155:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp45e6d19260r156:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp45e6d19260r157:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp45e6d19260r158:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp45e6d19260r159:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp45e6d19260r160:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp45e6d19260r161:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r162:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp45e6d19260r163:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r164:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp45e6d19260r165:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def lp45e6d19260r166:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp45e6d19260r167:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp45e6d19260r168:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def lp45e6d19260r169:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp45e6d19260r170:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp45e6d19260r171:FQ.R:=.le (.v 4) (.k 91)
private noncomputable def lp45e6d19260r172:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp45e6d19260r173:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def lp45e6d19260r174:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def lp45e6d19260r175:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp45e6d19260r176:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp45e6d19260r177:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp45e6d19260r178:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r179:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp45e6d19260r180:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp45e6d19260r181:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp45e6d19260r182:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp45e6d19260r183:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp45e6d19260r184:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp45e6d19260r185:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp45e6d19260r186:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp45e6d19260r187:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45e6d19260r188:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r189:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp45e6d19260r190:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45e6d19260r191:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp45e6d19260r192:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp45e6d19260r193:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp45e6d19260r194:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp45e6d19260r195:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp45e6d19260r196:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp45e6d19260r197:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lp45e6d19260r198:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp45e6d19260r199:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp45e6d19260r200:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp45e6d19260c0:List FQ.C:=[⟨[lp45e6d19260r0,lp45e6d19260r1],[1,1]⟩,⟨[lp45e6d19260r1,lp45e6d19260r0],[1,1]⟩,⟨[lp45e6d19260r2,lp45e6d19260r3],[1,1]⟩]
private theorem lp45e6d19260k0:FQ.allOk 1 lp45e6d19260c0=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c1:List FQ.C:=[⟨[lp45e6d19260r4,lp45e6d19260r5,lp45e6d19260r6],[1,1,1]⟩,⟨[lp45e6d19260r1,lp45e6d19260r7,lp45e6d19260r8],[1,2,1]⟩]
private theorem lp45e6d19260k1:FQ.allOk 2 lp45e6d19260c1=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c2:List FQ.C:=[⟨[lp45e6d19260r9,lp45e6d19260r10],[1,1]⟩]
private theorem lp45e6d19260k2:FQ.allOk 3 lp45e6d19260c2=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c3:List FQ.C:=[⟨[lp45e6d19260r11,lp45e6d19260r12,lp45e6d19260r13,lp45e6d19260r14,lp45e6d19260r15],[4,4,4,1,4]⟩]
private theorem lp45e6d19260k3:FQ.allOk 6 lp45e6d19260c3=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c4:List FQ.C:=[⟨[lp45e6d19260r11,lp45e6d19260r16,lp45e6d19260r17,lp45e6d19260r18,lp45e6d19260r19,lp45e6d19260r20,lp45e6d19260r21,lp45e6d19260r22,lp45e6d19260r23],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp45e6d19260r11,lp45e6d19260r24,lp45e6d19260r25,lp45e6d19260r18,lp45e6d19260r26,lp45e6d19260r27,lp45e6d19260r28,lp45e6d19260r29,lp45e6d19260r30],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp45e6d19260r11,lp45e6d19260r24,lp45e6d19260r25,lp45e6d19260r18,lp45e6d19260r26,lp45e6d19260r27,lp45e6d19260r28,lp45e6d19260r29,lp45e6d19260r31],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp45e6d19260k4:FQ.allOk 8 lp45e6d19260c4=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c5:List FQ.C:=[⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r34,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r39,lp45e6d19260r40,lp45e6d19260r41,lp45e6d19260r42,lp45e6d19260r43,lp45e6d19260r44,lp45e6d19260r45],[2,2302578886,14245002426,30000005280,160,41805661456,20,1302532924,4600298214,13025329501,13025329341,3949341158,-2566952426,1726306034,1615586426,172798450]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r49,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r52,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r55],[4,4605157772,3452612068,3231172852,36388687488,15712641076,7898684236,83611322912,40,2605065848,26050658682,23611312512,52101317364,345596900,16850062254,9914957967]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r11,lp45e6d19260r49,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r56,lp45e6d19260r57,lp45e6d19260r58,lp45e6d19260r59],[4,4605157772,3452612068,3231172852,36388687488,1600,83611322912,40,2605065848,26050658682,345596900,16850062254,60000000000,5085042033,7898671436,7898682636]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r11,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r60,lp45e6d19260r52,lp45e6d19260r53,lp45e6d19260r56,lp45e6d19260r61,lp45e6d19260r62,lp45e6d19260r63],[1,1151289443,863153017,807793213,4012129839,20902830728,10,651266462,2300149107,1974671059,3110371374,86399225,9914957967,-1974674259,13025329341,5085042033]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r11,lp45e6d19260r49,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r56,lp45e6d19260r57,lp45e6d19260r59,lp45e6d19260r58],[4,4605157772,3452612068,3231172852,36388687488,1600,83611322912,40,2605065848,26050658682,345596900,16850062254,60000000000,5085042033,7898682636,7898671436]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r65,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r66],[4,4605157772,3452612068,3231172852,36388687488,135712644276,53611322112,30000000800,40,2605065848,26050658682,23611312512,9914957967,345596900,16850062254,82101318164]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r52,lp45e6d19260r53,lp45e6d19260r62,lp45e6d19260r56,lp45e6d19260r67],[3,3453868329,2589459051,2423379639,15255126099,12036389517,1974680659,60733821125,1974671059,30,1953799386,11305785181,259197675,25275093381,29744873901,6900447321]⟩]
private theorem lp45e6d19260k5:FQ.allOk 15 lp45e6d19260c5=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c6:List FQ.C:=[⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r70,lp45e6d19260r51,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r73],[6,6907736658,5178918102,4846759278,225461564228,147309571988,125416984368,60,90000001794,606,46891185567,1302532924,89999999394,32784986338,518395350,64351081101,90000001794]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r41,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r75,lp45e6d19260r76,lp45e6d19260r77],[4,4605157772,3452612068,3231172852,63173484774,89673429433,83611322912,40,26050658682,9851856070,43635479310,11198433673,345596900,16850062254,21207590183,1302532924,55440509606]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r80],[4,4605157772,3452612068,3231172852,70419011876,31343035760,404,83611322912,40,13025329240,26050658682,65292365676,86050659676,11198433673,345596900,16850062254,1302532924]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r38,lp45e6d19260r50,lp45e6d19260r40,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r81,lp45e6d19260r82],[40,46051577720,34526120680,32311728520,822670474420,483176943180,221013179620,836113229120,400,300000005980,40739500260,51266464020,209240122800,111984336730,3455969000,8487335679,4537993561]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r75,lp45e6d19260r83],[4,4605157772,3452612068,3231172852,5126646200,57393694240,65292365676,6512665024,83611322912,40,26050658682,46974671956,11198433673,345596900,16850062254,19537993860,1302532924]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r40,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r84],[12,13815473316,10357836204,9693518556,271674497920,195877097028,28405269052,250833968736,120,26050658480,28405268446,49746707600,101848028148,33595301019,1036790700,803479162,651266462]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r85],[12,13815473316,10357836204,9693518556,172181082720,195877097028,28405269052,250833968736,120,13025329240,49746707600,78151976046,127898686628,33595301019,1036790700,50550186762,325633231]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r40,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r86,lp45e6d19260r87,lp45e6d19260r77],[80,92103155440,69052241360,64623457040,1561323505805,1672226458240,800,648753281405,489063589650,184834131960,31949583990,223968673460,6911938000,305051661090,21512664919,4537993561,690759883180]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r82],[4,4605157772,3452612068,3231172852,44368353396,57393694240,26050658884,83611322912,40,13025329240,26050658682,65292365676,33949342716,11198433673,345596900,16850062254,1302532924]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r86,lp45e6d19260r83],[4,4605157772,3452612068,3231172852,28086691846,44368365000,39075988124,83611322912,40,26050658682,52267036436,33949342716,11198433673,345596900,16850062254,651266462,651266462]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r84],[12,13815473316,10357836204,9693518556,146130389428,172181082720,78151976652,250833968736,120,26050658480,78151976046,195877097028,101848028148,33595301019,1036790700,50550186762,651266462]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r85],[12,13815473316,10357836204,9693518556,146130389428,172181082720,78151976652,250833968736,120,13025329240,78151976046,195877097028,127898686628,33595301019,1036790700,50550186762,325633231]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r86,lp45e6d19260r88,lp45e6d19260r77],[40,46051577720,34526120680,32311728520,104190222840,183176937200,608829799605,836113229120,400,421423514775,260506586820,111984336730,3455969000,168500622540,8487335679,4537993561,300000005980]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r41,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r82],[4,4605157772,3452612068,3231172852,13025330436,125292379672,65292365676,26050658884,83611322912,40,13025329240,26050658682,33949342716,11198433673,345596900,16850062254,1302532924]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r41,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r86,lp45e6d19260r83],[4,4605157772,3452612068,3231172852,9768998126,112267050432,52267036436,39075988124,83611322912,40,26050658682,33949342716,11198433673,345596900,16850062254,651266462,651266462]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r41,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r84],[12,13815473316,10357836204,9693518556,52101320548,375877139016,195877097028,78151976652,250833968736,120,26050658480,78151976046,101848028148,33595301019,1036790700,50550186762,651266462]⟩]
private theorem lp45e6d19260k6:FQ.allOk 16 lp45e6d19260c6=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c7:List FQ.C:=[⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r41,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r86,lp45e6d19260r89],[4,4605157772,3452612068,3231172852,9768998126,112267050432,52267036436,39075988124,83611322912,40,26050658682,33949342716,11198433673,345596900,16850062254,651266462,651266462]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r86,lp45e6d19260r90,lp45e6d19260r77],[240,276309466320,207156724080,193870371120,715901208260,1189821494420,3562218926410,5016679374720,2400,2437781217430,1563039520920,671906020380,20735814000,1011003735240,50924014074,4537993561,1709240164660]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r86,lp45e6d19260r91,lp45e6d19260r77],[560,644722088080,483365689520,452364199280,1458663119760,10861194637220,11705585207680,5600,3380832021660,3647092215480,2564477120800,1567780714220,48383566000,2359008715560,127898686628,4537993561,4018480341280]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r81,lp45e6d19260r82],[40,46051577720,34526120680,32311728520,273936820380,404190228820,430253302420,836113229120,400,300000005980,260506586820,483176943180,111984336730,3455969000,168500622540,8487335679,4537993561]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r41,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r75,lp45e6d19260r92],[4,4605157772,3452612068,3231172852,151343038152,65292365676,1600,83611322912,40,6512663424,26050658682,46974671956,11198433673,345596900,16850062254,19537993860,1302532924]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r40,lp45e6d19260r41,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r93,lp45e6d19260r87,lp45e6d19260r77],[80,92103155440,69052241360,64623457040,2279225499655,1672226458240,800,276645527835,465189566010,55823607630,153002100440,223968673460,6911938000,281177637450,13066759109,12983899371,1175179722430]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r93,lp45e6d19260r83],[4,4605157772,3452612068,3231172852,50881018016,53841331720,26050658884,83611322912,40,26050658682,61740003156,43422309436,11198433673,345596900,16850062254,355236252,947296672]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r93,lp45e6d19260r88,lp45e6d19260r77],[80,92103155440,69052241360,64623457040,208380445680,366353874400,1599589704765,1672226458240,800,630663637575,521013173640,223968673460,6911938000,337001245080,8487335679,17563322801,854620082330]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r82],[4,4605157772,3452612068,3231172852,57393694240,65292365676,5126646604,83611322912,40,13025329240,20924012280,26050658682,33949342716,11198433673,345596900,16850062254,1302532924]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r93,lp45e6d19260r83],[4,4605157772,3452612068,3231172852,53841331720,61740003156,15191673744,83611322912,40,10858985140,26050658682,43422309436,11198433673,345596900,16850062254,355236252,947296672]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r69,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r84],[12,13815473316,10357836204,9693518556,172181082720,195877097028,28405269052,250833968736,120,26050658480,49746707600,78151976046,101848028148,33595301019,1036790700,50550186762,651266462]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r93,lp45e6d19260r89],[4,4605157772,3452612068,3231172852,53841331720,61740003156,15191673744,83611322912,40,10858985140,26050658682,43422309436,11198433673,345596900,16850062254,355236252,947296672]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r93,lp45e6d19260r90,lp45e6d19260r77],[480,552618932640,414313448160,387740742240,1601549130100,2549389702420,9246271772570,10033358749440,4800,3432715369430,3126079041840,1343812040760,41471628000,2022007470480,50924014074,17563322801,4776454037960]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r93,lp45e6d19260r91,lp45e6d19260r77],[1040,1197341020720,897679137680,840104941520,2708945793840,4762600367200,20706849547940,21738943957120,10400,7935177446460,6773171257320,2911592754980,89855194000,4381016186040,127898686628,17563322801,10934427842280]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r40,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r94,lp45e6d19260r87,lp45e6d19260r77],[100,115128944300,86315301700,80779321300,2839051810165,2090283072800,1000,622705783715,449984500170,15916015760,201281966880,279960841825,8639922500,219969589470,21512664919,11050658181,1616393126140]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r94,lp45e6d19260r83],[20,23025788860,17263060340,16155864260,264174087010,286968471200,130253294420,418056614560,200,130253293410,326461828380,234873359780,55992168365,1727984500,84250311270,1953799386,4558865234]⟩]
private theorem lp45e6d19260k7:FQ.allOk 16 lp45e6d19260c7=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c8:List FQ.C:=[⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r94,lp45e6d19260r88,lp45e6d19260r77],[20,23025788860,17263060340,16155864260,52095111420,91588468600,424652155255,418056614560,200,175347858725,130253293410,55992168365,1727984500,84250311270,2829111893,3683552727,234873359780]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r94,lp45e6d19260r83],[20,23025788860,17263060340,16155864260,286968471200,326461828380,67965553050,418056614560,200,62287741370,130253293410,234873359780,55992168365,1727984500,84250311270,1953799386,4558865234]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r79,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r94,lp45e6d19260r89],[20,23025788860,17263060340,16155864260,286968471200,326461828380,67965553050,418056614560,200,62287741370,130253293410,234873359780,55992168365,1727984500,84250311270,1953799386,4558865234]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r94,lp45e6d19260r90,lp45e6d19260r77],[40,46051577720,34526120680,32311728520,128747241020,207733955380,824747292330,836113229120,400,326138699270,260506586820,111984336730,3455969000,168500622540,5658223786,1227850909,445189701380]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r54,lp45e6d19260r94,lp45e6d19260r91,lp45e6d19260r77],[800,921031554400,690522413600,646234570400,2083804456800,20723296008740,16722264582400,8000,3276704550460,5210131736400,3663538744000,2239686734600,69119380000,3370012450800,127898686628,11050658181,9394934391200]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r78,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r74,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r95,lp45e6d19260r40,lp45e6d19260r41,lp45e6d19260r96,lp45e6d19260r71,lp45e6d19260r72,lp45e6d19260r97],[4,4605157772,3452612068,3231172852,92310882419,285334973145,12223204295,13940079665,83611322912,40,304916741,14549913147,125955306996,11805662276,21784428985,345596900,2300149107]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r95,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r65,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r98,lp45e6d19260r75],[118,135852154274,101852056006,95319599134,2781680493460,2138275657024,328258368880,1180,8507267818,68342174698,768494431119,1701657825302,724631980457,10195108550,497076836493,3388783588746,1728562881722]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r65,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r98,lp45e6d19260r75,lp45e6d19260r86],[12,13815473316,10357836204,9693518556,63660898028,156801147708,229909955260,20924013476,120,78151976046,96801108112,74051865293,1036790700,50550186762,471683894296,177227965568,3907598772]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r65,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r98,lp45e6d19260r75,lp45e6d19260r93],[4,4605157772,3452612068,3231172852,12536746516,78317707716,72294875340,11316447572,40,26050658682,40950588864,32282063821,345596900,16850062254,178936846832,37367106456,1302532924]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r36,lp45e6d19260r50,lp45e6d19260r51,lp45e6d19260r65,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r98,lp45e6d19260r75,lp45e6d19260r94],[12,13815473316,10357836204,9693518556,11559581068,313105098588,203859296780,46974671956,120,78151976046,148902425072,100102523773,1036790700,50550186762,523785211256,125126648608,3907598772]⟩,⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r48,lp45e6d19260r35,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r99,lp45e6d19260r51,lp45e6d19260r52,lp45e6d19260r65,lp45e6d19260r53,lp45e6d19260r58,lp45e6d19260r97,lp45e6d19260r100,lp45e6d19260r101],[4,4605157772,3452612068,3231172852,43289134809,83611322912,40,304916741,145907630656,5210119656,6098335224,9914957967,345596900,2688551780,2300149107,116807804362,11500745535]⟩,⟨[lp45e6d19260r102,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r105,lp45e6d19260r50,lp45e6d19260r106,lp45e6d19260r107,lp45e6d19260r108,lp45e6d19260r109,lp45e6d19260r110],[2,1726306034,1615586426,13250967930,15528478959,1184570414,40522184923,1184564014,20,1302532924,16850062254,4600298214,2302578886,98912519,14633357622,12700777593,172798450]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r111,lp45e6d19260r112,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r115,lp45e6d19260r116,lp45e6d19260r117,lp45e6d19260r118],[3,3453868329,1974680659,60775574461,1932917723,30,1953799386,17750237720,6900447321,1974672019,21325749343,15405847,41753336,25403904762,2589459051,2423379639,259197675]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r119,lp45e6d19260r115,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r122,lp45e6d19260r62,lp45e6d19260r123],[2,2302578886,1726306034,87022390842,23611316272,18194345184,20,1302532924,4600298214,18194345824,16935936508,-4202989033,1615586426,172798450,44245003866,26050658682,50633693434]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r105,lp45e6d19260r115,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r124,lp45e6d19260r125],[12,13815473316,10357836204,156303948252,93368698792,7898722636,242935284500,7898684236,120,7815197544,156303952092,101615619048,98912519,9693518556,1036790700,27601789284,164202636328]⟩]
private theorem lp45e6d19260k8:FQ.allOk 16 lp45e6d19260c8=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c9:List FQ.C:=[⟨[lp45e6d19260r32,lp45e6d19260r33,lp45e6d19260r46,lp45e6d19260r47,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r64,lp45e6d19260r36,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r126,lp45e6d19260r51,lp45e6d19260r65,lp45e6d19260r53,lp45e6d19260r54,lp45e6d19260r73,lp45e6d19260r127,lp45e6d19260r66],[4,4605157772,3452612068,3231172852,457380576948,70833956736,83611322912,40,2605065848,26050658682,107222644224,60000000000,9914957967,345596900,16850062254,107222644224,107222644224,350157928724]⟩,⟨[lp45e6d19260r102,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r38,lp45e6d19260r128,lp45e6d19260r50,lp45e6d19260r129,lp45e6d19260r99,lp45e6d19260r106,lp45e6d19260r130,lp45e6d19260r119,lp45e6d19260r131,lp45e6d19260r132,lp45e6d19260r133],[8,6905224136,6462345704,370127788206,257516243402,167222645824,80,1905173113,3694215118,4368687119,3694215118,90446281448,9210315544,59681454904,269619371156,505305526,691193800,59107442696]⟩,⟨[lp45e6d19260r102,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r106,lp45e6d19260r130,lp45e6d19260r65,lp45e6d19260r132,lp45e6d19260r135],[20,17263060340,16155864260,260506580420,46146073768,318936915104,77367107388,350157928724,67898685836,200,13025329240,46002982140,86835528940,23025788860,182071696436,8524130753,1727984500,164202636328]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r105,lp45e6d19260r50,lp45e6d19260r130,lp45e6d19260r119,lp45e6d19260r113,lp45e6d19260r44,lp45e6d19260r136,lp45e6d19260r137,lp45e6d19260r138,lp45e6d19260r139],[3,3453868329,56784471447,19683165043,60733821125,1974671059,30,1953799386,25275093381,6900447321,56697413402,17708484384,98912519,2589459051,2423379639,20525329541,259197675,20525329541]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r105,lp45e6d19260r50,lp45e6d19260r130,lp45e6d19260r119,lp45e6d19260r113,lp45e6d19260r140,lp45e6d19260r141,lp45e6d19260r45,lp45e6d19260r142,lp45e6d19260r139],[3,3453868329,56784471447,19683165043,60733821125,1974671059,30,1953799386,25275093381,6900447321,56697413402,17708484384,98912519,20525329541,2589459051,2423379639,259197675,20525329541]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r105,lp45e6d19260r50,lp45e6d19260r130,lp45e6d19260r119,lp45e6d19260r113,lp45e6d19260r143,lp45e6d19260r141,lp45e6d19260r144,lp45e6d19260r145,lp45e6d19260r139],[3,3453868329,56784471447,19683165043,60733821125,1974671059,30,1953799386,25275093381,6900447321,56697413402,17708484384,98912519,20525329541,2589459051,2423379639,259197675,20525329541]⟩,⟨[lp45e6d19260r102,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r105,lp45e6d19260r50,lp45e6d19260r106,lp45e6d19260r119,lp45e6d19260r113,lp45e6d19260r146,lp45e6d19260r147,lp45e6d19260r148,lp45e6d19260r149,lp45e6d19260r139,lp45e6d19260r150],[3,56784471447,19683165043,60733821125,1974671059,30,1953799386,25275093381,6900447321,3453868329,17708484384,98912519,2589459051,2423379639,3285271827,259197675,20525329541,14216502476]⟩,⟨[lp45e6d19260r102,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r111,lp45e6d19260r112,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r147,lp45e6d19260r148,lp45e6d19260r149,lp45e6d19260r151,lp45e6d19260r152,lp45e6d19260r153],[3,1974680659,60775574461,1932917723,30,1953799386,17750237720,6900447321,1974672019,21325749343,15405847,41753336,2423379639,3285271827,259197675,2589459051,3719368014,-3453868329]⟩,⟨[lp45e6d19260r102,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r111,lp45e6d19260r112,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r147,lp45e6d19260r149,lp45e6d19260r151,lp45e6d19260r152,lp45e6d19260r154,lp45e6d19260r155],[3,1974680659,60775574461,1932917723,30,1953799386,17750237720,6900447321,1974672019,21325749343,15405847,41753336,2423379639,259197675,2589459051,3719368014,-2133982384,1151289443]⟩,⟨[lp45e6d19260r102,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r39,lp45e6d19260r50,lp45e6d19260r111,lp45e6d19260r112,lp45e6d19260r106,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r147,lp45e6d19260r149,lp45e6d19260r151,lp45e6d19260r152,lp45e6d19260r156],[3,1974680659,60775574461,1932917723,30,1953799386,17750237720,6900447321,1974672019,21325749343,168596502,15405847,41753336,2423379639,259197675,2589459051,3719368014,3285271827]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r129,lp45e6d19260r130,lp45e6d19260r119,lp45e6d19260r157,lp45e6d19260r158,lp45e6d19260r159,lp45e6d19260r160,lp45e6d19260r44,lp45e6d19260r161],[12,13815473316,9693518556,209068146648,726366511728,24342187528,120,7815197544,27601789284,33700124508,192276411176,166010089000,113245890604,242122166576,-146946015112,64943609467,10357836204,1036790700]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r130,lp45e6d19260r157,lp45e6d19260r159,lp45e6d19260r162,lp45e6d19260r163],[20,23025788860,17263060340,16155864260,192607894584,46146073768,318936915104,9468421552,282259242888,200,13025329240,46002982140,86835528940,159045907576,67898685836,-164202636328,27531960253,1727984500]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r130,lp45e6d19260r157,lp45e6d19260r159,lp45e6d19260r164,lp45e6d19260r44,lp45e6d19260r136,lp45e6d19260r142],[20,23025788860,192607894584,46146073768,318936915104,9468421552,282259242888,200,13025329240,46002982140,86835528940,159045907576,67898685836,-164202636328,27531960253,17263060340,16155864260,1727984500]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r134,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r130,lp45e6d19260r157,lp45e6d19260r159,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r165],[4,4605157772,3452612068,151425276072,223913714000,47222633824,58345532888,40,2605065848,9200596428,17367105788,201164727248,41805661456,-117518300132,19619354195,3231172852,345596900,141129621444]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r78,lp45e6d19260r11,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r122,lp45e6d19260r62,lp45e6d19260r166],[4,4605157772,3452612068,15797369752,36388689088,83611322912,40,2605065848,9200596428,7898671436,7898684236,49669241488,-1283476533,3231172852,345596900,67898685836,28405303056,15797355672]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r11,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r122,lp45e6d19260r62,lp45e6d19260r167,lp45e6d19260r168,lp45e6d19260r58],[2,2302578886,1726306034,18194344544,41805661456,20,1302532924,4600298214,-320,16935935868,345597343,1615586426,172798450,26050658042,26050658682,320,3949342438,3949335718]⟩]
private theorem lp45e6d19260k9:FQ.allOk 17 lp45e6d19260c9=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c10:List FQ.C:=[⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r11,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r119,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r122,lp45e6d19260r62,lp45e6d19260r61,lp45e6d19260r169],[4,4605157772,3452612068,52186058840,83611322912,40,2605065848,9200596428,15797369752,7898684236,49669241488,-1283476533,3231172852,345596900,67898685836,52101317364,-7898698316,7898684236]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r105,lp45e6d19260r130,lp45e6d19260r159,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r170,lp45e6d19260r171,lp45e6d19260r172,lp45e6d19260r173],[4,4605157772,3452612068,39075986844,314965028148,2895398016,80715924896,40,26050658884,122018406128,-77945139572,13023827435,3231172852,345596900,90970468812,75174353844,2605065848,1219666964]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r105,lp45e6d19260r130,lp45e6d19260r159,lp45e6d19260r120,lp45e6d19260r45,lp45e6d19260r121,lp45e6d19260r170,lp45e6d19260r171,lp45e6d19260r174],[4,4605157772,3452612068,52101316084,64878706740,65416978368,18194344544,40,2605065848,52101317364,59496825776,-46684349396,7813695739,3231172852,345596900,46684349396,23073036884,9200596428]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r128,lp45e6d19260r129,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r176,lp45e6d19260r115,lp45e6d19260r177,lp45e6d19260r44,lp45e6d19260r178,lp45e6d19260r172],[4,4605157772,3231172852,4289537007,48279189243,83611322912,40,304916741,9699942098,10117484117,46123600918,140476522932,9090108616,130330515208,-24894801085,3452612068,345596900,2300149107]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r119,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r177,lp45e6d19260r44,lp45e6d19260r178,lp45e6d19260r54,lp45e6d19260r179,lp45e6d19260r180,lp45e6d19260r181],[20,23025788860,16155864260,2432690833224,4714210704084,418056614560,200,130253293410,3893197458444,1421013197640,3011385760360,-566923977485,17263060340,1727984500,84250311270,860506602820,56050659482,99075989724]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r175,lp45e6d19260r176,lp45e6d19260r115,lp45e6d19260r177,lp45e6d19260r44,lp45e6d19260r178,lp45e6d19260r54,lp45e6d19260r179,lp45e6d19260r182],[12,13815473316,9693518556,95870501960,13590001932,85470014556,250833968736,120,78151976046,22101316564,4529987844,13210352792,-3850429599,10357836204,1036790700,50550186762,19166064864,7815197544]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r68,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r176,lp45e6d19260r115,lp45e6d19260r177,lp45e6d19260r44,lp45e6d19260r178,lp45e6d19260r54,lp45e6d19260r183,lp45e6d19260r184],[12,13815473316,9693518556,307561022748,133191022276,250833968736,120,78151976046,99075988512,258151977816,1212,221615620632,-42926417319,10357836204,1036790700,50550186762,31343037376,3907598772]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r177,lp45e6d19260r44,lp45e6d19260r178,lp45e6d19260r54,lp45e6d19260r185,lp45e6d19260r186],[12,13815473316,9693518556,227054398288,641092937784,250833968736,120,78151976046,664788952092,203278623644,570759882000,430020888472,-82002405039,10357836204,1036790700,50550186762,78151976652,7815197544]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r104,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r177,lp45e6d19260r44,lp45e6d19260r178,lp45e6d19260r54,lp45e6d19260r185,lp45e6d19260r186],[12,13815473316,9693518556,641092937784,227054398288,250833968736,120,78151976046,437734553804,203278623644,570759882000,430020888472,-82002405039,10357836204,1036790700,50550186762,78151976652,7815197544]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r128,lp45e6d19260r129,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r176,lp45e6d19260r115,lp45e6d19260r187,lp45e6d19260r188,lp45e6d19260r189],[12,13815473316,10357836204,9693518556,388815203954,470692024554,250833968736,120,6281764806,46989874904,309692782790,63232598592,156656849368,34426345292,161998923416,31748286591,1036790700,1533432738]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r159,lp45e6d19260r176,lp45e6d19260r115,lp45e6d19260r187,lp45e6d19260r188,lp45e6d19260r54,lp45e6d19260r179,lp45e6d19260r180],[4,4605157772,3452612068,3231172852,158317710860,84368352694,19075987018,83611322912,40,26050658682,20000000264,13949342890,73871873544,14308805773,345596900,16850062254,26050658042,1302532924]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r176,lp45e6d19260r115,lp45e6d19260r187,lp45e6d19260r188,lp45e6d19260r54,lp45e6d19260r183,lp45e6d19260r184],[12,13815473316,10357836204,9693518556,440752045024,250833968736,120,78151976046,133191022276,99075988512,258151977816,1212,221615620632,42926417319,1036790700,50550186762,31343037376,3907598772]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r25,lp45e6d19260r68,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r187,lp45e6d19260r188,lp45e6d19260r54,lp45e6d19260r185,lp45e6d19260r186],[12,13815473316,10357836204,9693518556,641092937784,227054398288,250833968736,120,78151976046,437734553804,203278623644,570759882000,430020888472,82002405039,1036790700,50550186762,78151976652,7815197544]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r50,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r115,lp45e6d19260r187,lp45e6d19260r188,lp45e6d19260r54,lp45e6d19260r185,lp45e6d19260r186],[12,13815473316,10357836204,9693518556,227054398288,641092937784,250833968736,120,78151976046,664788952092,203278623644,570759882000,430020888472,82002405039,1036790700,50550186762,78151976652,7815197544]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r38,lp45e6d19260r128,lp45e6d19260r129,lp45e6d19260r119,lp45e6d19260r175,lp45e6d19260r159,lp45e6d19260r176,lp45e6d19260r115,lp45e6d19260r110,lp45e6d19260r190],[4,4605157772,3452612068,3231172852,133864603368,156386197272,83611322912,40,9200596428,2605065848,17367105788,98289866552,13921513420,27002500320,12156974092,32190819976,345596900,6493608229]⟩,⟨[lp45e6d19260r102,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r175,lp45e6d19260r157,lp45e6d19260r159,lp45e6d19260r191,lp45e6d19260r153,lp45e6d19260r192],[12,10357836204,9693518556,121071128801,11168468109,59208739848,22200229083,235432250340,120,7815197544,27601789284,52101317364,27531960253,7700859198,593475114,-21140745052,-13815473316,1036790700]⟩]
private theorem lp45e6d19260k10:FQ.allOk 17 lp45e6d19260c10=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c11:List FQ.C:=[⟨[lp45e6d19260r102,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r175,lp45e6d19260r157,lp45e6d19260r159,lp45e6d19260r154,lp45e6d19260r155,lp45e6d19260r192],[12,10357836204,9693518556,121071128801,11168468109,59208739848,22200229083,235432250340,120,7815197544,27601789284,52101317364,27531960253,7700859198,593475114,-16535587280,4605157772,1036790700]⟩,⟨[lp45e6d19260r102,lp45e6d19260r103,lp45e6d19260r104,lp45e6d19260r48,lp45e6d19260r11,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r175,lp45e6d19260r157,lp45e6d19260r159,lp45e6d19260r193,lp45e6d19260r156,lp45e6d19260r192],[12,10357836204,9693518556,121071128801,11168468109,59208739848,22200229083,235432250340,120,7815197544,27601789284,52101317364,27531960253,7700859198,593475114,7325271736,13815473316,1036790700]⟩]
private theorem lp45e6d19260k11:FQ.allOk 17 lp45e6d19260c11=true:=by decide +kernel
@[reducible] private noncomputable def lp45e6d19260c12:List FQ.C:=[⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r129,lp45e6d19260r130,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r44,lp45e6d19260r136,lp45e6d19260r194,lp45e6d19260r138,lp45e6d19260r195],[10,11512894430,130253290210,144134130172,54017881074,198152001246,10876306034,100,6512664620,23001491070,28083437090,79522953788,8917846738,23073036884,8631530170,8077932130,20525329541,863992250,20525329541]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r129,lp45e6d19260r130,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r196,lp45e6d19260r141,lp45e6d19260r45,lp45e6d19260r142,lp45e6d19260r195],[10,11512894430,130253290210,144134130172,54017881074,198152001246,10876306034,100,6512664620,23001491070,28083437090,79522953788,8917846738,23073036884,20525329541,8631530170,8077932130,863992250,20525329541]⟩,⟨[lp45e6d19260r102,lp45e6d19260r33,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r50,lp45e6d19260r129,lp45e6d19260r130,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r197,lp45e6d19260r141,lp45e6d19260r144,lp45e6d19260r145,lp45e6d19260r195],[10,11512894430,130253290210,144134130172,54017881074,198152001246,10876306034,100,6512664620,23001491070,28083437090,79522953788,8917846738,23073036884,20525329541,8631530170,8077932130,863992250,20525329541]⟩,⟨[lp45e6d19260r102,lp45e6d19260r48,lp45e6d19260r25,lp45e6d19260r134,lp45e6d19260r35,lp45e6d19260r64,lp45e6d19260r43,lp45e6d19260r37,lp45e6d19260r38,lp45e6d19260r129,lp45e6d19260r106,lp45e6d19260r113,lp45e6d19260r114,lp45e6d19260r136,lp45e6d19260r198,lp45e6d19260r199,lp45e6d19260r148,lp45e6d19260r200,lp45e6d19260r195],[10,130253290210,159468457552,38683553694,198152001246,10876306034,100,6512664620,23001491070,43417764470,11512894430,8917846738,23073036884,504094009,8631530170,7573838121,91035848218,863992250,20525329541]⟩]
private theorem lp45e6d19260k12:FQ.allOk 18 lp45e6d19260c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x169y0r1:Rules53 .f 128 ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp45e6d19260k5 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 re ezr erz t0 l0 x0 y0
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut rb ez t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez erz t0 y0 d0x0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hz.hw t0 y0 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr hz.hw t0 y0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d2x0
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lp45e6d19260k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d2x0)
     ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ez ezr t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut t0 y0 d0x0 d1x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d1x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez t0 y0 d0x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut erz t0 y0 d0x0 d1x2 d1x3
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lp45e6d19260k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d2x0)
     ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez t0 y0 d0x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut t0 y0 d0x0 d1x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hz.hw t0 y0 d0x0 d1x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lp45e6d19260k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d2x0)
     ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ez ezr t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut t0 y0 d0x0 d1x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hz.hw t0 y0 d0x0 d1x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re ut hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp45e6d19260k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez t0 y0 d0x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez hz.hw t0 y0 d0x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw t0 y0 d0x0 d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp45e6d19260k0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az t0 y0 d1x1
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lp45e6d19260k3 0 h.q.hv.1 ez kwz tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp45e6d19260k5 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hK h.bi h.cz h.pay.pos ut ez kwz y0 d0x0 d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lp45e6d19260k0 0 d0x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp45e6d19260k5 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ut ay ez tf y0 d0x0 d3x1 d4x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f15 lp45e6d19260k5 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz kwz y0 d1x0 d5x0 d5x5 ve
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp45e6d19260k5 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d5x0 d6x0
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact False.elim (FQ.f2 lp45e6d19260k1 0 ya d4x0 d6x1)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp45e6d19260k5 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos ut ez tf y0 d0x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.floor ut ez tf y0 d0x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz ut ez tf y0 d0x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.floor ut ez tf y0 d0x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz ut ez tf y0 d0x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz ut ez tf y0 d0x0 d3x1 d3x2 d3x3
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp45e6d19260k0 1 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp45e6d19260k3 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp45e6d19260k1 1 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp45e6d19260k5 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos kwz y0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos uk ez kwz tf y0 d0x1 d1x1 d2x0 d2x2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av uk cm hg ie lf z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut cm ef gr her z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp45e6d19260k12 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp45e6d19260k12 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp45e6d19260k12 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos re ut ur ue hk hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp45e6d19260k12 3 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 6 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp45e6d19260k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 7 ζ h.q.hv.1 h.bi h.so h.cz h.pay.pos re ut ur ue hk hs xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 8 ζ h.q.hv.1 h.bi h.so h.cz h.pay.pos re ut ur ue hk hs xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 9 ζ h.q.hv.1 h.bi h.so h.cz h.pay.pos re ut ur ue cm hk hs xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp45e6d19260k4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp45e6d19260k4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases step53 k (83) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 13 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k9 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d4x0 d4x1
     ·rcases step53 r (91) with d2x0|d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lp45e6d19260k0 1 d1x1 d3x0)
       ·rcases step53 T (2) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz um hg high.eq wax0 wax1 wax2 d1x2 d2x0 d3x1 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x2 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp45e6d19260k8 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos um g0x0 wax0 wax1 wax2 d1x1 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp45e6d19260k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k10 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp45e6d19260k11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av lm la high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x169y0r1

section ProofsLocalPay71PriceProofF12863x223
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp0025fe2171r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp0025fe2171r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp0025fe2171r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp0025fe2171r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp0025fe2171r4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp0025fe2171r5:FQ.R:=.le (.v 1) (.k 85)
private noncomputable def lp0025fe2171r6:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lp0025fe2171r7:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp0025fe2171r8:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp0025fe2171r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp0025fe2171r10:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp0025fe2171r11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp0025fe2171r12:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp0025fe2171r13:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp0025fe2171r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp0025fe2171r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp0025fe2171r16:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp0025fe2171r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 512))
private noncomputable def lp0025fe2171r18:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lp0025fe2171r19:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 63))
private noncomputable def lp0025fe2171r20:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 512))
private noncomputable def lp0025fe2171r21:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp0025fe2171r22:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp0025fe2171r23:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp0025fe2171r24:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 64))
private noncomputable def lp0025fe2171r25:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp0025fe2171r26:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp0025fe2171r27:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def lp0025fe2171r28:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def lp0025fe2171r29:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp0025fe2171r30:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp0025fe2171r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp0025fe2171r32:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp0025fe2171r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp0025fe2171r34:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp0025fe2171r35:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp0025fe2171r36:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp0025fe2171r37:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp0025fe2171r38:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp0025fe2171r39:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp0025fe2171r40:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp0025fe2171r41:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp0025fe2171r42:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp0025fe2171r43:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp0025fe2171r44:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp0025fe2171r45:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp0025fe2171r46:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp0025fe2171r47:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp0025fe2171r48:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp0025fe2171r49:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp0025fe2171r50:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp0025fe2171r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp0025fe2171r52:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp0025fe2171r53:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp0025fe2171r54:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp0025fe2171r55:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp0025fe2171r56:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp0025fe2171r57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp0025fe2171r58:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp0025fe2171r59:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (13781938580) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-895016211) (.v 3))) (.mul (22850858073) (.sub (.v 4) (.v 5)))) (.mul (-21955825862) (.v 6))) (.mul (-895024211) (.sub (.v 7) (.v 5)))) (.mul (1454412008) (.v 8))) (.mul (1323620457) (.v 9))) (.mul (1970308850) (.v 10))) (.mul (100) (.v 11))) (.mul (1090883315) (.v 12))) (.mul (1695586444) (.v 13))) (.mul (111877847) (.v 14))) (.k 0)
private noncomputable def lp0025fe2171r60:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp0025fe2171r61:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp0025fe2171r62:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp0025fe2171r63:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp0025fe2171r64:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp0025fe2171r65:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp0025fe2171r66:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp0025fe2171r67:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp0025fe2171r68:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp0025fe2171r69:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp0025fe2171r70:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp0025fe2171r71:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp0025fe2171r72:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp0025fe2171r73:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp0025fe2171r74:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp0025fe2171r75:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp0025fe2171r76:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp0025fe2171r77:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp0025fe2171r78:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp0025fe2171r79:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp0025fe2171r80:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp0025fe2171r81:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 2)))
private noncomputable def lp0025fe2171r82:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0025fe2171r83:FQ.R:=.le (.mul (512) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0025fe2171r84:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp0025fe2171r85:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp0025fe2171r86:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp0025fe2171r87:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp0025fe2171r88:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp0025fe2171r89:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp0025fe2171r90:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp0025fe2171r91:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp0025fe2171r92:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp0025fe2171r93:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0025fe2171r94:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp0025fe2171r95:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp0025fe2171r96:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp0025fe2171r97:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp0025fe2171r98:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp0025fe2171r99:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp0025fe2171r100:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp0025fe2171r101:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp0025fe2171r102:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0025fe2171r103:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp0025fe2171r104:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp0025fe2171r105:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp0025fe2171r106:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp0025fe2171r107:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp0025fe2171r108:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp0025fe2171r109:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp0025fe2171r110:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp0025fe2171r111:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp0025fe2171r112:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp0025fe2171r113:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lp0025fe2171r114:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def lp0025fe2171r115:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp0025fe2171r116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp0025fe2171r117:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp0025fe2171r118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp0025fe2171r119:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp0025fe2171r120:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp0025fe2171r121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp0025fe2171r122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp0025fe2171r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp0025fe2171r124:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp0025fe2171r125:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp0025fe2171r126:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp0025fe2171r127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp0025fe2171r128:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp0025fe2171r129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp0025fe2171r130:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp0025fe2171r131:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp0025fe2171r132:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp0025fe2171r133:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp0025fe2171r134:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp0025fe2171r135:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp0025fe2171r136:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (13781938580) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-895016211) (.v 3))) (.mul (22850858073) (.sub (.v 4) (.v 5)))) (.mul (-21955825862) (.v 6))) (.mul (-895024211) (.sub (.v 7) (.v 5)))) (.mul (1454412008) (.v 8))) (.mul (5000) (.v 6))) (.mul (1323620457) (.v 9))) (.mul (1970308850) (.v 10))) (.mul (-12806621996) (.v 11))) (.mul (100) (.v 12))) (.mul (1090883315) (.v 13))) (.mul (1695586444) (.v 14))) (.mul (111877847) (.v 15))) (.k 0)
private noncomputable def lp0025fe2171r137:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp0025fe2171r138:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp0025fe2171r139:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp0025fe2171r140:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp0025fe2171r141:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp0025fe2171r142:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp0025fe2171r143:FQ.R:=.le (.mul (30) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r144:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp0025fe2171r145:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp0025fe2171r146:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp0025fe2171r147:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp0025fe2171r148:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0025fe2171r149:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp0025fe2171r150:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp0025fe2171r151:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp0025fe2171r152:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp0025fe2171r153:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp0025fe2171r154:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp0025fe2171r155:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def lp0025fe2171r156:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp0025fe2171r157:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp0025fe2171r158:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp0025fe2171r159:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp0025fe2171r160:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp0025fe2171r161:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp0025fe2171r162:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp0025fe2171r163:FQ.R:=.le (.mul (-15) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r164:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp0025fe2171r165:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp0025fe2171r166:FQ.R:=.le (.mul (-10) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r167:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp0025fe2171r168:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp0025fe2171r169:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp0025fe2171r170:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r171:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def lp0025fe2171r172:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp0025fe2171r173:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r174:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp0025fe2171r175:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp0025fe2171r176:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp0025fe2171r177:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp0025fe2171r178:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp0025fe2171r179:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp0025fe2171r180:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp0025fe2171r181:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp0025fe2171r182:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp0025fe2171r183:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp0025fe2171r184:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp0025fe2171r185:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp0025fe2171r186:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp0025fe2171r187:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp0025fe2171r188:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp0025fe2171r189:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp0025fe2171r190:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp0025fe2171r191:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp0025fe2171r192:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp0025fe2171r193:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r194:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp0025fe2171r195:FQ.R:=.le (.mul (-13) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r196:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp0025fe2171r197:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp0025fe2171r198:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r199:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0025fe2171r200:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp0025fe2171r201:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0025fe2171r202:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp0025fe2171r203:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp0025fe2171r204:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r205:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 174))
private noncomputable def lp0025fe2171r206:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp0025fe2171r207:FQ.R:=.le (.mul (4) (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp0025fe2171r208:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp0025fe2171r209:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp0025fe2171r210:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp0025fe2171r211:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp0025fe2171r212:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp0025fe2171r213:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp0025fe2171r214:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp0025fe2171r215:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp0025fe2171r216:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp0025fe2171r217:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp0025fe2171r218:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0025fe2171r219:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r220:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp0025fe2171r221:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0025fe2171r222:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp0025fe2171r223:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp0025fe2171r224:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 512))
private noncomputable def lp0025fe2171r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 512))
private noncomputable def lp0025fe2171r226:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0025fe2171r227:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 512))
private noncomputable def lp0025fe2171r228:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 512))
private noncomputable def lp0025fe2171r229:FQ.R:=.le (.mul (17) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0025fe2171r230:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp0025fe2171r231:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp0025fe2171r232:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp0025fe2171r233:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp0025fe2171r234:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp0025fe2171r235:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp0025fe2171r236:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 17))) (.v 15)
private noncomputable def lp0025fe2171r237:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp0025fe2171r238:FQ.R:=.le (.k 3) (.v 17)
@[reducible] private noncomputable def lp0025fe2171c0:List FQ.C:=[⟨[lp0025fe2171r0,lp0025fe2171r1],[1,1]⟩,⟨[lp0025fe2171r1,lp0025fe2171r0],[1,1]⟩,⟨[lp0025fe2171r2,lp0025fe2171r3],[1,1]⟩]
private theorem lp0025fe2171k0:FQ.allOk 1 lp0025fe2171c0=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c1:List FQ.C:=[⟨[lp0025fe2171r4,lp0025fe2171r5,lp0025fe2171r6],[1,1,1]⟩,⟨[lp0025fe2171r0,lp0025fe2171r7,lp0025fe2171r8],[1,2,1]⟩,⟨[lp0025fe2171r9,lp0025fe2171r10,lp0025fe2171r11],[2,1,1]⟩,⟨[lp0025fe2171r9,lp0025fe2171r12,lp0025fe2171r13],[1,1,1]⟩]
private theorem lp0025fe2171k1:FQ.allOk 2 lp0025fe2171c1=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c2:List FQ.C:=[⟨[lp0025fe2171r14,lp0025fe2171r15],[1,1]⟩]
private theorem lp0025fe2171k2:FQ.allOk 3 lp0025fe2171c2=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c3:List FQ.C:=[⟨[lp0025fe2171r9,lp0025fe2171r16,lp0025fe2171r17,lp0025fe2171r18,lp0025fe2171r19],[4,4,1,4,4]⟩,⟨[lp0025fe2171r20,lp0025fe2171r21,lp0025fe2171r22,lp0025fe2171r23,lp0025fe2171r24],[1,4,-4,4,4]⟩]
private theorem lp0025fe2171k3:FQ.allOk 5 lp0025fe2171c3=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c4:List FQ.C:=[⟨[lp0025fe2171r4,lp0025fe2171r25,lp0025fe2171r26,lp0025fe2171r27,lp0025fe2171r28],[4,4,4,1,4]⟩,⟨[lp0025fe2171r9,lp0025fe2171r29,lp0025fe2171r30,lp0025fe2171r31,lp0025fe2171r22,lp0025fe2171r32,lp0025fe2171r33],[10,12,-6,1,-6,2,10]⟩,⟨[lp0025fe2171r9,lp0025fe2171r16,lp0025fe2171r34,lp0025fe2171r35,lp0025fe2171r36,lp0025fe2171r37],[2,1,1,1,-3,1]⟩]
private theorem lp0025fe2171k4:FQ.allOk 6 lp0025fe2171c4=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c5:List FQ.C:=[⟨[lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r38,lp0025fe2171r39,lp0025fe2171r40,lp0025fe2171r41,lp0025fe2171r42,lp0025fe2171r43,lp0025fe2171r44],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp0025fe2171r4,lp0025fe2171r45,lp0025fe2171r46,lp0025fe2171r39,lp0025fe2171r47,lp0025fe2171r48,lp0025fe2171r49,lp0025fe2171r50,lp0025fe2171r51],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp0025fe2171r4,lp0025fe2171r45,lp0025fe2171r46,lp0025fe2171r39,lp0025fe2171r47,lp0025fe2171r48,lp0025fe2171r49,lp0025fe2171r50,lp0025fe2171r52],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp0025fe2171k5:FQ.allOk 8 lp0025fe2171c5=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c6:List FQ.C:=[⟨[lp0025fe2171r9,lp0025fe2171r16,lp0025fe2171r38,lp0025fe2171r39,lp0025fe2171r53,lp0025fe2171r54,lp0025fe2171r55,lp0025fe2171r56,lp0025fe2171r57,lp0025fe2171r58],[10,14,6,6,2,2,12,-6,1,10]⟩]
private theorem lp0025fe2171k6:FQ.allOk 9 lp0025fe2171c6=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c7:List FQ.C:=[⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r4,lp0025fe2171r46,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r65,lp0025fe2171r66,lp0025fe2171r67,lp0025fe2171r68,lp0025fe2171r69,lp0025fe2171r70],[1,1454412008,13781930580,13911654724,16000,16218064420,100,1323620457,1970308850,21955801862,21955817862,8000,895016211,1090883315,1695586444,111877847]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r73,lp0025fe2171r16,lp0025fe2171r74,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r77,lp0025fe2171r78,lp0025fe2171r79,lp0025fe2171r80,lp0025fe2171r81],[12,17452944096,13090599780,20347037328,165383038960,194616805040,32000,1200,15883445484,131735003172,98086871384,263470038344,1342534164,108091296972,261912964616,53784698415]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r74,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r77,lp0025fe2171r78,lp0025fe2171r79,lp0025fe2171r82,lp0025fe2171r80,lp0025fe2171r83],[12,17452944096,13090599780,20347037328,165383038960,194616805040,32000,1200,15883445484,131735003172,128000,1342534164,108091296972,263469910344,359999836000,12082779171]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r84,lp0025fe2171r78,lp0025fe2171r85,lp0025fe2171r86,lp0025fe2171r87,lp0025fe2171r88,lp0025fe2171r89],[4,5817648032,4363533260,6782345776,55127754320,64872257680,400,5294481828,7881235400,17928232805,447511388,131735019172,119999988000,43911683724,87823335448,87823303448]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r73,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r77,lp0025fe2171r78,lp0025fe2171r79,lp0025fe2171r90,lp0025fe2171r80,lp0025fe2171r81],[4,5817648032,4363533260,6782345776,55127690320,64872257680,400,5294481828,43911667724,32695613128,87823367448,447511388,36030432324,32000,87304374872,17928232805]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r77,lp0025fe2171r78,lp0025fe2171r79,lp0025fe2171r90,lp0025fe2171r82,lp0025fe2171r80,lp0025fe2171r83],[4,5817648032,4363533260,6782345776,55127690320,64872257680,400,5294481828,43911667724,64000,447511388,36030432324,32000,87823303448,119999988000,4027593057]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r91,lp0025fe2171r78,lp0025fe2171r92,lp0025fe2171r86,lp0025fe2171r88,lp0025fe2171r89,lp0025fe2171r93],[1,1454412008,1090883315,1695586444,13781930580,16218064420,100,1323620457,1970308850,8000,111877847,4027601057,25972379943,21955833862,4027593057,17928232805]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r74,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r77,lp0025fe2171r78,lp0025fe2171r80,lp0025fe2171r88,lp0025fe2171r82,lp0025fe2171r94],[3,4363236024,3272649945,5086759332,12082779171,29262980569,48654201260,8000,300,3970861371,12082811171,335633541,89999959000,54045648486,53784698415,5910926550]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r95,lp0025fe2171r96,lp0025fe2171r78,lp0025fe2171r80,lp0025fe2171r82,lp0025fe2171r85,lp0025fe2171r97],[1,1454412008,1090883315,1695586444,4027593057,9754329523,16218064420,100,1323620457,13987607105,4027609057,111877847,29999997000,17928232805,4027601057,1970308850]⟩]
private theorem lp0025fe2171k7:FQ.allOk 15 lp0025fe2171c7=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c8:List FQ.C:=[⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r100,lp0025fe2171r101,lp0025fe2171r65,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r104],[4,5817648032,4363533260,6782345776,97757600148,349441523898,111455421934,20823918904,64872257680,400,3324172978,13175717228,14296547632,158108638736,21428815753,447511388,1970308850]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r101,lp0025fe2171r65,lp0025fe2171r66,lp0025fe2171r105,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r106,lp0025fe2171r104],[12,17452944096,13090599780,20347037328,282612751640,1058871144126,414146417274,194616773040,1200,4910362164,94814827176,405092337168,74506865256,77583139171,1342534164,3324172978,5910926550]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r106,lp0025fe2171r79,lp0025fe2171r108],[4,5817648032,4363533260,6782345776,68418453768,109419274700,34878517168,64872257680,400,79417259420,43911667724,78999167068,39198071197,447511388,1764827276,36030432324,105889668560]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r65,lp0025fe2171r109,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r110,lp0025fe2171r111],[4,5817648032,4363533260,6782345776,5813442404,69292632638,64872257680,400,9033150556,39708581710,34878517168,158834486840,21549790437,447511388,1151915156,2647240914,26472409140]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r112,lp0025fe2171r113],[4,5817648032,4363533260,6782345776,320780551468,280197790888,64872257680,400,26472409140,43911667724,135473623488,158834486840,21549790437,447511388,36030432324,2647240914,18066301112]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r100,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r109,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r112,lp0025fe2171r114],[4,5817648032,4363533260,6782345776,100595138320,33121908248,64872257680,400,4412068190,43911667724,161946032628,79417259420,8313585867,447511388,36030432324,441206819,61350926308]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r65,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r115,lp0025fe2171r116],[4,5817648032,4363533260,6782345776,5813362404,109001198348,52944866280,64872257680,400,52944834280,35505591696,8406076028,21549790437,447511388,27624356296,1323621257,1323619657]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r75,lp0025fe2171r105,lp0025fe2171r109,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r117,lp0025fe2171r118],[4,5817648032,4363533260,6782345776,44538742252,25133828572,145133816572,64872257680,400,43911667724,9660193084,69757066336,21549790437,447511388,36030432324,34878517168,2647240914]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r65,lp0025fe2171r109,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r119],[4,5817648032,4363533260,6782345776,35296577520,85230669824,135473623488,64872257680,400,17648272760,9033150556,34878517168,52944850280,21549790437,447511388,1151915156,441206819]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r65,lp0025fe2171r109,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r120],[8,11635296064,8727066520,13564691552,70593155040,170461339648,270947246976,129744515360,800,17648272760,18066301112,69757034336,141186246080,43099580874,895022776,2303830312,441206819]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r65,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r121,lp0025fe2171r122],[8,11635296064,8727066520,13564691552,139389873157,85230701824,129744515360,800,132362061700,50352152656,191530003556,37471182792,43099580874,895022776,34589681856,3970862171,1323619657]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r121,lp0025fe2171r123],[260,378147122080,283629661900,440852475440,3434739417920,7915010041680,3157879100960,4216696749200,26000,2611482079140,2854258402060,1659864298120,1400736378405,29088240220,2341978101060,44538774252,127531885158]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r75,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r121,lp0025fe2171r124],[4,5817648032,4363533260,6782345776,37920671967,94890926908,109001214348,61350926308,64872257680,400,43911667724,52944850280,21549790437,447511388,36030432324,1323620457,1323620457]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r125],[4,5817648032,4363533260,6782345776,53362910632,121363336048,135473623488,34878517168,64872257680,400,17648272760,43911667724,52944850280,21549790437,447511388,36030432324,441206819]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r126],[8,11635296064,8727066520,13564691552,142022366784,313319763136,270947246976,69757034336,129744515360,800,17648272760,87823335448,141186246080,43099580874,895022776,72060864648,441206819]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r66,lp0025fe2171r105,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r117,lp0025fe2171r127],[4,5817648032,4363533260,6782345776,164647961244,140303784030,64872257680,400,43911667724,4830032542,69757066336,9660193084,21549790437,447511388,36030432324,34878517168,2647240914]⟩]
private theorem lp0025fe2171k8:FQ.allOk 16 lp0025fe2171c8=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c9:List FQ.C:=[⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r128,lp0025fe2171r122],[20,29088240160,21817666300,33911728880,903833589250,362176640500,324361288400,2000,448522315160,219558338620,632202364660,252183400840,107748952185,2237556940,180152161620,4516575278,8719629292]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r129,lp0025fe2171r123],[40,58176480320,43635332600,67823457760,100164004180,1132042363620,571479042940,648722576800,4000,487417962660,439116677240,84060760280,215497904370,4475113880,360304323240,11134693563,15337715577]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r75,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r128,lp0025fe2171r124],[44,63994128352,47998865860,74605803536,926721267582,1679138015348,1410792630948,383663688848,713594834480,4400,483028344964,794172626200,237047694807,4922625268,396334755564,7941722742,21177927312]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r109,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r125],[4,5817648032,4363533260,6782345776,418060352,15473635488,135473623488,34878517168,64872257680,400,17648272760,43911667724,52944850280,21549790437,447511388,36030432324,441206819]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r107,lp0025fe2171r75,lp0025fe2171r76,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r130,lp0025fe2171r122],[20,29088240160,21817666300,33911728880,1039330847590,588005404400,324361288400,2000,403356562380,219558338620,677368117440,342514906400,107748952185,2237556940,180152161620,4516575278,8719629292]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r98,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r53,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r75,lp0025fe2171r66,lp0025fe2171r102,lp0025fe2171r103,lp0025fe2171r79,lp0025fe2171r130,lp0025fe2171r124],[20,29088240160,21817666300,33911728880,441091246665,871540771640,677368117440,174392585840,324361288400,2000,219558338620,397086297100,107748952185,2237556940,180152161620,3970861371,9265343199]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r96,lp0025fe2171r84,lp0025fe2171r78,lp0025fe2171r80,lp0025fe2171r104,lp0025fe2171r131,lp0025fe2171r132,lp0025fe2171r82,lp0025fe2171r133,lp0025fe2171r134],[1,1454412008,1090883315,1695586444,17752783951,16218064420,100,59562936565,647627307,111877847,29999997000,1323620457,50843307273,6618102285,15337723577,3324172978,19854298855]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r73,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r96,lp0025fe2171r76,lp0025fe2171r84,lp0025fe2171r78,lp0025fe2171r80,lp0025fe2171r104,lp0025fe2171r131,lp0025fe2171r132,lp0025fe2171r135],[4,5817648032,4363533260,6782345776,61038616870,64872257680,400,3324172978,166635721448,16933142328,17928232805,447511388,103066845672,1970308850,98515474500,9851544250,48417158448]⟩,⟨[lp0025fe2171r59,lp0025fe2171r60,lp0025fe2171r71,lp0025fe2171r72,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r61,lp0025fe2171r62,lp0025fe2171r95,lp0025fe2171r77,lp0025fe2171r78,lp0025fe2171r80,lp0025fe2171r104,lp0025fe2171r132,lp0025fe2171r82,lp0025fe2171r90],[2,2908824016,2181766630,3391172888,3129413989,27389894446,32436128840,200,1662086489,34060123474,47461395114,223755694,59999994000,985154425,4925772125,35856465610,59109281500]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r4,lp0025fe2171r53,lp0025fe2171r137,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r138,lp0025fe2171r75,lp0025fe2171r139,lp0025fe2171r140,lp0025fe2171r141,lp0025fe2171r142,lp0025fe2171r143,lp0025fe2171r80,lp0025fe2171r79],[3,4363236024,41345791740,43000,4000,48654193260,300,3970861371,65867462586,32933750793,2685064633,38419865988,3272649945,5086759332,335633541,89999991000,27022824243]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r53,lp0025fe2171r137,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r138,lp0025fe2171r144,lp0025fe2171r139,lp0025fe2171r140,lp0025fe2171r141,lp0025fe2171r142,lp0025fe2171r143,lp0025fe2171r80,lp0025fe2171r145,lp0025fe2171r88],[3,4363236024,43000,4000,48654193260,300,3970861371,24521670846,41345791740,2685064633,38419865988,3272649945,5086759332,335633541,89999991000,5910926550,24521709846]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r146,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r140,lp0025fe2171r141,lp0025fe2171r142,lp0025fe2171r143,lp0025fe2171r86,lp0025fe2171r88,lp0025fe2171r148],[3,4363236024,41345838740,48654193260,300,3970861371,5910926550,47000,2685048633,8000,38419865988,3272649945,5086759332,335633541,89999912000,65867501586,65867509586]⟩]
private theorem lp0025fe2171k9:FQ.allOk 16 lp0025fe2171c9=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c10:List FQ.C:=[⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r151,lp0025fe2171r95,lp0025fe2171r75,lp0025fe2171r152,lp0025fe2171r96,lp0025fe2171r153,lp0025fe2171r154,lp0025fe2171r155,lp0025fe2171r156],[4,4363533260,6782345776,83795682391,73799667408,189772054351,64872257680,400,1266880771,4027601057,11646816793,7881235400,4027601057,48331244684,5817648032,98017022488,447511388,71712931220]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r74,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r153,lp0025fe2171r154,lp0025fe2171r84,lp0025fe2171r155,lp0025fe2171r158],[20,21817666300,33911728880,439116417240,12168573256,14763696136,412184687848,87823399448,2000,26472409140,39406177000,307002349384,248706342208,29088240160,299895876928,23773654439,2237556940,263470038344]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r151,lp0025fe2171r75,lp0025fe2171r159,lp0025fe2171r152,lp0025fe2171r153,lp0025fe2171r146,lp0025fe2171r160,lp0025fe2171r161,lp0025fe2171r162,lp0025fe2171r163],[8,8727066520,13564691552,191170903663,180178285225,129744515360,800,9693947445,895016211,15762470800,141436680663,895016211,11635296064,97668279126,90817679904,81248926148,10740258532,895022776]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r159,lp0025fe2171r154,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r69,lp0025fe2171r164,lp0025fe2171r165,lp0025fe2171r166,lp0025fe2171r167],[3,4363236024,65867462586,11432592668,35954310514,48654193260,300,3970861371,5910926550,54045648486,93315153184,2685048633,8000,3272649945,5086759332,32933754793,335633541,32933754793]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r159,lp0025fe2171r154,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r168,lp0025fe2171r169,lp0025fe2171r70,lp0025fe2171r170,lp0025fe2171r167],[3,4363236024,65867462586,11432592668,35954310514,48654193260,300,3970861371,5910926550,54045648486,93315153184,2685048633,8000,32933754793,3272649945,5086759332,335633541,32933754793]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r159,lp0025fe2171r154,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r171,lp0025fe2171r169,lp0025fe2171r172,lp0025fe2171r173,lp0025fe2171r167],[3,4363236024,65867462586,11432592668,35954310514,48654193260,300,3970861371,5910926550,54045648486,93315153184,2685048633,8000,32933754793,3272649945,5086759332,335633541,32933754793]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r96,lp0025fe2171r174,lp0025fe2171r139,lp0025fe2171r140,lp0025fe2171r141,lp0025fe2171r142,lp0025fe2171r143,lp0025fe2171r80,lp0025fe2171r175,lp0025fe2171r131,lp0025fe2171r176],[2,2908824016,38985869599,8466571164,32436128840,200,1662086489,59109281500,24208579224,21493136922,25613243992,2181766630,3391172888,223755694,51533422836,985154425,73466316474,4925772125]⟩,⟨[lp0025fe2171r136,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r159,lp0025fe2171r153,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r177,lp0025fe2171r178,lp0025fe2171r179,lp0025fe2171r180,lp0025fe2171r167,lp0025fe2171r181],[3,65867462586,11432592668,35954310514,48654193260,300,3970861371,5910926550,54045648486,4363236024,2685048633,8000,3272649945,5086759332,6093677964,335633541,32933754793,22896177811]⟩,⟨[lp0025fe2171r136,lp0025fe2171r4,lp0025fe2171r53,lp0025fe2171r137,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r138,lp0025fe2171r75,lp0025fe2171r139,lp0025fe2171r178,lp0025fe2171r179,lp0025fe2171r180,lp0025fe2171r182,lp0025fe2171r183,lp0025fe2171r184,lp0025fe2171r80,lp0025fe2171r79],[3,41345791740,43000,4000,48654193260,300,3970861371,65867462586,32933750793,2685064633,5086759332,6093677964,335633541,3272649945,6764927037,-4363236024,89999991000,27022824243]⟩,⟨[lp0025fe2171r136,lp0025fe2171r53,lp0025fe2171r137,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r138,lp0025fe2171r144,lp0025fe2171r139,lp0025fe2171r178,lp0025fe2171r179,lp0025fe2171r180,lp0025fe2171r182,lp0025fe2171r183,lp0025fe2171r184,lp0025fe2171r80,lp0025fe2171r145,lp0025fe2171r88],[3,43000,4000,48654193260,300,3970861371,24521670846,41345791740,2685064633,5086759332,6093677964,335633541,3272649945,6764927037,-4363236024,89999991000,5910926550,24521709846]⟩,⟨[lp0025fe2171r136,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r146,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r178,lp0025fe2171r179,lp0025fe2171r180,lp0025fe2171r182,lp0025fe2171r183,lp0025fe2171r184,lp0025fe2171r86,lp0025fe2171r88,lp0025fe2171r148],[3,41345838740,48654193260,300,3970861371,5910926550,47000,2685048633,8000,5086759332,6093677964,335633541,3272649945,6764927037,-4363236024,89999912000,65867501586,65867509586]⟩,⟨[lp0025fe2171r136,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r159,lp0025fe2171r144,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r185,lp0025fe2171r178,lp0025fe2171r180,lp0025fe2171r182,lp0025fe2171r183,lp0025fe2171r186,lp0025fe2171r187],[3,33940559700,9418888854,48654193260,300,3970861371,5910926550,22118745600,31926902886,2685048633,8000,33940606700,5086759332,335633541,3272649945,6764927037,-4639265956,1454412008]⟩,⟨[lp0025fe2171r136,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r75,lp0025fe2171r159,lp0025fe2171r144,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r185,lp0025fe2171r178,lp0025fe2171r180,lp0025fe2171r182,lp0025fe2171r183,lp0025fe2171r188,lp0025fe2171r189],[3,33940559700,9418888854,48654193260,300,3970861371,5910926550,22118745600,31926902886,2685048633,8000,33940606700,5086759332,335633541,3272649945,6764927037,1730441940,4363236024]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r154,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r192,lp0025fe2171r69,lp0025fe2171r193],[20,29088240160,33911728880,351293017792,75654826192,2595122880,500008087296,2000,26472409140,39406177000,80037870808,173051516016,270807636768,87823399448,-263470038344,48386780779,21817666300,2237556940]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r154,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r194,lp0025fe2171r195],[20,29088240160,21817666300,33911728880,351293017792,75654826192,2595122880,500008087296,2000,26472409140,39406177000,80037870808,173051516016,270807636768,87823399448,-263470038344,48386780779,2237556940]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r154,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r196,lp0025fe2171r69,lp0025fe2171r164,lp0025fe2171r170],[20,29088240160,351293017792,75654826192,2595122880,500008087296,2000,26472409140,39406177000,80037870808,173051516016,270807636768,87823399448,-263470038344,48386780779,21817666300,33911728880,2237556940]⟩]
private theorem lp0025fe2171k10:FQ.allOk 17 lp0025fe2171c10=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c11:List FQ.C:=[⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r4,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r197,lp0025fe2171r70,lp0025fe2171r198,lp0025fe2171r199,lp0025fe2171r80,lp0025fe2171r88],[4,5817648032,4363533260,55127638320,26000,64872315680,400,5294481828,7881235400,29000,-55000,51226377984,895030711,6782345776,447511388,87823254448,119999872000,87823335448]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r74,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r95,lp0025fe2171r154,lp0025fe2171r191,lp0025fe2171r197,lp0025fe2171r70,lp0025fe2171r198,lp0025fe2171r80,lp0025fe2171r145,lp0025fe2171r176],[20,29088240160,21817666300,439116417240,12168573256,412184687848,87823399448,2000,26472409140,439116677240,270807636768,-263470038344,48386780779,33911728880,2237556940,248706342208,39406177000,263470038344]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r63,lp0025fe2171r151,lp0025fe2171r146,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r197,lp0025fe2171r70,lp0025fe2171r198,lp0025fe2171r86,lp0025fe2171r200,lp0025fe2171r88,lp0025fe2171r201],[4,5817648032,4363533260,2183052040,64872257680,400,7881235400,5294481828,111184234388,63533813936,178294115856,-9693947445,6782345776,447511388,8815753612,58239332108,87823335448,193713036008]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r151,lp0025fe2171r152,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r175,lp0025fe2171r205,lp0025fe2171r80],[12,17452944096,20347037328,28240275536,194616773040,1200,2746237572,63302726040,76981716952,272019290164,821187421584,707977146464,-134179505631,13090599780,1342534164,13137207912,28905125448,191475245472]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r151,lp0025fe2171r152,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r140,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r207],[12,17452944096,20347037328,194520579896,636168852984,573782408016,194616773040,1200,15883445484,72060864648,53065824964,103020055728,87581386080,147456275552,-29081842335,13090599780,1342534164,23643706200]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r79,lp0025fe2171r208,lp0025fe2171r209,lp0025fe2171r210,lp0025fe2171r211],[60,87264720480,101735186640,13708226454528,13751759505568,973083865200,6000,658675015860,6586751598600,13941900516960,-2621275300275,65452998900,6712670820,540456484860,2195584286200,1756466768960,263470054344,447522881268]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r154,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r79,lp0025fe2171r209,lp0025fe2171r212,lp0025fe2171r80],[12,17452944096,20347037328,118613659256,165383166960,194616773040,1200,131735003172,21967142944,10263535936,-67296231576,2685048633,13090599780,1342534164,108091296972,67296327576,15883445484,292703636424]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r63,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r140,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r210,lp0025fe2171r86,lp0025fe2171r200,lp0025fe2171r88],[12,17452944096,20347037328,263469850344,361882128212,194616773040,1200,23643706200,123955969672,193713036008,401591403296,-76732178787,13090599780,1342534164,7941722742,-776734308244,44538742252,263470006344]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r213,lp0025fe2171r140,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r79,lp0025fe2171r214,lp0025fe2171r215,lp0025fe2171r80],[12,17452944096,20347037328,987396868628,194616773040,1200,131735003172,94975390420,205508943840,54198903336,401591403296,-76732178787,13090599780,1342534164,108091296972,203210435232,7941722742,722044854072]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r79,lp0025fe2171r216,lp0025fe2171r217],[12,17452944096,20347037328,891029828832,413572705436,194616773040,1200,131735003172,837457087396,360953566876,1057642376544,825149949536,-156149406207,13090599780,1342534164,108091296972,104635551504,15883445484]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r203,lp0025fe2171r69,lp0025fe2171r204,lp0025fe2171r79,lp0025fe2171r216,lp0025fe2171r217],[12,17452944096,20347037328,413572705436,891029828832,194616773040,1200,131735003172,1251029792832,360953566876,1057642376544,825149949536,-156149406207,13090599780,1342534164,108091296972,104635551504,15883445484]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r151,lp0025fe2171r152,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r218,lp0025fe2171r219,lp0025fe2171r220],[108,157076496864,117815398020,183123335952,1151656861304,3175558753436,5664554587404,244372764760,1751550957360,10800,131129156256,751003842032,1029333370036,2282861925072,1831505545568,356311405815,12082807476,11821853100]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r140,lp0025fe2171r218,lp0025fe2171r219,lp0025fe2171r79,lp0025fe2171r209,lp0025fe2171r210],[12,17452944096,13090599780,20347037328,174392365840,687656823740,406420870464,194616773040,1200,131735003172,123955969672,149174293756,401591403296,76732178787,1342534164,108091296972,44538742252,7941722742]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r213,lp0025fe2171r140,lp0025fe2171r218,lp0025fe2171r219,lp0025fe2171r79,lp0025fe2171r215],[12,17452944096,13090599780,20347037328,784186433396,194616773040,1200,131735003172,406420870464,38768616232,36888621276,28103387094,82302290430,401591403296,76732178787,1342534164,108091296972,7941722742]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r218,lp0025fe2171r219,lp0025fe2171r79,lp0025fe2171r216,lp0025fe2171r217],[12,17452944096,13090599780,20347037328,891029828832,413572705436,194616773040,1200,131735003172,837457087396,360953566876,1057642376544,825149949536,156149406207,1342534164,108091296972,104635551504,15883445484]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r140,lp0025fe2171r218,lp0025fe2171r219,lp0025fe2171r79,lp0025fe2171r216,lp0025fe2171r217],[12,17452944096,13090599780,20347037328,413572705436,891029828832,194616773040,1200,131735003172,1251029792832,360953566876,1057642376544,825149949536,156149406207,1342534164,108091296972,104635551504,15883445484]⟩]
private theorem lp0025fe2171k11:FQ.allOk 17 lp0025fe2171c11=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c12:List FQ.C:=[⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r151,lp0025fe2171r75,lp0025fe2171r152,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r140,lp0025fe2171r163,lp0025fe2171r221],[12,17452944096,13090599780,20347037328,194520579896,636168852984,573782408016,194616773040,1200,15883445484,23643706200,72060864648,53065824964,103020055728,87581386080,147456275552,1342534164,29081842335]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r222,lp0025fe2171r184,lp0025fe2171r223,lp0025fe2171r224],[20,21817666300,33911728880,351293017792,75654826192,2595122880,500008087296,2000,26472409140,39406177000,80037870808,173051516016,87823399448,-263470038344,-299895876928,-29088240160,2237556940,48386780779]⟩,⟨[lp0025fe2171r136,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r222,lp0025fe2171r184,lp0025fe2171r223,lp0025fe2171r225,lp0025fe2171r69],[20,33911728880,351293017792,75654826192,2595122880,500008087296,2000,26472409140,39406177000,80037870808,173051516016,87823399448,-263470038344,-299895876928,-29088240160,2237556940,48386780779,21817666300]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r151,lp0025fe2171r152,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r222,lp0025fe2171r184,lp0025fe2171r223,lp0025fe2171r226,lp0025fe2171r175],[12,13090599780,20347037328,72361431196,263780480334,362959361066,194616773040,1200,9972518934,68120246948,151581267464,426150707128,48175209080,382202864256,-17452944096,1342534164,76369254735,5910926550]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r222,lp0025fe2171r184,lp0025fe2171r223,lp0025fe2171r226,lp0025fe2171r79,lp0025fe2171r209,lp0025fe2171r210],[12,13090599780,20347037328,174392365840,687656823740,406420870464,194616773040,1200,131735003172,123955969672,149174293756,384138459200,-17452944096,1342534164,76732178787,108091296972,44538742252,7941722742]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r213,lp0025fe2171r222,lp0025fe2171r184,lp0025fe2171r223,lp0025fe2171r226,lp0025fe2171r79,lp0025fe2171r215],[12,13090599780,20347037328,784186433396,194616773040,1200,131735003172,406420870464,38768616232,36888621276,28103387094,82302290430,384138459200,-17452944096,1342534164,76732178787,108091296972,7941722742]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r222,lp0025fe2171r184,lp0025fe2171r223,lp0025fe2171r226,lp0025fe2171r79,lp0025fe2171r216,lp0025fe2171r217],[12,13090599780,20347037328,891029828832,413572705436,194616773040,1200,131735003172,837457087396,360953566876,1057642376544,807697005440,-17452944096,1342534164,156149406207,108091296972,104635551504,15883445484]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r75,lp0025fe2171r146,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r222,lp0025fe2171r184,lp0025fe2171r223,lp0025fe2171r226,lp0025fe2171r79,lp0025fe2171r216,lp0025fe2171r217],[12,13090599780,20347037328,413572705436,891029828832,194616773040,1200,131735003172,1251029792832,360953566876,1057642376544,807697005440,-17452944096,1342534164,156149406207,108091296972,104635551504,15883445484]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r186,lp0025fe2171r187,lp0025fe2171r223,lp0025fe2171r227],[60,65452998900,101735186640,1053879053376,226964478576,7785368640,1500024261888,6000,79417227420,118218531000,240113612424,519154548048,263470198344,-790410115032,-870599390624,29088240160,6712670820,145160342337]⟩,⟨[lp0025fe2171r136,lp0025fe2171r73,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r202,lp0025fe2171r190,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r186,lp0025fe2171r187,lp0025fe2171r223,lp0025fe2171r228,lp0025fe2171r69,lp0025fe2171r164],[84,1610571312720,1826119518624,8400,111184118388,165505943400,237350139720,693880061376,1816586016,231901053672,-920331357000,224628867984,-853619882848,40723536224,9397739148,134745867267,91634198460,142429261296]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r46,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r151,lp0025fe2171r75,lp0025fe2171r152,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r186,lp0025fe2171r187,lp0025fe2171r223,lp0025fe2171r229],[12,13090599780,20347037328,194520579896,636168852984,573782408016,194616773040,1200,15883445484,23643706200,72060864648,53065824964,103020055728,87581386080,135820979488,5817648032,1342534164,29081842335]⟩,⟨[lp0025fe2171r136,lp0025fe2171r149,lp0025fe2171r150,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r151,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r202,lp0025fe2171r191,lp0025fe2171r206,lp0025fe2171r188,lp0025fe2171r189,lp0025fe2171r223],[168,183268396920,284858522592,3451582603768,159680305650,2724634822560,16800,203572896345,331011886800,18795340431,410259112248,1366279733688,218199960617,-692884511406,918429940578,107056369952,244341217344,18795478296]⟩]
private theorem lp0025fe2171k12:FQ.allOk 17 lp0025fe2171c12=true:=by decide +kernel
@[reducible] private noncomputable def lp0025fe2171c13:List FQ.C:=[⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r154,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r69,lp0025fe2171r164,lp0025fe2171r230,lp0025fe2171r166,lp0025fe2171r231],[10,14544120080,219558208620,6084286628,7381848068,162180644200,1000,13236204570,19703088500,153501174692,124353171104,135403818384,8950162110,43911699724,10908833150,16955864440,32933754793,1118778470,32933754793]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r154,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r232,lp0025fe2171r169,lp0025fe2171r70,lp0025fe2171r170,lp0025fe2171r231],[10,14544120080,219558208620,6084286628,7381848068,162180644200,1000,13236204570,19703088500,153501174692,124353171104,135403818384,8950162110,43911699724,32933754793,10908833150,16955864440,1118778470,32933754793]⟩,⟨[lp0025fe2171r136,lp0025fe2171r60,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r154,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r233,lp0025fe2171r169,lp0025fe2171r172,lp0025fe2171r173,lp0025fe2171r231],[10,14544120080,219558208620,6084286628,7381848068,162180644200,1000,13236204570,19703088500,153501174692,124353171104,135403818384,8950162110,43911699724,32933754793,10908833150,16955864440,1118778470,32933754793]⟩,⟨[lp0025fe2171r136,lp0025fe2171r73,lp0025fe2171r4,lp0025fe2171r157,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r63,lp0025fe2171r64,lp0025fe2171r152,lp0025fe2171r153,lp0025fe2171r139,lp0025fe2171r147,lp0025fe2171r164,lp0025fe2171r234,lp0025fe2171r235,lp0025fe2171r179,lp0025fe2171r236,lp0025fe2171r231],[10,219558208620,6084286628,7381848068,162180644200,1000,13236204570,19703088500,153501174692,124353171104,14544120080,8950162110,43911699724,524835147,10908833150,16431029293,149947938464,1118778470,32933754793]⟩,⟨[lp0025fe2171r136,lp0025fe2171r73,lp0025fe2171r99,lp0025fe2171r16,lp0025fe2171r68,lp0025fe2171r62,lp0025fe2171r96,lp0025fe2171r174,lp0025fe2171r139,lp0025fe2171r178,lp0025fe2171r179,lp0025fe2171r180,lp0025fe2171r182,lp0025fe2171r183,lp0025fe2171r184,lp0025fe2171r80,lp0025fe2171r237,lp0025fe2171r131,lp0025fe2171r238],[2,38985869599,8466571164,32436128840,200,1662086489,59109281500,24208579224,21493136922,3391172888,4062451976,223755694,2181766630,4509951358,-2908824016,51533422836,985154425,73466316474,4925772125]⟩]
private theorem lp0025fe2171k13:FQ.allOk 18 lp0025fe2171c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x223:Rules53 .f 512 ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp0025fe2171k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp0025fe2171k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp0025fe2171k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz av ezr erz az t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0025fe2171k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0025fe2171k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ez ezr hz.hw t0 y0 d1x0 d1x3 d2x0
     ·rcases step53 r (85) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d4x0
       ·exact False.elim (FQ.f2 lp0025fe2171k1 0 h.q.he.1 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut ez hz.hw t0 y0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut az hz.hw t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0025fe2171k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0025fe2171k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ez erz az t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0025fe2171k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0025fe2171k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0025fe2171k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0025fe2171k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp0025fe2171k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut ez kwz y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut kwz y0 d0x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d3x3 d3x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lp0025fe2171k3 0 h.q.he.2 h.q.hv.1 tf d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.pay.pos ut ez kwz y0 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp0025fe2171k3 1 tf d1x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz y0 d1x1 d3x0 d3x5 ve d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp0025fe2171k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp0025fe2171k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp0025fe2171k1 1 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x1 d2x0 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp0025fe2171k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz uk tf y0 d0x1 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.pay.pos uk ez tf y0 d0x1 d1x1 d2x0 d2x2 d5x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp0025fe2171k1 2 um d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0025fe2171k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.floor um ut av uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.floor ut uv av cm ie gr her hw z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0025fe2171k13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos ut uv hg hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0025fe2171k13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos ut uv hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0025fe2171k13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos ut uv hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 9 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.b0 h.cz h.pay.pos re ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 10 ζ h.q.hc h.q.hr h.q.hs h.b0 h.cz h.pay.pos re ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0 d2x2
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp0025fe2171k1 3 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0025fe2171k9 11 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie hk hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0025fe2171k13 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av cm hk hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 7 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos ut uv cm hk hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp0025fe2171k0 2 g0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 8 ζ h.q.hi h.q.hr h.q.hs h.b0 h.cz h.pay.pos re ut hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 9 ζ h.q.hr h.q.hs h.b0 h.cz h.pay.pos re ue hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0025fe2171k13 4 ζ h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos uk ur hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x1 d5x0 d5x2
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp0025fe2171k1 3 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 10 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie hk hs xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 11 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uv ue hk hs rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 12 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uv ue hk hs rv xmu y d1x0 d1x1 d2x0 d2x1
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
   ·exact False.elim (FQ.f8 lp0025fe2171k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp0025fe2171k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k10 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (178) with d0x0|d0x0
    ·exact False.elim (FQ.f9 lp0025fe2171k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 0 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp0025fe2171k4 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp0025fe2171k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.modT (by decide) (174) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 3 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0
       ·exact False.elim (FQ.f1 lp0025fe2171k0 0 d0x0 d3x4)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0
    ·rcases step53 p (1653) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 h.cz ut hg lm high.eq wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 8 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp0025fe2171k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 2 ζ h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp0025fe2171k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 g0x1 y d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 5 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 6 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 9 ζ h.q.he.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp0025fe2171k12 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.pay.floor un av lm high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x223

section ProofsLocalPay72PriceProofF12863x117
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp313702bab0r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp313702bab0r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp313702bab0r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp313702bab0r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp313702bab0r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp313702bab0r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp313702bab0r6:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp313702bab0r7:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp313702bab0r8:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp313702bab0r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp313702bab0r10:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp313702bab0r11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp313702bab0r12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp313702bab0r13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp313702bab0r14:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp313702bab0r15:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp313702bab0r16:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp313702bab0r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lp313702bab0r18:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lp313702bab0r19:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp313702bab0r20:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp313702bab0r21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lp313702bab0r22:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp313702bab0r23:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp313702bab0r24:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lp313702bab0r25:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp313702bab0r26:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp313702bab0r27:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp313702bab0r28:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (5) (.k 256))
private noncomputable def lp313702bab0r29:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 5)
private noncomputable def lp313702bab0r30:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def lp313702bab0r31:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp313702bab0r32:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp313702bab0r33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp313702bab0r34:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp313702bab0r35:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp313702bab0r36:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp313702bab0r37:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp313702bab0r38:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp313702bab0r39:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp313702bab0r40:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def lp313702bab0r41:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp313702bab0r42:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lp313702bab0r43:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp313702bab0r44:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp313702bab0r45:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp313702bab0r46:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp313702bab0r47:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp313702bab0r48:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp313702bab0r49:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp313702bab0r50:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp313702bab0r51:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp313702bab0r52:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp313702bab0r53:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp313702bab0r54:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp313702bab0r55:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp313702bab0r56:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp313702bab0r57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp313702bab0r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp313702bab0r59:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp313702bab0r60:FQ.R:=.le (.v 7) (.k 178)
private noncomputable def lp313702bab0r61:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp313702bab0r62:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp313702bab0r63:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lp313702bab0r64:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lp313702bab0r65:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lp313702bab0r66:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp313702bab0r67:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lp313702bab0r68:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp313702bab0r69:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp313702bab0r70:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lp313702bab0r71:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp313702bab0r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lp313702bab0r73:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lp313702bab0r74:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp313702bab0r75:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp313702bab0r76:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp313702bab0r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lp313702bab0r78:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lp313702bab0r79:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp313702bab0r80:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp313702bab0r81:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp313702bab0r82:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp313702bab0r83:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lp313702bab0r84:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp313702bab0r85:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp313702bab0r86:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp313702bab0r87:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp313702bab0r88:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def lp313702bab0r89:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def lp313702bab0r90:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 8)) (.v 6)) (.v 9))
private noncomputable def lp313702bab0r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 9)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp313702bab0r92:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp313702bab0r93:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def lp313702bab0r94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1000003000) (.sub (.v 0) (.v 1))) (.mul (979067899) (.v 1))) (.mul (-939808584) (.v 2))) (.mul (216165589) (.v 3))) (.mul (551470788) (.sub (.v 4) (.v 5)))) (.mul (-767620377) (.v 6))) (.mul (-65547698) (.sub (.v 7) (.v 5)))) (.mul (142798091) (.v 8))) (.mul (13957234) (.v 9))) (.mul (45806162) (.v 10))) (.mul (100) (.v 11))) (.mul (29000696) (.v 12))) (.mul (9368458) (.v 13))) (.mul (8193462) (.v 14))) (.k 0)
private noncomputable def lp313702bab0r95:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp313702bab0r96:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp313702bab0r97:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp313702bab0r98:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp313702bab0r99:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp313702bab0r100:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp313702bab0r101:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp313702bab0r102:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp313702bab0r103:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp313702bab0r104:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp313702bab0r105:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp313702bab0r106:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp313702bab0r107:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp313702bab0r108:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp313702bab0r109:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp313702bab0r110:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lp313702bab0r111:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp313702bab0r112:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp313702bab0r113:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp313702bab0r114:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp313702bab0r115:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp313702bab0r116:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp313702bab0r117:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp313702bab0r118:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 2)))
private noncomputable def lp313702bab0r119:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp313702bab0r120:FQ.R:=.le (.mul (256) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp313702bab0r121:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp313702bab0r122:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp313702bab0r123:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp313702bab0r124:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp313702bab0r125:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp313702bab0r126:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp313702bab0r127:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp313702bab0r128:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp313702bab0r129:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lp313702bab0r130:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp313702bab0r131:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp313702bab0r132:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp313702bab0r133:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp313702bab0r134:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp313702bab0r135:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp313702bab0r136:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp313702bab0r137:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp313702bab0r138:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp313702bab0r139:FQ.R:=.le (.k 256) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp313702bab0r140:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp313702bab0r141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp313702bab0r142:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp313702bab0r143:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp313702bab0r144:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp313702bab0r145:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp313702bab0r146:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp313702bab0r147:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp313702bab0r148:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp313702bab0r149:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp313702bab0r150:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp313702bab0r151:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp313702bab0r152:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp313702bab0r153:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp313702bab0r154:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp313702bab0r155:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp313702bab0r156:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp313702bab0r157:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp313702bab0r158:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp313702bab0r159:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp313702bab0r160:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp313702bab0r161:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp313702bab0r162:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp313702bab0r163:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp313702bab0r164:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp313702bab0r165:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp313702bab0r166:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1000003000) (.sub (.v 0) (.v 1))) (.mul (979067899) (.v 1))) (.mul (-939808584) (.v 2))) (.mul (216165589) (.v 3))) (.mul (551470788) (.sub (.v 4) (.v 5)))) (.mul (-767620377) (.v 6))) (.mul (-65547698) (.sub (.v 7) (.v 5)))) (.mul (142798091) (.v 8))) (.mul (692101826) (.v 6))) (.mul (13957234) (.v 9))) (.mul (45806162) (.v 10))) (.mul (-389906026) (.v 11))) (.mul (100) (.v 12))) (.mul (29000696) (.v 13))) (.mul (9368458) (.v 14))) (.mul (8193462) (.v 15))) (.k 0)
private noncomputable def lp313702bab0r167:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp313702bab0r168:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp313702bab0r169:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp313702bab0r170:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp313702bab0r171:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp313702bab0r172:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def lp313702bab0r173:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp313702bab0r174:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp313702bab0r175:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp313702bab0r176:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp313702bab0r177:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lp313702bab0r178:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp313702bab0r179:FQ.R:=.le (.mul (-15) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r180:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp313702bab0r181:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp313702bab0r182:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp313702bab0r183:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp313702bab0r184:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp313702bab0r185:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lp313702bab0r186:FQ.R:=.le (.mul (30) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r187:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp313702bab0r188:FQ.R:=.le (.mul (-13) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r189:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lp313702bab0r190:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp313702bab0r191:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp313702bab0r192:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r193:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp313702bab0r194:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def lp313702bab0r195:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp313702bab0r196:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp313702bab0r197:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp313702bab0r198:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp313702bab0r199:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp313702bab0r200:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp313702bab0r201:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp313702bab0r202:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp313702bab0r203:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lp313702bab0r204:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lp313702bab0r205:FQ.R:=.le (.mul (-10) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r206:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp313702bab0r207:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lp313702bab0r208:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp313702bab0r209:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r210:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lp313702bab0r211:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lp313702bab0r212:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r213:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lp313702bab0r214:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp313702bab0r215:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp313702bab0r216:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp313702bab0r217:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp313702bab0r218:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp313702bab0r219:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp313702bab0r220:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp313702bab0r221:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp313702bab0r222:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp313702bab0r223:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp313702bab0r224:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp313702bab0r225:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp313702bab0r226:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp313702bab0r227:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp313702bab0r228:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp313702bab0r229:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r230:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp313702bab0r231:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp313702bab0r232:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp313702bab0r233:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp313702bab0r234:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp313702bab0r235:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp313702bab0r236:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp313702bab0r237:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp313702bab0r238:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp313702bab0r239:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp313702bab0r240:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp313702bab0r241:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r242:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp313702bab0r243:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp313702bab0r244:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp313702bab0r245:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lp313702bab0r246:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp313702bab0r247:FQ.R:=.le (.v 9) (.k 834)
private noncomputable def lp313702bab0r248:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 9)
private noncomputable def lp313702bab0r249:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp313702bab0r250:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp313702bab0r251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp313702bab0r252:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp313702bab0r253:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp313702bab0r254:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp313702bab0r255:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp313702bab0r256:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r257:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp313702bab0r258:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp313702bab0r259:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp313702bab0r260:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp313702bab0r261:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp313702bab0r262:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp313702bab0r263:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp313702bab0r264:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lp313702bab0r265:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp313702bab0r266:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lp313702bab0r267:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp313702bab0c0:List FQ.C:=[⟨[lp313702bab0r0,lp313702bab0r1],[1,1]⟩,⟨[lp313702bab0r1,lp313702bab0r0],[1,1]⟩,⟨[lp313702bab0r2,lp313702bab0r3],[1,1]⟩]
private theorem lp313702bab0k0:FQ.allOk 1 lp313702bab0c0=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c1:List FQ.C:=[⟨[lp313702bab0r0,lp313702bab0r4,lp313702bab0r5],[1,2,1]⟩,⟨[lp313702bab0r6,lp313702bab0r7,lp313702bab0r8],[2,1,1]⟩,⟨[lp313702bab0r9,lp313702bab0r10,lp313702bab0r11],[2,1,1]⟩]
private theorem lp313702bab0k1:FQ.allOk 2 lp313702bab0c1=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c2:List FQ.C:=[⟨[lp313702bab0r12,lp313702bab0r13],[1,1]⟩]
private theorem lp313702bab0k2:FQ.allOk 3 lp313702bab0c2=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c3:List FQ.C:=[⟨[lp313702bab0r14,lp313702bab0r15,lp313702bab0r16,lp313702bab0r17,lp313702bab0r18],[4,4,4,1,4]⟩,⟨[lp313702bab0r9,lp313702bab0r19,lp313702bab0r20,lp313702bab0r21,lp313702bab0r22,lp313702bab0r23,lp313702bab0r24],[10,12,-6,1,-6,2,10]⟩,⟨[lp313702bab0r14,lp313702bab0r25,lp313702bab0r26,lp313702bab0r27,lp313702bab0r28,lp313702bab0r29,lp313702bab0r30],[28,12,4,4,-1,4,12]⟩,⟨[lp313702bab0r9,lp313702bab0r31,lp313702bab0r32,lp313702bab0r33,lp313702bab0r34,lp313702bab0r35],[2,1,1,1,-3,1]⟩]
private theorem lp313702bab0k3:FQ.allOk 6 lp313702bab0c3=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c4:List FQ.C:=[⟨[lp313702bab0r14,lp313702bab0r25,lp313702bab0r26,lp313702bab0r36,lp313702bab0r37,lp313702bab0r38,lp313702bab0r39,lp313702bab0r40],[3,3,5,6,1,-1,1,9]⟩,⟨[lp313702bab0r9,lp313702bab0r41,lp313702bab0r36,lp313702bab0r42,lp313702bab0r43,lp313702bab0r44,lp313702bab0r45,lp313702bab0r35],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lp313702bab0k4:FQ.allOk 7 lp313702bab0c4=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c5:List FQ.C:=[⟨[lp313702bab0r14,lp313702bab0r31,lp313702bab0r46,lp313702bab0r47,lp313702bab0r48,lp313702bab0r49,lp313702bab0r50,lp313702bab0r51,lp313702bab0r52],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp313702bab0r14,lp313702bab0r25,lp313702bab0r26,lp313702bab0r47,lp313702bab0r53,lp313702bab0r54,lp313702bab0r55,lp313702bab0r56,lp313702bab0r57],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp313702bab0r14,lp313702bab0r25,lp313702bab0r26,lp313702bab0r47,lp313702bab0r53,lp313702bab0r54,lp313702bab0r55,lp313702bab0r56,lp313702bab0r58],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp313702bab0r14,lp313702bab0r25,lp313702bab0r26,lp313702bab0r47,lp313702bab0r53,lp313702bab0r54,lp313702bab0r56,lp313702bab0r59,lp313702bab0r60],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp313702bab0r9,lp313702bab0r61,lp313702bab0r62,lp313702bab0r63,lp313702bab0r64,lp313702bab0r65,lp313702bab0r66,lp313702bab0r67],[14,4,12,8,-3,6,6,12]⟩]
private theorem lp313702bab0k5:FQ.allOk 8 lp313702bab0c5=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c6:List FQ.C:=[⟨[lp313702bab0r9,lp313702bab0r31,lp313702bab0r46,lp313702bab0r47,lp313702bab0r68,lp313702bab0r69,lp313702bab0r70,lp313702bab0r71,lp313702bab0r72,lp313702bab0r73],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp313702bab0r14,lp313702bab0r31,lp313702bab0r26,lp313702bab0r74,lp313702bab0r54,lp313702bab0r75,lp313702bab0r76,lp313702bab0r77,lp313702bab0r78,lp313702bab0r79],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp313702bab0r9,lp313702bab0r31,lp313702bab0r26,lp313702bab0r47,lp313702bab0r80,lp313702bab0r81,lp313702bab0r82,lp313702bab0r83,lp313702bab0r84,lp313702bab0r66],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp313702bab0r9,lp313702bab0r31,lp313702bab0r46,lp313702bab0r47,lp313702bab0r48,lp313702bab0r54,lp313702bab0r85,lp313702bab0r86,lp313702bab0r84,lp313702bab0r87],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem lp313702bab0k6:FQ.allOk 9 lp313702bab0c6=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c7:List FQ.C:=[⟨[lp313702bab0r9,lp313702bab0r31,lp313702bab0r46,lp313702bab0r47,lp313702bab0r48,lp313702bab0r88,lp313702bab0r89,lp313702bab0r90,lp313702bab0r91,lp313702bab0r92,lp313702bab0r93],[10,14,6,2,2,6,12,-6,1,10,6]⟩]
private theorem lp313702bab0k7:FQ.allOk 10 lp313702bab0c7=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c8:List FQ.C:=[⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r99,lp313702bab0r100,lp313702bab0r101,lp313702bab0r102,lp313702bab0r103,lp313702bab0r104,lp313702bab0r105,lp313702bab0r106,lp313702bab0r107,lp313702bab0r108],[1,142798091,399622527,20935101,100,13957234,45806162,188191005,297732085,188191005,281697287,16000,-216149589,29000696,9368458,8193462]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r112,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r113,lp313702bab0r114,lp313702bab0r115,lp313702bab0r116,lp313702bab0r117,lp313702bab0r118],[1,142798091,29000696,9368458,767620377,211431522,281713287,20935101,100,13957234,242961545,485923090,8193462,939808584,197155383,47739615]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r113,lp313702bab0r114,lp313702bab0r115,lp313702bab0r116,lp313702bab0r117,lp313702bab0r119,lp313702bab0r120,lp313702bab0r66],[4,571192364,116002784,37473832,3916207596,83740404,400,55828936,971846180,64000,32773848,3759234336,788621532,3070481508,576661917,1126853148]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r26,lp313702bab0r31,lp313702bab0r121,lp313702bab0r97,lp313702bab0r98,lp313702bab0r113,lp313702bab0r122,lp313702bab0r123,lp313702bab0r115,lp313702bab0r117,lp313702bab0r124],[2,285596182,58001392,18736916,1232337623,1493831471,725766175,767636377,200,27914468,485923090,302903131,95479230,16386924,394310766,1739482557]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r112,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r114,lp313702bab0r115,lp313702bab0r116,lp313702bab0r125,lp313702bab0r126,lp313702bab0r118],[1,142798091,29000696,9368458,767620377,211431522,281713287,20935101,100,13957234,485923090,8193462,939808584,394310766,45806162,47739615]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r114,lp313702bab0r115,lp313702bab0r116,lp313702bab0r125,lp313702bab0r119,lp313702bab0r126,lp313702bab0r120,lp313702bab0r66],[4,571192364,116002784,37473832,3916207596,83740404,400,55828936,64000,32773848,3759234336,1577243064,3070481508,183224648,576661917,1126853148]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r26,lp313702bab0r31,lp313702bab0r121,lp313702bab0r97,lp313702bab0r98,lp313702bab0r122,lp313702bab0r123,lp313702bab0r115,lp313702bab0r125,lp313702bab0r126,lp313702bab0r124],[2,285596182,58001392,18736916,1232337623,1493831471,725766175,767636377,200,27914468,302903131,95479230,16386924,788621532,91612324,1739482557]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r127,lp313702bab0r128,lp313702bab0r115,lp313702bab0r116,lp313702bab0r119,lp313702bab0r120,lp313702bab0r129],[2,285596182,58001392,18736916,563394574,1394709224,41870202,200,27914468,408419606,563426574,16386924,1879617168,971846180,147482315,91612324]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r127,lp313702bab0r128,lp313702bab0r114,lp313702bab0r115,lp313702bab0r116,lp313702bab0r119,lp313702bab0r130],[1,142798091,29000696,9368458,576661917,402389982,20935101,100,13957234,112597479,281713287,294964630,8193462,939808584,190958460,45806162]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r99,lp313702bab0r123,lp313702bab0r115,lp313702bab0r45,lp313702bab0r131,lp313702bab0r125,lp313702bab0r132,lp313702bab0r133],[2,285596182,58001392,18736916,1958135798,41870202,200,27914468,91612324,95479230,16386924,1879617168,767636377,971846180,1535240754,1739482557]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r98,lp313702bab0r99,lp313702bab0r104,lp313702bab0r123,lp313702bab0r115,lp313702bab0r45,lp313702bab0r125,lp313702bab0r132,lp313702bab0r134],[1,142798091,29000696,9368458,697354612,20935101,100,13957234,45806162,281713287,47739615,8193462,-109541080,485923090,767620377,485923090]⟩]
private theorem lp313702bab0k8:FQ.allOk 15 lp313702bab0c8=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c9:List FQ.C:=[⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r135,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r136,lp313702bab0r96,lp313702bab0r97,lp313702bab0r137,lp313702bab0r138,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r141],[4,571192364,116002784,37473832,1164068232,1065949852,4231757976,244662654,239053584,83740404,400,10022774,742815370,3995496156,399308125,32773848,45806162]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r135,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r136,lp313702bab0r96,lp313702bab0r97,lp313702bab0r138,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r142,lp313702bab0r141],[12,1713577092,348008352,112421496,3752796820,2957302980,13176367080,252894810,837434040,251221212,1200,2228446110,12227035044,1238015471,98321544,10022774,137418486]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r99,lp313702bab0r100,lp313702bab0r122,lp313702bab0r102,lp313702bab0r139,lp313702bab0r140,lp313702bab0r142,lp313702bab0r144],[3,428394273,87002088,28105374,452701459,907286796,62805303,300,1473215391,137418486,620335230,741321252,1039052250,501116533,24580386,13957234,1682573901]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r135,lp313702bab0r14,lp313702bab0r26,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r99,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r145],[4,571192364,116002784,37473832,697925700,779576752,2940146040,83740404,400,279144680,38492108,144732540,827113640,2801721228,200345637,32773848,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r135,lp313702bab0r14,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r103,lp313702bab0r146,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r147],[4,571192364,116002784,37473832,484003740,779576752,827113640,83740404,400,279144680,971846180,2158761848,642959380,200345637,32773848,788621532,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r148,lp313702bab0r149],[4,571192364,116002784,37473832,779576752,1190928340,83740404,400,279144680,777371520,194474660,1685142508,200345637,32773848,594146872,353430300,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r150,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r151,lp313702bab0r148,lp313702bab0r152],[44,6283116004,1276030624,412212152,10090138472,15587379240,921144444,4400,8940036040,1166847960,20092364868,2203802007,360512328,6924564912,134082108,4363669180,172977040]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r148,lp313702bab0r153],[12,1713577092,348008352,112421496,2338730256,3572785020,251221212,1200,558289360,2332114560,583423980,5055427524,601036911,98321544,1782440616,781146220,13957234]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r148,lp313702bab0r154],[12,1713577092,348008352,112421496,2338730256,4131074380,251221212,1200,279144680,2890403920,25134620,5613716884,601036911,98321544,2340729976,781146220,6978617]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r135,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r155,lp313702bab0r147],[4,571192364,116002784,37473832,1126963120,1058721432,1285918760,827113640,83740404,400,971846180,2801721228,200345637,32773848,788621532,279144680,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r155,lp313702bab0r149],[4,571192364,116002784,37473832,1058721432,706860600,837498040,83740404,400,423941220,547904960,1685142508,200345637,32773848,240716572,279144680,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r136,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r151,lp313702bab0r152],[100,14279809100,2900069600,936845800,16584977720,10042383160,24318340360,7412293560,2093510100,10000,24296154500,52011620780,5008640925,819346200,19715538300,225392624,472469076]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r155,lp313702bab0r153],[12,1713577092,348008352,112421496,2897019616,1562292440,2791638800,251221212,1200,1550968340,1364570200,5055427524,601036911,98321544,1001294396,558289360,13957234]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r155,lp313702bab0r154],[12,1713577092,348008352,112421496,2617874936,1562292440,3349928160,251221212,1200,2109257700,806280840,5613716884,601036911,98321544,1559583756,279144680,6978617]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r26,lp313702bab0r136,lp313702bab0r96,lp313702bab0r97,lp313702bab0r156,lp313702bab0r113,lp313702bab0r101,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r157,lp313702bab0r158],[4,571192364,116002784,37473832,169596040,128000,83740404,400,187045228,582121804,779448752,1964415188,200345637,32773848,398897156,418653020,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r135,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r147],[4,571192364,116002784,37473832,1126963120,779576752,1285918760,827113640,83740404,400,279144680,971846180,2801721228,200345637,32773848,788621532,27914468]⟩]
private theorem lp313702bab0k9:FQ.allOk 16 lp313702bab0c9=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c10:List FQ.C:=[⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r149],[4,571192364,116002784,37473832,779576752,706860600,837498040,83740404,400,279144680,423941220,547904960,1685142508,200345637,32773848,240716572,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r101,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r159,lp313702bab0r152],[44,6283116004,1276030624,412212152,7991710972,187872360,13818365660,921144444,4400,9979774310,1421067340,20769725028,2203802007,360512328,7964303182,83743404,223315744]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r153],[12,1713577092,348008352,112421496,2338730256,1562292440,2791638800,251221212,1200,558289360,1550968340,1364570200,5055427524,601036911,98321544,1001294396,13957234]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r143,lp313702bab0r113,lp313702bab0r102,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r154],[12,1713577092,348008352,112421496,2338730256,1562292440,3349928160,251221212,1200,279144680,2109257700,806280840,5613716884,601036911,98321544,1559583756,6978617]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r14,lp313702bab0r26,lp313702bab0r68,lp313702bab0r96,lp313702bab0r97,lp313702bab0r113,lp313702bab0r101,lp313702bab0r103,lp313702bab0r139,lp313702bab0r140,lp313702bab0r117,lp313702bab0r160,lp313702bab0r152],[20,2855961820,580013920,187369160,3461302570,846700200,6490433810,418702020,2000,4640940305,436581190,9821435940,1001728185,163869240,3724817065,41871702,97700638]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r97,lp313702bab0r137,lp313702bab0r113,lp313702bab0r123,lp313702bab0r115,lp313702bab0r116,lp313702bab0r117,lp313702bab0r161,lp313702bab0r157],[12,1713577092,348008352,112421496,9043957716,1585030620,1489750232,1740971444,1200,167486808,2915538540,2382144107,98321544,4313817232,2365864596,14306663008,7237074908]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r97,lp313702bab0r113,lp313702bab0r123,lp313702bab0r115,lp313702bab0r116,lp313702bab0r117,lp313702bab0r161,lp313702bab0r157,lp313702bab0r151],[12,1713577092,348008352,112421496,8792727504,4264819548,1154776616,1405997828,1200,2915538540,2382144107,98321544,5653711696,2365864596,16986451936,7237074908,83743404]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r97,lp313702bab0r113,lp313702bab0r123,lp313702bab0r115,lp313702bab0r116,lp313702bab0r117,lp313702bab0r161,lp313702bab0r157,lp313702bab0r159],[12,1713577092,348008352,112421496,8792727504,3427385508,1433921296,1685142508,1200,2915538540,2870647297,98321544,4537132976,2365864596,18382175336,5841351508,83743404]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r97,lp313702bab0r113,lp313702bab0r123,lp313702bab0r115,lp313702bab0r116,lp313702bab0r117,lp313702bab0r161,lp313702bab0r157,lp313702bab0r160],[4,571192364,116002784,37473832,2930909168,863317156,571021992,654762396,400,971846180,980144489,32773848,1140184752,788621532,6034343552,2040165396,27914468]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r128,lp313702bab0r114,lp313702bab0r115,lp313702bab0r116,lp313702bab0r162,lp313702bab0r163,lp313702bab0r141,lp313702bab0r164,lp313702bab0r118],[1,142798091,29000696,9368458,697834207,323089394,20935101,100,1119147327,206778410,8193462,939808584,752751029,69786170,13957234,10022774,47739615]⟩,⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r111,lp313702bab0r14,lp313702bab0r96,lp313702bab0r97,lp313702bab0r128,lp313702bab0r115,lp313702bab0r116,lp313702bab0r162,lp313702bab0r163,lp313702bab0r141,lp313702bab0r119,lp313702bab0r120,lp313702bab0r165],[2,285596182,58001392,18736916,982111594,1059735608,41870202,200,2238294654,16386924,1879617168,1545593154,139572340,27914468,413556820,7909975,20045548]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r100,lp313702bab0r169,lp313702bab0r170,lp313702bab0r171,lp313702bab0r123,lp313702bab0r172,lp313702bab0r173],[4,116002784,37473832,302074204,553848776,291877312,375617716,400,55828936,183224648,313071112,2256763472,571192364,3650188412,770785979,32773848,2319310076]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r127,lp313702bab0r170,lp313702bab0r171,lp313702bab0r123,lp313702bab0r172,lp313702bab0r174,lp313702bab0r116,lp313702bab0r173],[4,116002784,37473832,302074204,553848776,291877312,375617716,400,55828936,1943692360,571192364,3650188412,770785979,32773848,183224648,2256763472,2319310076]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r113,lp313702bab0r169,lp313702bab0r170,lp313702bab0r171,lp313702bab0r175,lp313702bab0r176,lp313702bab0r177,lp313702bab0r178,lp313702bab0r179],[4,116002784,37473832,3552679260,291877312,375617716,400,55828936,183224648,1577243064,571192364,349283724,679520408,1337715464,981594612,28356731,32773848]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r14,lp313702bab0r180,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r138,lp313702bab0r101,lp313702bab0r181,lp313702bab0r182,lp313702bab0r183,lp313702bab0r184,lp313702bab0r185,lp313702bab0r186],[10,1427980910,4375688925,34022529,661648222,870999232,1000,139572340,458061620,2052022695,755185510,-283567310,2957044456,3899060260,290006960,93684580,81934620]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r183,lp313702bab0r187,lp313702bab0r188,lp313702bab0r189,lp313702bab0r116,lp313702bab0r125],[4,571192364,116002784,37473832,302074204,2873158852,291877312,375617716,400,55828936,183224648,1559624104,-28356731,32773848,2319310076,2256763472,1943692360]⟩]
private theorem lp313702bab0k10:FQ.allOk 16 lp313702bab0c10=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c11:List FQ.C:=[⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r111,lp313702bab0r190,lp313702bab0r96,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r183,lp313702bab0r191,lp313702bab0r108,lp313702bab0r192,lp313702bab0r193,lp313702bab0r194,lp313702bab0r125,lp313702bab0r195],[2,285596182,58001392,151037102,1879617168,41870202,200,27914468,91612324,779812052,32773849,18736916,16386924,3837752966,971846180,971846180,563426574]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r135,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r183,lp313702bab0r191,lp313702bab0r108,lp313702bab0r192,lp313702bab0r196,lp313702bab0r125,lp313702bab0r116,lp313702bab0r174],[4,571192364,116002784,2017235872,2873158852,291877312,375617716,400,55828936,1559624104,-28356731,37473832,32773848,2319310076,1943692360,2256763472,183224648]⟩]
private theorem lp313702bab0k11:FQ.allOk 16 lp313702bab0c11=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c12:List FQ.C:=[⟨[lp313702bab0r94,lp313702bab0r95,lp313702bab0r109,lp313702bab0r110,lp313702bab0r112,lp313702bab0r121,lp313702bab0r97,lp313702bab0r98,lp313702bab0r113,lp313702bab0r197,lp313702bab0r122,lp313702bab0r115,lp313702bab0r116,lp313702bab0r117,lp313702bab0r119,lp313702bab0r144,lp313702bab0r198,lp313702bab0r124],[1,142798091,29000696,9368458,1513859614,20935101,100,13957234,242961545,979051899,576661917,8193462,279406263,197155383,190958460,979051899,979051899,2274003529]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r100,lp313702bab0r169,lp313702bab0r199,lp313702bab0r170,lp313702bab0r171,lp313702bab0r172,lp313702bab0r200,lp313702bab0r201],[5,145003480,46842290,377592755,1470049088,753715699,858391204,500,69786170,229030810,1169077008,98870927,1166607177,713990455,3007259279,40967310,954792300,1166607177]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r202,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r113,lp313702bab0r199,lp313702bab0r170,lp313702bab0r171,lp313702bab0r123,lp313702bab0r172,lp313702bab0r117,lp313702bab0r201],[5,145003480,46842290,377592755,1851966008,1237838293,944674159,1049349664,500,69786170,462341329,501644264,713990455,2243425439,238698075,40967310,233310519,1739482557]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r202,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r199,lp313702bab0r170,lp313702bab0r171,lp313702bab0r172,lp313702bab0r174,lp313702bab0r116,lp313702bab0r200,lp313702bab0r201],[15,435010440,140526870,1132778265,4410147264,1070206081,2261147097,2575173612,1500,209358510,2429615450,2141971365,9021777837,122901930,687092430,1366818862,2864376900,3499821531]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r26,lp313702bab0r202,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r199,lp313702bab0r170,lp313702bab0r171,lp313702bab0r123,lp313702bab0r172,lp313702bab0r174,lp313702bab0r201],[15,435010440,140526870,1132778265,5555898024,924682658,2788832221,2834022477,3148048992,1500,209358510,2429615450,2141971365,6730276317,716094225,122901930,687092430,5218447671]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r111,lp313702bab0r14,lp313702bab0r190,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r113,lp313702bab0r169,lp313702bab0r171,lp313702bab0r181,lp313702bab0r107,lp313702bab0r203,lp313702bab0r204,lp313702bab0r205,lp313702bab0r206],[2,285596182,151037102,616684592,339760204,145938656,187808858,200,27914468,91612324,788621532,1539498024,-56713462,58001392,18736916,579827519,16386924,579827519]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r111,lp313702bab0r14,lp313702bab0r190,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r113,lp313702bab0r169,lp313702bab0r171,lp313702bab0r181,lp313702bab0r207,lp313702bab0r208,lp313702bab0r108,lp313702bab0r209,lp313702bab0r206],[2,285596182,151037102,616684592,339760204,145938656,187808858,200,27914468,91612324,788621532,1539498024,-56713462,579827519,58001392,18736916,16386924,579827519]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r111,lp313702bab0r14,lp313702bab0r190,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r113,lp313702bab0r169,lp313702bab0r171,lp313702bab0r181,lp313702bab0r210,lp313702bab0r208,lp313702bab0r211,lp313702bab0r212,lp313702bab0r206],[2,285596182,151037102,616684592,339760204,145938656,187808858,200,27914468,91612324,788621532,1539498024,-56713462,579827519,58001392,18736916,16386924,579827519]⟩,⟨[lp313702bab0r166,lp313702bab0r111,lp313702bab0r14,lp313702bab0r190,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r113,lp313702bab0r169,lp313702bab0r170,lp313702bab0r181,lp313702bab0r213,lp313702bab0r214,lp313702bab0r215,lp313702bab0r216,lp313702bab0r206,lp313702bab0r217],[2,151037102,616684592,339760204,145938656,187808858,200,27914468,91612324,788621532,285596182,-56713462,58001392,18736916,140475842,16386924,579827519,421154591]⟩,⟨[lp313702bab0r166,lp313702bab0r14,lp313702bab0r180,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r138,lp313702bab0r101,lp313702bab0r181,lp313702bab0r182,lp313702bab0r214,lp313702bab0r215,lp313702bab0r216,lp313702bab0r218,lp313702bab0r219,lp313702bab0r220],[10,4375688925,34022529,661648222,870999232,1000,139572340,458061620,2052022695,755185510,-283567310,2957044456,93684580,702379210,81934620,290006960,503357680,-1427980910]⟩,⟨[lp313702bab0r166,lp313702bab0r14,lp313702bab0r180,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r138,lp313702bab0r101,lp313702bab0r181,lp313702bab0r182,lp313702bab0r214,lp313702bab0r216,lp313702bab0r218,lp313702bab0r219,lp313702bab0r221,lp313702bab0r222],[30,13127066775,102067587,1984944666,2612997696,3000,418717020,1374184860,6156068085,2265556530,-850701930,8871133368,281053740,245803860,870020880,1510073040,-679156720,1427980910]⟩,⟨[lp313702bab0r166,lp313702bab0r14,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r113,lp313702bab0r138,lp313702bab0r101,lp313702bab0r170,lp313702bab0r181,lp313702bab0r223,lp313702bab0r182,lp313702bab0r214,lp313702bab0r216,lp313702bab0r206,lp313702bab0r218,lp313702bab0r219,lp313702bab0r224],[4,1682230512,83740404,400,55828936,183224648,637584430,302074204,290240680,-697181548,291877312,1128381736,37473832,32773848,125634853,116002784,75708219,280951684]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r26,lp313702bab0r202,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r199,lp313702bab0r171,lp313702bab0r225,lp313702bab0r226,lp313702bab0r227,lp313702bab0r228,lp313702bab0r107,lp313702bab0r229],[12,1713577092,112421496,5457740536,1914592466,4352939196,2791715184,1200,167486808,549673944,1943692360,4850142564,906222612,2948746506,-4764507438,1200472131,348008352,98321544]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r127,lp313702bab0r171,lp313702bab0r227,lp313702bab0r187,lp313702bab0r188,lp313702bab0r116,lp313702bab0r174,lp313702bab0r230],[20,2855961820,580013920,187369160,1510371020,7407864032,3778696636,4197398656,2000,279144680,9718461800,6117739936,-6957930228,1017871383,163869240,2006577056,916123240,6957930228]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r168,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r99,lp313702bab0r231,lp313702bab0r175,lp313702bab0r227,lp313702bab0r183,lp313702bab0r187,lp313702bab0r188,lp313702bab0r45,lp313702bab0r232,lp313702bab0r125,lp313702bab0r233],[4,571192364,116002784,37473832,7253306688,83740404,400,183224648,55828936,5067732108,1796800380,5153224864,-327823461,32773848,-1308497772,1740971444,1943692360,5313977376]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r14,lp313702bab0r26,lp313702bab0r202,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r199,lp313702bab0r171,lp313702bab0r225,lp313702bab0r227,lp313702bab0r234,lp313702bab0r107,lp313702bab0r203,lp313702bab0r209],[60,8567885460,17692479036,3698730632,6624215824,15867202968,8061082908,6000,837434040,2748369720,9718461800,18353219808,4531113060,-20873790684,3053614149,1740041760,562107480,491607720]⟩]
private theorem lp313702bab0k12:FQ.allOk 17 lp313702bab0c12=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c13:List FQ.C:=[⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r135,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r227,lp313702bab0r183,lp313702bab0r191,lp313702bab0r108,lp313702bab0r192,lp313702bab0r196,lp313702bab0r125,lp313702bab0r116,lp313702bab0r235],[4,571192364,116002784,3895324452,3916271596,83740404,400,55828936,183224648,1126853148,3813330400,-216165589,37473832,32773848,4197398656,1943692360,3759234336,1126853148]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r171,lp313702bab0r227,lp313702bab0r191,lp313702bab0r108,lp313702bab0r192,lp313702bab0r196,lp313702bab0r125,lp313702bab0r116,lp313702bab0r236],[20,2855961820,580013920,8314086644,3476622432,3895324452,2000,279144680,916123240,4305294712,-6051707616,866834281,187369160,163869240,1510371020,9718461800,3214873872,6051707616]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r111,lp313702bab0r14,lp313702bab0r26,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r99,lp313702bab0r231,lp313702bab0r171,lp313702bab0r227,lp313702bab0r191,lp313702bab0r108,lp313702bab0r192,lp313702bab0r125,lp313702bab0r237],[4,571192364,116002784,14720395084,528343540,10623852436,5321300016,5405040420,400,183224648,55828936,12802867840,-7181245972,2374696749,37473832,32773848,1943692360,7237074908]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r175,lp313702bab0r227,lp313702bab0r183,lp313702bab0r191,lp313702bab0r108,lp313702bab0r192,lp313702bab0r196,lp313702bab0r125,lp313702bab0r45,lp313702bab0r232],[4,571192364,116002784,7811596048,83740404,400,55828936,183224648,3895324452,1126853148,3813330400,-216165589,37473832,32773848,4197398656,1943692360,-136090116,1126853148]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r111,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r127,lp313702bab0r169,lp313702bab0r171,lp313702bab0r227,lp313702bab0r191,lp313702bab0r108,lp313702bab0r192,lp313702bab0r174,lp313702bab0r230],[20,2855961820,580013920,1510371020,7407864032,3778696636,4197398656,2000,279144680,7711884744,2006577056,6117739936,-6957930228,1017871383,187369160,163869240,916123240,6957930228]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r231,lp313702bab0r169,lp313702bab0r199,lp313702bab0r175,lp313702bab0r238,lp313702bab0r227,lp313702bab0r239,lp313702bab0r183,lp313702bab0r240,lp313702bab0r107,lp313702bab0r241,lp313702bab0r242],[108,15422193828,1011793464,74207267442,2260990908,10800,270614898,1508008872,12868007036,31784166716,33485723456,94043610100,13834786112,96254177184,-18745364439,3132075168,884893896,1236766374]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r96,lp313702bab0r106,lp313702bab0r113,lp313702bab0r227,lp313702bab0r183,lp313702bab0r240,lp313702bab0r107,lp313702bab0r241,lp313702bab0r117,lp313702bab0r243,lp313702bab0r244,lp313702bab0r245,lp313702bab0r116,lp313702bab0r246,lp313702bab0r247],[36,5140731276,337264488,753663636,3600,8746615620,13787771816,41612160568,-5432263361,1044025056,294964632,7097593788,10300998756,348677306,17883329676,23532110268,38704013552,194894188]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r14,lp313702bab0r202,lp313702bab0r96,lp313702bab0r106,lp313702bab0r113,lp313702bab0r227,lp313702bab0r240,lp313702bab0r107,lp313702bab0r241,lp313702bab0r117,lp313702bab0r243,lp313702bab0r245,lp313702bab0r116,lp313702bab0r246,lp313702bab0r248],[4,571192364,37473832,102941196,2686477252,83740404,400,971846180,-779812052,-216165589,116002784,32773848,788621532,1906665200,3511256196,1852569136,1988659252,55828936]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r113,lp313702bab0r175,lp313702bab0r227,lp313702bab0r183,lp313702bab0r240,lp313702bab0r107,lp313702bab0r241,lp313702bab0r117,lp313702bab0r249,lp313702bab0r243,lp313702bab0r244,lp313702bab0r250],[4,571192364,37473832,4496169121,83740404,400,971846180,3090257951,1261288274,4082200652,-495310269,116002784,32773848,788621532,313167209,668976385,27914468,2367546594]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r113,lp313702bab0r227,lp313702bab0r183,lp313702bab0r240,lp313702bab0r107,lp313702bab0r241,lp313702bab0r117,lp313702bab0r251,lp313702bab0r116,lp313702bab0r252,lp313702bab0r247],[8,1142384728,74947664,4491533128,7638173956,167480808,800,1943692360,-971846180,1175555848,859980031,232005568,65547696,1577243064,97184618,9462161032,9056629556,82711364]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r111,lp313702bab0r14,lp313702bab0r202,lp313702bab0r96,lp313702bab0r106,lp313702bab0r113,lp313702bab0r171,lp313702bab0r227,lp313702bab0r240,lp313702bab0r107,lp313702bab0r241,lp313702bab0r117,lp313702bab0r116,lp313702bab0r252,lp313702bab0r248],[4,571192364,37473832,302074204,3916271596,971846180,83740404,400,971846180,384068256,-971846180,308509243,116002784,32773848,788621532,3759234336,2098699328,55828936]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r168,lp313702bab0r135,lp313702bab0r26,lp313702bab0r96,lp313702bab0r106,lp313702bab0r113,lp313702bab0r175,lp313702bab0r238,lp313702bab0r227,lp313702bab0r183,lp313702bab0r240,lp313702bab0r107,lp313702bab0r241,lp313702bab0r117,lp313702bab0r253,lp313702bab0r254],[12,1713577092,112421496,4244549272,1395457056,251221212,1200,2915538540,12673160064,6968250628,17585976924,11977823648,-2323364847,348008352,98321544,2365864596,4156209000,167486808]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r168,lp313702bab0r135,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r231,lp313702bab0r113,lp313702bab0r199,lp313702bab0r175,lp313702bab0r238,lp313702bab0r227,lp313702bab0r239,lp313702bab0r183,lp313702bab0r255,lp313702bab0r256],[4,571192364,116002784,37473832,137817872,30185648,83740404,400,55828936,183224648,525747688,111330200,495393340,1016261268,780539112,1610573280,327823461,32773848]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r167,lp313702bab0r168,lp313702bab0r135,lp313702bab0r14,lp313702bab0r96,lp313702bab0r106,lp313702bab0r231,lp313702bab0r113,lp313702bab0r199,lp313702bab0r175,lp313702bab0r238,lp313702bab0r227,lp313702bab0r239,lp313702bab0r183,lp313702bab0r179,lp313702bab0r257],[4,571192364,116002784,37473832,137817872,30185648,83740404,400,55828936,183224648,525747688,111330200,495393340,1016261268,780539112,1610573280,32773848,327823461]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r100,lp313702bab0r199,lp313702bab0r238,lp313702bab0r225,lp313702bab0r227,lp313702bab0r239,lp313702bab0r258,lp313702bab0r220,lp313702bab0r259],[6,174004176,56210748,2583545010,668232175,503150753,600,83743404,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,-1063516314,-856788546,49160772]⟩,⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r100,lp313702bab0r199,lp313702bab0r238,lp313702bab0r225,lp313702bab0r227,lp313702bab0r239,lp313702bab0r221,lp313702bab0r222,lp313702bab0r259],[6,174004176,56210748,2583545010,668232175,503150753,600,83743404,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,-777920132,285596182,49160772]⟩]
private theorem lp313702bab0k13:FQ.allOk 17 lp313702bab0c13=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c14:List FQ.C:=[⟨[lp313702bab0r166,lp313702bab0r167,lp313702bab0r168,lp313702bab0r14,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r100,lp313702bab0r199,lp313702bab0r238,lp313702bab0r225,lp313702bab0r227,lp313702bab0r239,lp313702bab0r260,lp313702bab0r224,lp313702bab0r259],[6,174004176,56210748,2583545010,668232175,503150753,600,83743404,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,206727768,856788546,49160772]⟩]
private theorem lp313702bab0k14:FQ.allOk 17 lp313702bab0c14=true:=by decide +kernel
@[reducible] private noncomputable def lp313702bab0c15:List FQ.C:=[⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r111,lp313702bab0r14,lp313702bab0r26,lp313702bab0r202,lp313702bab0r96,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r199,lp313702bab0r171,lp313702bab0r181,lp313702bab0r223,lp313702bab0r107,lp313702bab0r203,lp313702bab0r261,lp313702bab0r205,lp313702bab0r262],[60,8567885460,4531113060,20967486036,3698730632,11155328884,1256106060,6000,837434040,2748369720,9718461800,18353219808,-12969935340,12592195968,1740041760,562107480,5218447671,491607720,5218447671]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r111,lp313702bab0r14,lp313702bab0r26,lp313702bab0r202,lp313702bab0r96,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r199,lp313702bab0r171,lp313702bab0r181,lp313702bab0r223,lp313702bab0r263,lp313702bab0r208,lp313702bab0r108,lp313702bab0r209,lp313702bab0r262],[60,8567885460,4531113060,20967486036,3698730632,11155328884,1256106060,6000,837434040,2748369720,9718461800,18353219808,-12969935340,12592195968,5218447671,1740041760,562107480,491607720,5218447671]⟩,⟨[lp313702bab0r166,lp313702bab0r95,lp313702bab0r111,lp313702bab0r14,lp313702bab0r26,lp313702bab0r202,lp313702bab0r96,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r199,lp313702bab0r171,lp313702bab0r181,lp313702bab0r223,lp313702bab0r264,lp313702bab0r208,lp313702bab0r211,lp313702bab0r212,lp313702bab0r262],[60,8567885460,4531113060,20967486036,3698730632,11155328884,1256106060,6000,837434040,2748369720,9718461800,18353219808,-12969935340,12592195968,5218447671,1740041760,562107480,491607720,5218447671]⟩,⟨[lp313702bab0r166,lp313702bab0r111,lp313702bab0r14,lp313702bab0r26,lp313702bab0r31,lp313702bab0r121,lp313702bab0r106,lp313702bab0r98,lp313702bab0r99,lp313702bab0r156,lp313702bab0r100,lp313702bab0r199,lp313702bab0r170,lp313702bab0r223,lp313702bab0r265,lp313702bab0r266,lp313702bab0r215,lp313702bab0r267,lp313702bab0r262],[2,49201584,801887714,352565592,174295387,216165589,200,27914468,91612324,101835518,932228956,634691712,285596182,183207173,58001392,18736916,775167554,16386924,158672928]⟩]
private theorem lp313702bab0k15:FQ.allOk 18 lp313702bab0c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x117:Rules53 .f 256 ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp313702bab0k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp313702bab0k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ur erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp313702bab0k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ur erz t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d1x3
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp313702bab0k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp313702bab0k2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp313702bab0k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp313702bab0k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut av erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp313702bab0k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp313702bab0k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp313702bab0k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp313702bab0k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp313702bab0k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp313702bab0k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp313702bab0k3 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lp313702bab0k0 1 d1x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hK h.so h.cz h.pay.pos ut ay ez y0 d0x0 d1x0 d2x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d1x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.floor ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.floor ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp313702bab0k3 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp313702bab0k1 0 d1x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos kwz y0 d0x0 d2x0 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos kwz y0 d0x0 d2x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez tf y0 d2x0 d4x0 d6x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp313702bab0k0 0 d1x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp313702bab0k3 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk kwz y0 d0x0 d2x0 d2x2 d3x1 d6x0 d7x0
          ·rcases step53 T (10) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk y0 d0x0 d2x0 d2x2 d3x1 d4x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y0 d0x0 d4x0 d7x0 d8x0
         ·exact False.elim (FQ.f2 lp313702bab0k1 1 d2x0 d5x0 d6x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp313702bab0k1 2 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk kwz y0 d0x0 d4x0 d6x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp313702bab0k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hg z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp313702bab0k0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 13 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp313702bab0k15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp313702bab0k15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp313702bab0k15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 14 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ue hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp313702bab0k15 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 8 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp313702bab0k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 9 ζ h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 10 ζ h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ue hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 11 ζ h.q.hi h.so h.cz h.pay.pos ut ur ue cm hk hs rv xmu y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp313702bab0k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp313702bab0k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp313702bab0k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lp313702bab0k6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp313702bab0k3 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k12 15 ζ h.q.hc h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp313702bab0k6 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d0x0 d1x0)
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp313702bab0k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (165) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp313702bab0k3 2 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d5x0
        ·exact False.elim (FQ.f10 lp313702bab0k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d0x0 d4x0)
       ·exact False.elim (FQ.f9 lp313702bab0k6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp313702bab0k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d1x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp313702bab0k0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 5 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lp313702bab0k4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·rcases step53 p (834) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 6 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 7 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
      ·exact False.elim (FQ.f7 lp313702bab0k4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d2x0 d2x1)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 8 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp313702bab0k5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact False.elim (FQ.f6 lp313702bab0k3 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 14 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k13 15 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp313702bab0k14 0 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x117

section ProofsLocalPay72PriceProofF12863x136gen71br11
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp50bf05b08cr0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp50bf05b08cr1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp50bf05b08cr2:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp50bf05b08cr3:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp50bf05b08cr4:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp50bf05b08cr5:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp50bf05b08cr6:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def lp50bf05b08cr7:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def lp50bf05b08cr8:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp50bf05b08cr9:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp50bf05b08cr10:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp50bf05b08cr11:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp50bf05b08cr12:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp50bf05b08cr13:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def lp50bf05b08cr14:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp50bf05b08cr15:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp50bf05b08cr16:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp50bf05b08cr17:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp50bf05b08cr18:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp50bf05b08cr19:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def lp50bf05b08cr20:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp50bf05b08cr21:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def lp50bf05b08cr22:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (3) (.v 1))
private noncomputable def lp50bf05b08cr23:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 6)) (.v 3))
private noncomputable def lp50bf05b08cr24:FQ.R:=.le (.mul (2) (.add (.neg (.k 46)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 4)) (.mul (3) (.v 0)))
private noncomputable def lp50bf05b08cr25:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp50bf05b08cr26:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def lp50bf05b08cr27:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 0))
private noncomputable def lp50bf05b08cr28:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp50bf05b08cr29:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp50bf05b08cr30:FQ.R:=.le (.v 4) (.k 85)
private noncomputable def lp50bf05b08cr31:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp50bf05b08cr32:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp50bf05b08cr33:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp50bf05b08cr34:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp50bf05b08cr35:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 7)
private noncomputable def lp50bf05b08cr36:FQ.R:=.le (.v 5) (.add (.v 8) (.v 2))
private noncomputable def lp50bf05b08cr37:FQ.R:=.le (.v 6) (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5)))
private noncomputable def lp50bf05b08cr38:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 7)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp50bf05b08cr39:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp50bf05b08cr40:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp50bf05b08cr41:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp50bf05b08cr42:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lp50bf05b08cr43:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lp50bf05b08cr44:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lp50bf05b08cr45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lp50bf05b08cr46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lp50bf05b08cr47:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (2211363646) (.v 3))) (.mul (5464840522) (.sub (.v 4) (.v 5)))) (.mul (-7676203768) (.v 6))) (.mul (-649673666) (.sub (.v 7) (.v 5)))) (.mul (1414141247) (.v 8))) (.mul (139567346) (.v 9))) (.mul (10083787296) (.v 10))) (.mul (10) (.v 11))) (.mul (282410783) (.v 12))) (.mul (95249003) (.v 13))) (.mul (81209208) (.v 14))) (.k 0)
private noncomputable def lp50bf05b08cr48:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp50bf05b08cr49:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp50bf05b08cr50:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp50bf05b08cr51:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp50bf05b08cr52:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp50bf05b08cr53:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp50bf05b08cr54:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp50bf05b08cr55:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp50bf05b08cr56:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp50bf05b08cr57:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp50bf05b08cr58:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp50bf05b08cr59:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp50bf05b08cr60:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp50bf05b08cr61:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp50bf05b08cr62:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def lp50bf05b08cr63:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def lp50bf05b08cr64:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp50bf05b08cr65:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp50bf05b08cr66:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def lp50bf05b08cr67:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 15))
private noncomputable def lp50bf05b08cr68:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp50bf05b08cr69:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp50bf05b08cr70:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp50bf05b08cr71:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp50bf05b08cr72:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp50bf05b08cr73:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp50bf05b08cr74:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp50bf05b08cr75:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp50bf05b08cr76:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp50bf05b08cr77:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp50bf05b08cr78:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp50bf05b08cr79:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp50bf05b08cr80:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp50bf05b08cr81:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp50bf05b08cr82:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp50bf05b08cr83:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp50bf05b08cr84:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp50bf05b08cr85:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp50bf05b08cr86:FQ.R:=.le (.v 15) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp50bf05b08cr87:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp50bf05b08cr88:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp50bf05b08cr89:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp50bf05b08cr90:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp50bf05b08cr91:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp50bf05b08cr92:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp50bf05b08cr93:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp50bf05b08cr94:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp50bf05b08cr95:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp50bf05b08cr96:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp50bf05b08cr97:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp50bf05b08cr98:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp50bf05b08cr99:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp50bf05b08cr100:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp50bf05b08cr101:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def lp50bf05b08cr102:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp50bf05b08cr103:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp50bf05b08cr104:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp50bf05b08cr105:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp50bf05b08cr106:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp50bf05b08cr107:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp50bf05b08cr108:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp50bf05b08cr109:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp50bf05b08cr110:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp50bf05b08cr111:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (2211363646) (.v 3))) (.mul (5464840522) (.sub (.v 4) (.v 5)))) (.mul (-7676203768) (.v 6))) (.mul (-649673666) (.sub (.v 7) (.v 5)))) (.mul (1414141247) (.v 8))) (.mul (120) (.v 6))) (.mul (139567346) (.v 9))) (.mul (10083787296) (.v 10))) (.mul (-3851666190) (.v 11))) (.mul (10) (.v 12))) (.mul (282410783) (.v 13))) (.mul (95249003) (.v 14))) (.mul (81209208) (.v 15))) (.k 0)
private noncomputable def lp50bf05b08cr112:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def lp50bf05b08cr113:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def lp50bf05b08cr114:FQ.R:=.le (.k 128) (.v 16)
private noncomputable def lp50bf05b08cr115:FQ.R:=.le (.v 16) (.v 11)
private noncomputable def lp50bf05b08cr116:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp50bf05b08cr117:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 16))
private noncomputable def lp50bf05b08cr118:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.v 16))) (.v 15)
private noncomputable def lp50bf05b08cr119:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp50bf05b08cr120:FQ.R:=.le (.sub (.v 11) (.v 16)) (.v 8)
private noncomputable def lp50bf05b08cr121:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp50bf05b08cr122:FQ.R:=.le (.add (.v 16) (.v 6)) (.v 4)
private noncomputable def lp50bf05b08cr123:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp50bf05b08cr124:FQ.R:=.le (.mul (-15) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr125:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp50bf05b08cr126:FQ.R:=.eq (.v 11) (.v 16)
private noncomputable def lp50bf05b08cr127:FQ.R:=.le (.mul (4) (.v 16)) (.v 13)
private noncomputable def lp50bf05b08cr128:FQ.R:=.le (.mul (3) (.v 16)) (.v 14)
private noncomputable def lp50bf05b08cr129:FQ.R:=.le (.mul (30) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr130:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp50bf05b08cr131:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp50bf05b08cr132:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp50bf05b08cr133:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def lp50bf05b08cr134:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lp50bf05b08cr135:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def lp50bf05b08cr136:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp50bf05b08cr137:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp50bf05b08cr138:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp50bf05b08cr139:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp50bf05b08cr140:FQ.R:=.le (.add (.v 17) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp50bf05b08cr141:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp50bf05b08cr142:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp50bf05b08cr143:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 13)
private noncomputable def lp50bf05b08cr144:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lp50bf05b08cr145:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def lp50bf05b08cr146:FQ.R:=.le (.mul (-10) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr147:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp50bf05b08cr148:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def lp50bf05b08cr149:FQ.R:=.le (.mul (2) (.v 16)) (.v 13)
private noncomputable def lp50bf05b08cr150:FQ.R:=.le (.mul (-2) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr151:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def lp50bf05b08cr152:FQ.R:=.le (.mul (6) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr153:FQ.R:=.le (.mul (2) (.v 16)) (.v 11)
private noncomputable def lp50bf05b08cr154:FQ.R:=.le (.add (.mul (-6) (.v 16)) (.mul (5) (.v 17))) (.v 15)
private noncomputable def lp50bf05b08cr155:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.v 16))
private noncomputable def lp50bf05b08cr156:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp50bf05b08cr157:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp50bf05b08cr158:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp50bf05b08cr159:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp50bf05b08cr160:FQ.R:=.eq (.v 11) (.mul (3) (.v 16))
private noncomputable def lp50bf05b08cr161:FQ.R:=.le (.mul (4) (.v 16)) (.v 8)
private noncomputable def lp50bf05b08cr162:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp50bf05b08cr163:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp50bf05b08cr164:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp50bf05b08cr165:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp50bf05b08cr166:FQ.R:=.le (.mul (0) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr167:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 16))
private noncomputable def lp50bf05b08cr168:FQ.R:=.le (.mul (-13) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr169:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 44)))
private noncomputable def lp50bf05b08cr170:FQ.R:=.le (.v 16) (.mul (16) (.k 8))
private noncomputable def lp50bf05b08cr171:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp50bf05b08cr172:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 46)))
private noncomputable def lp50bf05b08cr173:FQ.R:=.le (.mul (16) (.add (.k 8) (.k 1))) (.v 16)
private noncomputable def lp50bf05b08cr174:FQ.R:=.le (.mul (2) (.add (.neg (.k 44)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6)))
private noncomputable def lp50bf05b08cr175:FQ.R:=.le (.k 128) (.v 17)
private noncomputable def lp50bf05b08cr176:FQ.R:=.le (.v 17) (.v 11)
private noncomputable def lp50bf05b08cr177:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp50bf05b08cr178:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp50bf05b08cr179:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 17))
private noncomputable def lp50bf05b08cr180:FQ.R:=.le (.neg (.v 17)) (.v 14)
private noncomputable def lp50bf05b08cr181:FQ.R:=.le (.mul (-2) (.v 17)) (.v 15)
private noncomputable def lp50bf05b08cr182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 16))
private noncomputable def lp50bf05b08cr183:FQ.R:=.le (.mul (-3) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr184:FQ.R:=.le (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 21))
private noncomputable def lp50bf05b08cr185:FQ.R:=.le (.mul (4) (.add (.k 21) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lp50bf05b08cr186:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp50bf05b08cr187:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp50bf05b08cr188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 16))
private noncomputable def lp50bf05b08cr189:FQ.R:=.le (.mul (-12) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr190:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp50bf05b08cr191:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp50bf05b08cr192:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp50bf05b08cr193:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp50bf05b08cr194:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp50bf05b08cr195:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lp50bf05b08cr196:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp50bf05b08cr197:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 17)) (.mul (3) (.v 6)))
private noncomputable def lp50bf05b08cr198:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp50bf05b08cr199:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def lp50bf05b08cr200:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp50bf05b08cr201:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp50bf05b08cr202:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp50bf05b08cr203:FQ.R:=.le (.mul (7) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp50bf05b08cr204:FQ.R:=.le (.mul (-9) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr205:FQ.R:=.le (.mul (8) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp50bf05b08cr206:FQ.R:=.eq (.v 11) (.mul (2) (.v 16))
private noncomputable def lp50bf05b08cr207:FQ.R:=.le (.mul (-6) (.v 16)) (.v 15)
private noncomputable def lp50bf05b08cr208:FQ.R:=.le (.mul (4) (.v 16)) (.v 11)
private noncomputable def lp50bf05b08cr209:FQ.R:=.le (.sub (.v 18) (.v 17)) (.v 13)
private noncomputable def lp50bf05b08cr210:FQ.R:=.le (.sub (.v 18) (.mul (2) (.v 17))) (.v 14)
private noncomputable def lp50bf05b08cr211:FQ.R:=.le (.v 18) (.v 17)
private noncomputable def lp50bf05b08cr212:FQ.R:=.le (.mul (-10) (.v 17)) (.v 15)
private noncomputable def lp50bf05b08cr213:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp50bf05b08cr214:FQ.R:=.le (.v 18) (.mul (2) (.v 17))
private noncomputable def lp50bf05b08cr215:FQ.R:=.le (.mul (2) (.v 17)) (.v 13)
private noncomputable def lp50bf05b08cr216:FQ.R:=.le (.v 18) (.mul (3) (.v 17))
private noncomputable def lp50bf05b08cr217:FQ.R:=.le (.mul (6) (.v 17)) (.v 15)
private noncomputable def lp50bf05b08cr218:FQ.R:=.le (.k 128) (.v 18)
private noncomputable def lp50bf05b08cr219:FQ.R:=.eq (.v 11) (.v 18)
private noncomputable def lp50bf05b08cr220:FQ.R:=.le (.mul (4) (.v 18)) (.v 13)
private noncomputable def lp50bf05b08cr221:FQ.R:=.le (.mul (3) (.v 18)) (.v 14)
private noncomputable def lp50bf05b08cr222:FQ.R:=.le (.mul (30) (.v 18)) (.v 15)
private noncomputable def lp50bf05b08cr223:FQ.R:=.le (.sub (.v 11) (.v 17)) (.v 8)
private noncomputable def lp50bf05b08cr224:FQ.R:=.le (.mul (2) (.v 17)) (.v 11)
private noncomputable def lp50bf05b08cr225:FQ.R:=.le (.add (.mul (-6) (.v 17)) (.mul (5) (.v 18))) (.v 15)
private noncomputable def lp50bf05b08cr226:FQ.R:=.le (.sub (.v 11) (.v 18)) (.v 8)
private noncomputable def lp50bf05b08cr227:FQ.R:=.le (.sub (.v 19) (.mul (2) (.v 18))) (.v 14)
private noncomputable def lp50bf05b08cr228:FQ.R:=.le (.add (.mul (-6) (.v 18)) (.mul (5) (.v 19))) (.v 15)
private noncomputable def lp50bf05b08cr229:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
private noncomputable def lp50bf05b08cr230:FQ.R:=.eq (.v 11) (.mul (3) (.v 18))
@[reducible] private noncomputable def lp50bf05b08cc0:List FQ.C:=[⟨[lp50bf05b08cr0,lp50bf05b08cr1],[1,1]⟩]
private theorem lp50bf05b08ck0:FQ.allOk 1 lp50bf05b08cc0=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc1:List FQ.C:=[⟨[lp50bf05b08cr2,lp50bf05b08cr3,lp50bf05b08cr4],[1,1,1]⟩,⟨[lp50bf05b08cr5,lp50bf05b08cr6,lp50bf05b08cr7],[1,1,1]⟩]
private theorem lp50bf05b08ck1:FQ.allOk 2 lp50bf05b08cc1=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc2:List FQ.C:=[⟨[lp50bf05b08cr8,lp50bf05b08cr9],[1,1]⟩]
private theorem lp50bf05b08ck2:FQ.allOk 3 lp50bf05b08cc2=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc3:List FQ.C:=[⟨[lp50bf05b08cr10,lp50bf05b08cr11,lp50bf05b08cr12,lp50bf05b08cr13],[1,1,1,1]⟩]
private theorem lp50bf05b08ck3:FQ.allOk 5 lp50bf05b08cc3=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc4:List FQ.C:=[⟨[lp50bf05b08cr2,lp50bf05b08cr14,lp50bf05b08cr15,lp50bf05b08cr16,lp50bf05b08cr17,lp50bf05b08cr18],[2,1,1,1,-3,1]⟩]
private theorem lp50bf05b08ck4:FQ.allOk 6 lp50bf05b08cc4=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc5:List FQ.C:=[⟨[lp50bf05b08cr2,lp50bf05b08cr19,lp50bf05b08cr20,lp50bf05b08cr21,lp50bf05b08cr22,lp50bf05b08cr17,lp50bf05b08cr23,lp50bf05b08cr24],[30,7,16,-8,3,-18,6,10]⟩,⟨[lp50bf05b08cr2,lp50bf05b08cr14,lp50bf05b08cr25,lp50bf05b08cr26,lp50bf05b08cr27,lp50bf05b08cr28,lp50bf05b08cr29,lp50bf05b08cr30],[7,6,8,8,2,3,3,12]⟩]
private theorem lp50bf05b08ck5:FQ.allOk 7 lp50bf05b08cc5=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc6:List FQ.C:=[⟨[lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr31,lp50bf05b08cr32,lp50bf05b08cr33,lp50bf05b08cr34,lp50bf05b08cr35,lp50bf05b08cr36,lp50bf05b08cr37,lp50bf05b08cr38],[1,51,43,2,2,1,1,4,1,1]⟩,⟨[lp50bf05b08cr10,lp50bf05b08cr39,lp50bf05b08cr40,lp50bf05b08cr32,lp50bf05b08cr41,lp50bf05b08cr34,lp50bf05b08cr42,lp50bf05b08cr43,lp50bf05b08cr44,lp50bf05b08cr45],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lp50bf05b08cr10,lp50bf05b08cr39,lp50bf05b08cr40,lp50bf05b08cr32,lp50bf05b08cr41,lp50bf05b08cr34,lp50bf05b08cr42,lp50bf05b08cr43,lp50bf05b08cr44,lp50bf05b08cr46],[14,6,1,2,2,1,2,5,-1,1]⟩]
private theorem lp50bf05b08ck6:FQ.allOk 9 lp50bf05b08cc6=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc7:List FQ.C:=[⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr10,lp50bf05b08cr49,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr55,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr58,lp50bf05b08cr59,lp50bf05b08cr60,lp50bf05b08cr61],[2,2828282494,7904934657,160,418702024,20,279134692,20167574592,3676039337,5954294695,3676039177,5722073664,-4422726652,564821566,190498006,162418416]⟩]
private theorem lp50bf05b08ck7:FQ.allOk 15 lp50bf05b08cc7=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc8:List FQ.C:=[⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr40,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr69,lp50bf05b08cr70,lp50bf05b08cr29],[6,8484847482,1694464698,571494018,23611346954,18743899928,20000006000,60,837404076,46057223208,14445500568,321,2837453055,487255248,6057213008,42833794128,40000009600]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr69,lp50bf05b08cr72,lp50bf05b08cr73],[2,2828282494,564821566,190498006,800,19581303976,418702024,20,279134692,15352407736,4815166856,107,945817685,162418416,15352408336,18796225682,5722074624]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr75,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr76],[2,2828282494,564821566,190498006,12323801032,14937197494,7257502144,7676204168,20,279134692,15352407736,4815166856,107,3028606504,945817685,162418416,17306537880]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr70,lp50bf05b08cr77,lp50bf05b08cr78,lp50bf05b08cr79,lp50bf05b08cr80],[2,2828282494,564821566,190498006,19581303976,418702024,20,279134692,20167574592,107,945817685,162418416,17306537880,18796225682,7676204168,9630333712,15352407536]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr54,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr81,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr69,lp50bf05b08cr82,lp50bf05b08cr72],[2,2828282494,564821566,190498006,19581303176,418702024,20,279134692,30704815472,20167574592,107,800,945817685,162418416,15352407536,5722074624,18796225682]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr82,lp50bf05b08cr83,lp50bf05b08cr77,lp50bf05b08cr79,lp50bf05b08cr80],[2,2828282494,564821566,190498006,19581303976,418702024,20,279134692,20167574592,107,945817685,162418416,5722074624,15352408336,3443817346,9630333712,15352407536]⟩]
private theorem lp50bf05b08ck8:FQ.allOk 16 lp50bf05b08cc8=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc9:List FQ.C:=[⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr85,lp50bf05b08cr66,lp50bf05b08cr75,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr88,lp50bf05b08cr89],[2,2828282494,564821566,190498006,12728257442,33080578646,2721656666,418702024,20,1395673460,1489445421,2888852168,1325983206,22470156144,2435262999,162418416,15143150136,279134692]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr91,lp50bf05b08cr66,lp50bf05b08cr75,lp50bf05b08cr56,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr92],[6,8484847482,1694464698,571494018,1811465178,13666567090,1256106072,60,33914305392,49826102064,3977389104,279134692,7364218771,32102837814,12142919616,10201671505,487255248,33914305392]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr93],[2,2828282494,564821566,190498006,3810380440,7721569010,3489184450,418702024,20,1395673460,15910863158,4256711434,93771961,558455422,14096115384,1039589539,162418416,139567346]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr94,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr95],[2,2828282494,564821566,190498006,2419746065,3810380440,418702024,20,1395673460,19400047608,767526984,93771961,4047639872,6746146429,7349968955,1039589539,162418416,139567346]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr96],[2,2828282494,564821566,190498006,4187021180,3810380440,11908590990,418702024,20,1395673460,20167574592,4047639872,93771961,6838986792,8513421544,1039589539,162418416,139567346]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr97,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr98,lp50bf05b08cr99],[10,14141412470,2824107830,952490030,21757456240,2502668780,38208288470,17645700540,2093510120,100,76762038680,24075834280,468859805,66094708440,5197947695,812092080,54823356,643013374]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr100],[6,8484847482,1694464698,571494018,13956737000,11431141320,35725772970,1256106072,60,2791346920,60502723776,12142919616,281315883,20516960376,25540264632,3118768617,487255248,69783673]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr98,lp50bf05b08cr101,lp50bf05b08cr95],[34,48080802398,9601966622,3238466102,166660636460,132662364230,7117934408,340,342848768064,130219522864,1594123337,146967597984,83318521208,17673022163,2761113072,1953943004,62805308900,418701878]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr101,lp50bf05b08cr96],[2,2828282494,564821566,190498006,5206053900,3534548630,4187021180,418702024,20,18004373348,2163201244,93771961,2651965612,8513421544,1039589539,162418416,1395673460,139567346]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr97,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr98,lp50bf05b08cr99],[250,353535311750,70602695750,23812250750,410686019340,258968612070,609208774720,180053038620,52337753000,2500,1919050967000,601895857000,11721495125,1304248411160,129948692375,20302302000,5722075148,11723843102]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr101,lp50bf05b08cr100],[6,8484847482,1694464698,571494018,14222488240,7812298970,13956737000,1256106072,60,52617446584,7885277192,281315883,6560223376,25540264632,3118768617,487255248,2791346920,69783673]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr55,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr101,lp50bf05b08cr102],[12,16969694964,3388929396,1142988036,18115876648,549092116,33496167840,2512212144,120,95883322872,25122124680,7537752912,562631766,56663223104,6237537234,974510496,2791346920,69783673]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr40,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr103,lp50bf05b08cr65,lp50bf05b08cr85,lp50bf05b08cr55,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr104,lp50bf05b08cr105],[2,2828282494,564821566,190498006,1021969126,418702024,20,17257599556,935095362,2909975036,1600,3810378840,93771961,9909096604,1039589539,162418416,2093509390,139567346]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr95],[2,2828282494,564821566,190498006,5722075148,3810380440,6604658166,4047639872,418702024,20,1395673460,15352407736,4815166856,93771961,14096115384,1039589539,162418416,139567346]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr96],[2,2828282494,564821566,190498006,3810380440,3534548630,4187021180,418702024,20,1395673460,18004373348,2163201244,93771961,2651965612,8513421544,1039589539,162418416,139567346]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr55,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr106,lp50bf05b08cr99],[22,31111107434,6213037226,2095478066,39958195578,2867566826,69085845070,4605722264,220,171947989917,49895330595,6143009642,1031491571,104813024664,11435484929,1786602576,418702038,1116538768]⟩]
private theorem lp50bf05b08ck9:FQ.allOk 17 lp50bf05b08cc9=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc10:List FQ.C:=[⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr100],[6,8484847482,1694464698,571494018,11431141320,7812298970,13956737000,1256106072,60,2791346920,52617446584,7885277192,281315883,6560223376,25540264632,3118768617,487255248,69783673]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr55,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr102],[12,16969694964,3388929396,1142988036,15324529728,549092116,33496167840,2512212144,120,2791346920,95883322872,25122124680,7537752912,562631766,56663223104,6237537234,974510496,69783673]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr40,lp50bf05b08cr84,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr55,lp50bf05b08cr66,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr107,lp50bf05b08cr99],[20,28282824940,5648215660,1904980060,34612760370,10219643260,64898823890,4187020240,200,155269599375,46406146545,3491044030,937719610,99090950040,10395895390,1624184160,418702038,976971422]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr85,lp50bf05b08cr108,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr69,lp50bf05b08cr72,lp50bf05b08cr88,lp50bf05b08cr89],[170,240404011990,48009833110,16192330510,545000161360,943538949640,35589672040,1700,19818189732,19541295440,720871888320,9095,80394503225,13805565360,740413183760,1578137887530,1643895176736,3908259088]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr109,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr72,lp50bf05b08cr110,lp50bf05b08cr104],[3,4242423741,847232349,285747009,22609909266,3831411468,3768225082,4396278118,30,23028611604,418702038,7222750284,4501093813,5919820180,243627624,10609226051,35590047182,18004374610]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr72,lp50bf05b08cr110,lp50bf05b08cr104,lp50bf05b08cr98],[3,4242423741,847232349,285747009,21981856209,10530644076,2930821006,3558874042,30,23028611604,7222750284,4501093813,5919820180,243627624,13958842355,42289279790,18004374610,209351019]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr72,lp50bf05b08cr110,lp50bf05b08cr104,lp50bf05b08cr106],[6,8484847482,1694464698,571494018,43963712418,16874267772,7257315472,8513421544,60,46057223208,14445500568,11444616181,14282068915,487255248,22334990870,91556926880,29030381920,418702038]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr51,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr72,lp50bf05b08cr110,lp50bf05b08cr104,lp50bf05b08cr107],[1,1414141247,282410783,95249003,7327285403,2114541232,1442164822,1651515834,10,7676203868,2407583428,1965589091,2438497880,81209208,2792049505,15026875570,5071009230,69783673]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr116,lp50bf05b08cr117,lp50bf05b08cr118,lp50bf05b08cr119],[2,2828282494,564821566,190498006,26519200146,13907032306,1488656184,1907358208,20,279134692,15352407736,4815166856,15820198307,15372051460,11166792850,3830240665,162418416,11537691920]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr120,lp50bf05b08cr114,lp50bf05b08cr116,lp50bf05b08cr121,lp50bf05b08cr122,lp50bf05b08cr123,lp50bf05b08cr124],[2,564821566,190498006,19856558112,25444724226,1488656184,1907358208,20,279134692,15352407736,4815166856,2828282494,452265722,11166792850,4875049886,6662642034,152002719,162418416]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr103,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr125,lp50bf05b08cr126,lp50bf05b08cr127,lp50bf05b08cr128,lp50bf05b08cr129,lp50bf05b08cr76],[3,4242423741,20000004440,11805673477,2688992433,3317045469,30,418702038,23028611604,3028606504,7222750284,573,6682957531,11554998570,847232349,285747009,243627624,21416897064]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr114,lp50bf05b08cr130,lp50bf05b08cr126,lp50bf05b08cr127,lp50bf05b08cr128,lp50bf05b08cr129,lp50bf05b08cr77,lp50bf05b08cr79,lp50bf05b08cr131],[1,1414141247,1907357688,7138965688,744328092,953679104,10,139567346,10083787296,191,-304005438,3851666190,282410783,95249003,81209208,5583396425,4815166856,5768845960]⟩]
private theorem lp50bf05b08ck10:FQ.allOk 17 lp50bf05b08cc10=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc11:List FQ.C:=[⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr71,lp50bf05b08cr40,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr90,lp50bf05b08cr53,lp50bf05b08cr132,lp50bf05b08cr65,lp50bf05b08cr133,lp50bf05b08cr66,lp50bf05b08cr56,lp50bf05b08cr57,lp50bf05b08cr86,lp50bf05b08cr87,lp50bf05b08cr102],[12,16969694964,3388929396,1142988036,10633885200,36892368340,2512212144,120,2791346920,110286084528,11431141320,10719363024,11431141320,562631766,18171638112,56663223104,6237537234,974510496,69783673]⟩,⟨[lp50bf05b08cr47,lp50bf05b08cr48,lp50bf05b08cr62,lp50bf05b08cr63,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr51,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr134,lp50bf05b08cr66,lp50bf05b08cr67,lp50bf05b08cr68,lp50bf05b08cr69,lp50bf05b08cr72,lp50bf05b08cr92,lp50bf05b08cr135,lp50bf05b08cr136],[2,2828282494,564821566,190498006,19581303976,418702024,20,279134692,15352407736,4815166856,5722074624,107,945817685,162418416,21074482960,18796225682,5722074624,5722074624,5722075424]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr137,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr138,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr118,lp50bf05b08cr139,lp50bf05b08cr140],[1,1414141247,282410783,95249003,7676203648,3076305563,155301599,1519770210,1729121222,10,139567346,10083787296,2163812206,2326326354,2893210349,4584257258,81209208,1891635370,2326326354]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr141,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr138,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr117,lp50bf05b08cr118,lp50bf05b08cr140],[2,2828282494,564821566,190498006,15352407296,7355316224,4985975838,3796194568,4214896592,20,279134692,18257366707,1910207885,1936639314,3705621791,6141897924,945817685,162418416,6922615152]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr142,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr130,lp50bf05b08cr143,lp50bf05b08cr144,lp50bf05b08cr145,lp50bf05b08cr146,lp50bf05b08cr147],[1,1414141247,7676203648,1370119728,744328092,953679104,10,139567346,10083787296,768229569,5583396425,3894261667,7686025730,-304005438,282410783,95249003,2506763194,81209208,2884422980]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr137,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr130,lp50bf05b08cr148,lp50bf05b08cr149,lp50bf05b08cr61,lp50bf05b08cr150,lp50bf05b08cr147],[1,1414141247,7676203648,6953516153,5583396425,744328092,953679104,10,139567346,7676203868,2407583428,2319582920,7686025730,-304005438,2884422980,282410783,95249003,81209208,2884422980]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr142,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr130,lp50bf05b08cr143,lp50bf05b08cr144,lp50bf05b08cr151,lp50bf05b08cr152,lp50bf05b08cr147],[1,1414141247,7676203648,1370119728,744328092,953679104,10,139567346,10083787296,768229569,5583396425,180082607,7686025730,-304005438,282410783,95249003,2506763194,81209208,2884422980]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr120,lp50bf05b08cr114,lp50bf05b08cr116,lp50bf05b08cr130,lp50bf05b08cr143,lp50bf05b08cr144,lp50bf05b08cr153,lp50bf05b08cr154,lp50bf05b08cr147,lp50bf05b08cr155],[1,13259600073,6953516153,744328092,953679104,10,139567346,7676203868,2407583428,1414141247,1121008592,5583396425,-304005438,282410783,95249003,697298361,81209208,2884422980,2100717154]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr55,lp50bf05b08cr114,lp50bf05b08cr130,lp50bf05b08cr156,lp50bf05b08cr144,lp50bf05b08cr153,lp50bf05b08cr154,lp50bf05b08cr157,lp50bf05b08cr158,lp50bf05b08cr159],[4,18796223602,16647271762,2977312368,3814716416,40,558269384,36659110967,3676038217,11908590990,2867373872,-1216021752,11166792850,380996012,2789193444,324836832,1129643132,2005180172,-5656564988]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr103,lp50bf05b08cr65,lp50bf05b08cr120,lp50bf05b08cr114,lp50bf05b08cr125,lp50bf05b08cr144,lp50bf05b08cr154,lp50bf05b08cr157,lp50bf05b08cr158,lp50bf05b08cr160,lp50bf05b08cr76],[3,20000004440,11805673477,2688992433,3317045469,30,418702038,23028611604,3028606504,7222750284,4242423741,1746,6682957531,285747009,243627624,847232349,1503885129,-2091895083,21416897064]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr120,lp50bf05b08cr114,lp50bf05b08cr130,lp50bf05b08cr144,lp50bf05b08cr154,lp50bf05b08cr157,lp50bf05b08cr158,lp50bf05b08cr160,lp50bf05b08cr77,lp50bf05b08cr79,lp50bf05b08cr131],[1,1907357688,7138965688,744328092,953679104,10,139567346,10083787296,1414141247,582,-304005438,95249003,81209208,282410783,501295043,-697298361,5583396425,4815166856,5768845960]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr55,lp50bf05b08cr120,lp50bf05b08cr114,lp50bf05b08cr130,lp50bf05b08cr156,lp50bf05b08cr144,lp50bf05b08cr154,lp50bf05b08cr157,lp50bf05b08cr158,lp50bf05b08cr161],[4,18796223602,16647271762,2977312368,3814716416,40,558269384,36659110967,3676038217,11908590990,2867371544,5578389216,-1216021752,11166792850,380996012,324836832,1129643132,2005180172,2789193444]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr141,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr162,lp50bf05b08cr163,lp50bf05b08cr164,lp50bf05b08cr165,lp50bf05b08cr60,lp50bf05b08cr166],[2,2828282494,190498006,10352405796,1203780318,2315166106,9581300976,20,279134692,15352407736,4815166856,3757368966,6927002832,5000001500,1962762270,-7315167606,1394318927,564821566,162418416]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr162,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr167,lp50bf05b08cr168,lp50bf05b08cr169,lp50bf05b08cr170,lp50bf05b08cr72],[6,8484847482,1694464698,571494018,17166220752,25667570256,15910117800,60,837404076,46057223208,14445500568,8583111936,-15352408336,-7594819532,974510499,487255248,6769296400,4500482923,22056229302]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr142,lp50bf05b08cr116,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr167,lp50bf05b08cr168,lp50bf05b08cr170,lp50bf05b08cr77,lp50bf05b08cr171,lp50bf05b08cr172],[6,8484847482,1694464698,571494018,75910138920,1256106072,60,837404076,60502723776,28891001136,17166226992,-3908259088,15293478964,-3317045469,487255248,14514113515,10331448918,17166223872,21074482960]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr141,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr138,lp50bf05b08cr115,lp50bf05b08cr162,lp50bf05b08cr164,lp50bf05b08cr167,lp50bf05b08cr168,lp50bf05b08cr173],[2,2828282494,564821566,190498006,11137510704,3140419632,771079246,8011091160,20,279134692,18257366707,1910207885,1936639314,6141897924,4214896592,-6922615152,1001766473,162418416,79341519]⟩]
private theorem lp50bf05b08ck11:FQ.allOk 18 lp50bf05b08cc11=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc12:List FQ.C:=[⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr141,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr162,lp50bf05b08cr164,lp50bf05b08cr167,lp50bf05b08cr168,lp50bf05b08cr174],[2,2828282494,564821566,190498006,14277930336,1203780318,4277928376,9581300976,20,279134692,15352407736,4815166856,995297245,8235511012,5000001500,-7969421696,1394318927,162418416,1308508180]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr97,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr85,lp50bf05b08cr175,lp50bf05b08cr176,lp50bf05b08cr177,lp50bf05b08cr178,lp50bf05b08cr179,lp50bf05b08cr60,lp50bf05b08cr180,lp50bf05b08cr181],[2,2828282494,11137510704,3140419632,771079246,8011091160,20,279134692,18257366707,1910207885,1936639314,1619497194,6141897924,4214896592,-6922615152,1001766473,564821566,190498006,162418416]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr141,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr115,lp50bf05b08cr164,lp50bf05b08cr182,lp50bf05b08cr61,lp50bf05b08cr183,lp50bf05b08cr184],[6,8484847482,1694464698,9280640768,23611346954,42833794128,18743899928,20000006000,60,837404076,46057223208,14445500568,12195355099,25781009996,-24445503568,2085884891,571494018,487255248,18388290560]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr54,lp50bf05b08cr142,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr182,lp50bf05b08cr61,lp50bf05b08cr183,lp50bf05b08cr185,lp50bf05b08cr170],[2,2828282494,564821566,26890099216,14277931376,1488656184,1907358208,20,279134692,20167574592,1536459138,11166792850,-5768845960,-3834359540,1290208771,190498006,162418416,5768845960,3668761129]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr141,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr138,lp50bf05b08cr115,lp50bf05b08cr162,lp50bf05b08cr164,lp50bf05b08cr182,lp50bf05b08cr61,lp50bf05b08cr183,lp50bf05b08cr173],[2,2828282494,564821566,11137510704,3140419632,771079246,8011091160,20,279134692,18257366707,1910207885,1936639314,6141897924,4214896592,-6922615152,1001766473,190498006,162418416,80988745]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr137,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr142,lp50bf05b08cr138,lp50bf05b08cr114,lp50bf05b08cr186,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr88,lp50bf05b08cr190],[18,25454542446,1714482054,66012229862,30330495358,3768318216,180,10875220170,16891886986,9604310034,59598374662,174464298140,27767107156,179865089052,-35073258687,5083394094,1461765744,136288351224,2512212228]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr116,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr191,lp50bf05b08cr192,lp50bf05b08cr193],[10,14141412470,952490030,705168851528,332749934718,2093510120,100,76762038680,24075834280,79307044890,426731063128,326589462160,691695586220,-130442119355,2824107830,812092080,201675751920,12491371024,23587068588]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr141,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr186,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr194,lp50bf05b08cr192,lp50bf05b08cr72,lp50bf05b08cr195],[14,19797977458,1333486042,26672663080,2930914168,140,107466854152,33706167992,956876102,8890063564,34713427176,87789926756,-17509486981,3953750962,1136928912,34683068708,976971422,96890511066,9736883364]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr141,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr194,lp50bf05b08cr196,lp50bf05b08cr170,lp50bf05b08cr72,lp50bf05b08cr197],[6,8484847482,571494018,12205728972,41577688056,1256106072,60,46057223208,14445500568,-3908259088,15293478964,-3317045469,1694464698,487255248,29371955964,837404076,2381257162,27016721082,8297473004]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr114,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr192,lp50bf05b08cr77,lp50bf05b08cr171,lp50bf05b08cr79],[2,2828282494,190498006,15352407296,4833749844,418702024,20,20167574592,136696586,2419042864,8885725600,12541418108,-2501355283,564821566,162418416,139567346,-16746676718,1023369404,9630333712]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr141,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr194,lp50bf05b08cr192,lp50bf05b08cr173],[2,2828282494,190498006,5684907608,2245427186,3810380440,418702024,20,15352407736,4815166856,2419042864,4051975756,12541418108,-2501355283,564821566,162418416,4833749844,139567346,136696586]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr186,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr198,lp50bf05b08cr72,lp50bf05b08cr199,lp50bf05b08cr170],[6,8484847482,571494018,47313514564,11431141320,1256106072,60,46057223208,14445500568,15491788844,42288346152,45719534068,-7504065849,1694464698,487255248,418702038,64762717806,12142919616,7685189986]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr141,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr186,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr198,lp50bf05b08cr72,lp50bf05b08cr173],[2,2828282494,190498006,15096564876,1786560504,2023819936,418702024,20,15352407736,4815166856,5838536260,14096115384,12541418108,-2501355283,564821566,162418416,139567346,21587572602,136696586]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr113,lp50bf05b08cr40,lp50bf05b08cr137,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr116,lp50bf05b08cr186,lp50bf05b08cr164,lp50bf05b08cr126,lp50bf05b08cr188,lp50bf05b08cr60,lp50bf05b08cr189,lp50bf05b08cr200,lp50bf05b08cr201],[6,8484847482,571494018,6710265426,20390584676,1256106072,60,46057223208,14445500568,3201436678,42708357796,34752456268,87927428808,59955029684,-11691086229,1694464698,487255248,20516960376,837404076]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr141,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr202,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr186,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr126,lp50bf05b08cr203,lp50bf05b08cr204],[2,2828282494,564821566,190498006,13030869680,407453326,2135572288,418702024,20,15352407736,279134692,4815166856,1164812091,2042402924,4270771176,4800919752,8075263036,1663951207,162418416]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr40,lp50bf05b08cr141,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr53,lp50bf05b08cr202,lp50bf05b08cr65,lp50bf05b08cr114,lp50bf05b08cr186,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr126,lp50bf05b08cr124,lp50bf05b08cr205],[2,2828282494,564821566,190498006,13030869680,407453326,2135572288,418702024,20,15352407736,279134692,4815166856,1854252802,2042402924,4270771176,4800919752,8075263036,162418416,1663951207]⟩]
private theorem lp50bf05b08ck12:FQ.allOk 18 lp50bf05b08cc12=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc13:List FQ.C:=[⟨[lp50bf05b08cr111,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr138,lp50bf05b08cr114,lp50bf05b08cr186,lp50bf05b08cr162,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr206,lp50bf05b08cr159,lp50bf05b08cr207],[6,1694464698,571494018,37089135470,21111994038,12012075804,60,837404076,58737650529,1765073247,8453618214,16003571150,2333995480,6634090938,-8085722712,5349673770,-10882277686,-8484847482,487255248]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr138,lp50bf05b08cr120,lp50bf05b08cr114,lp50bf05b08cr186,lp50bf05b08cr162,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr160,lp50bf05b08cr207],[6,1694464698,571494018,37089135470,21111994038,12012075804,60,837404076,58737650529,1765073247,8453618214,8484847482,18401001354,2333995480,6634090938,-8085722712,5349673770,-10882277686,487255248]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr112,lp50bf05b08cr113,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr14,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr138,lp50bf05b08cr114,lp50bf05b08cr186,lp50bf05b08cr162,lp50bf05b08cr164,lp50bf05b08cr187,lp50bf05b08cr208,lp50bf05b08cr161,lp50bf05b08cr207],[6,1694464698,571494018,37089135470,21111994038,12012075804,60,837404076,58737650529,1765073247,8453618214,37768126522,2333995480,6634090938,-8085722712,5349673770,2397430204,8484847482,487255248]⟩]
private theorem lp50bf05b08ck13:FQ.allOk 18 lp50bf05b08cc13=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc14:List FQ.C:=[⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr97,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr85,lp50bf05b08cr175,lp50bf05b08cr176,lp50bf05b08cr130,lp50bf05b08cr209,lp50bf05b08cr210,lp50bf05b08cr211,lp50bf05b08cr212,lp50bf05b08cr213],[2,2828282494,15352407296,7355316224,4985975838,3796194568,4214896592,20,279134692,18257366707,1910207885,1936639314,2596561970,6141897924,4007065892,564821566,190498006,975334216,162418416,1730653788]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr97,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr85,lp50bf05b08cr175,lp50bf05b08cr176,lp50bf05b08cr130,lp50bf05b08cr214,lp50bf05b08cr215,lp50bf05b08cr61,lp50bf05b08cr181,lp50bf05b08cr213],[2,2828282494,15352407296,7355316224,4985975838,3796194568,4214896592,20,279134692,18257366707,1910207885,1936639314,3485396648,6141897924,4007065892,1730653788,564821566,190498006,162418416,1730653788]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr97,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr65,lp50bf05b08cr85,lp50bf05b08cr175,lp50bf05b08cr176,lp50bf05b08cr130,lp50bf05b08cr209,lp50bf05b08cr210,lp50bf05b08cr216,lp50bf05b08cr217,lp50bf05b08cr213],[2,2828282494,15352407296,7355316224,4985975838,3796194568,4214896592,20,279134692,18257366707,1910207885,1936639314,3244588194,6141897924,4007065892,564821566,190498006,975334216,162418416,1730653788]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr48,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr132,lp50bf05b08cr54,lp50bf05b08cr55,lp50bf05b08cr133,lp50bf05b08cr218,lp50bf05b08cr130,lp50bf05b08cr219,lp50bf05b08cr220,lp50bf05b08cr221,lp50bf05b08cr222,lp50bf05b08cr72,lp50bf05b08cr73],[1,1414141247,2114447820,209351012,10,139567346,10083787296,260,2861036792,7676203648,260,191,-2211363646,3851666190,282410783,95249003,81209208,9398112841,2861037312]⟩,⟨[lp50bf05b08cr111,lp50bf05b08cr74,lp50bf05b08cr10,lp50bf05b08cr97,lp50bf05b08cr14,lp50bf05b08cr64,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr103,lp50bf05b08cr65,lp50bf05b08cr85,lp50bf05b08cr223,lp50bf05b08cr175,lp50bf05b08cr125,lp50bf05b08cr209,lp50bf05b08cr210,lp50bf05b08cr224,lp50bf05b08cr225,lp50bf05b08cr213],[6,42792379168,24024854304,10387147706,5377984866,6634090938,60,837404076,58689911385,3264842720,1812812391,8421792118,8484847482,31739628276,5357630294,1694464698,571494018,22992729990,487255248,4702234956]⟩]
private theorem lp50bf05b08ck14:FQ.allOk 19 lp50bf05b08cc14=true:=by decide +kernel
@[reducible] private noncomputable def lp50bf05b08cc15:List FQ.C:=[⟨[lp50bf05b08cr111,lp50bf05b08cr10,lp50bf05b08cr50,lp50bf05b08cr59,lp50bf05b08cr52,lp50bf05b08cr53,lp50bf05b08cr132,lp50bf05b08cr54,lp50bf05b08cr55,lp50bf05b08cr133,lp50bf05b08cr226,lp50bf05b08cr218,lp50bf05b08cr130,lp50bf05b08cr227,lp50bf05b08cr228,lp50bf05b08cr157,lp50bf05b08cr229,lp50bf05b08cr230,lp50bf05b08cr72,lp50bf05b08cr73],[1,2114447820,209351012,10,139567346,10083787296,260,2861036792,7676203648,260,1414141247,582,-2211363646,95249003,81209208,282410783,501295043,-697298361,9398112841,2861037312]⟩]
private theorem lp50bf05b08ck15:FQ.allOk 20 lp50bf05b08cc15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x136gen71br11 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp50bf05b08ck7 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz av hmin ez ezr erz t0 y0 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb hmin ez ezr t0 y0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz t0 y0 d0x3
   ·rcases h.zero66 with d1x0|d1x0|d1x0|d1x0
    ·exact False.elim (FQ.f1 lp50bf05b08ck0 0 d0x0 d1x0)
    ·exact False.elim (FQ.f3 lp50bf05b08ck2 0 d0x1 d1x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp50bf05b08ck0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp50bf05b08ck2 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz t0 y0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut hmin erz t0 y0 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut yn hmin ezr erz t0 y0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp50bf05b08ck0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp50bf05b08ck2 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un hmin ezr erz t0 y0 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut hmin ezr erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 ut hmin erz t0 y0 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut hmin ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ue hmin erz t0 y0 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 re ut av ue hmin erz t0 y0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f9 lp50bf05b08ck6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw t0 d1x0)
    ·exact False.elim (FQ.f1 lp50bf05b08ck0 0 d0x0 d1x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp50bf05b08ck0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp50bf05b08ck2 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz t0 y0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ue hmin erz t0 y0 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ue hmin erz t0 y0 d2x0
   ·rcases h.zero67 with d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·exact False.elim (FQ.f1 lp50bf05b08ck0 0 d0x0 d1x0)
    ·exact False.elim (FQ.f3 lp50bf05b08ck2 0 d0x1 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin erz t0 y0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz t0 y0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ue hmin erz t0 y0 d0x3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz t0 y0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ue hmin erz t0 y0 d1x0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact False.elim (FQ.f5 lp50bf05b08ck3 0 h.q.hv.1 ez kwz d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos av uk hmin tf y0 d0x0 d2x0 d3x0 d3x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp50bf05b08ck8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin tf y0 d0x0 d1x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ay hmin tf y0 d0x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp50bf05b08ck8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut hmin tf y0 d0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp50bf05b08ck8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin ez tf y0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ut hmin tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ut hmin tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2 d3x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp50bf05b08ck8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin tf y0 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp50bf05b08ck8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos un ut hmin kwz tf y0 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp50bf05b08ck8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin tf y0 d1x0 d1x1 d2x0 d2x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hmin ie gr her z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp50bf05b08ck14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hk lmu xmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp50bf05b08ck14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp50bf05b08ck14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hk lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp50bf05b08ck14 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut hmin hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp50bf05b08ck1 0 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp50bf05b08ck10 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp50bf05b08ck14 4 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut av cm hmin hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hmin ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f2 lp50bf05b08ck1 1 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp50bf05b08ck15 0 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 9 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut cm hmin hs xmu y d1x0 d1x1 d2x0 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp50bf05b08ck1 0 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv xmu y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact False.elim (FQ.f9 lp50bf05b08ck6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lp50bf05b08ck6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-44) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut la high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·rcases splitMultiple53 hgre (by decide) (-46) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 uv ie high.eq g0x0 wax0 wax1 d1x0 d2x0 d2x1 d3x0
       ·exact False.elim (FQ.f7 lp50bf05b08ck5 0 h.q.he.2 hmin hg high.eq wax0 d2x1 d2x3 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hmin hg la high.eq wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitMultiple53 hkpe (by decide) (21) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg high.eq wax0 wax1 wax2 d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz uv av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut hmin ie high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 7 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x2 d0x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d0x3 d2x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lp50bf05b08ck5 1 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0)
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d3x0
     ·exact False.elim (FQ.f6 lp50bf05b08ck4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut hmin lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck12 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp50bf05b08ck13 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x136gen71br11

section ProofsLocalPay71PriceProofF12863x158p0r5
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpef3b8b2b57r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpef3b8b2b57r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpef3b8b2b57r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lpef3b8b2b57r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lpef3b8b2b57r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpef3b8b2b57r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpef3b8b2b57r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpef3b8b2b57r7:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lpef3b8b2b57r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lpef3b8b2b57r9:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lpef3b8b2b57r10:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lpef3b8b2b57r11:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpef3b8b2b57r12:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lpef3b8b2b57r13:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lpef3b8b2b57r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpef3b8b2b57r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpef3b8b2b57r16:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpef3b8b2b57r17:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpef3b8b2b57r18:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpef3b8b2b57r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lpef3b8b2b57r20:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lpef3b8b2b57r21:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpef3b8b2b57r22:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpef3b8b2b57r23:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpef3b8b2b57r24:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpef3b8b2b57r25:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpef3b8b2b57r26:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpef3b8b2b57r27:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpef3b8b2b57r28:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpef3b8b2b57r29:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpef3b8b2b57r30:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpef3b8b2b57r31:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpef3b8b2b57r32:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpef3b8b2b57r33:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpef3b8b2b57r34:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpef3b8b2b57r35:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpef3b8b2b57r36:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lpef3b8b2b57r37:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpef3b8b2b57r38:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpef3b8b2b57r39:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lpef3b8b2b57r40:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lpef3b8b2b57r41:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpef3b8b2b57r42:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lpef3b8b2b57r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def lpef3b8b2b57r44:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpef3b8b2b57r45:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpef3b8b2b57r46:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lpef3b8b2b57r47:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lpef3b8b2b57r48:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (18165849290) (.sub (.v 0) (.v 1))) (.mul (17343362987) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4159282992) (.v 3))) (.mul (12175283068) (.sub (.v 4) (.v 5)))) (.mul (-11700626022) (.v 6))) (.mul (-1336941810) (.sub (.v 7) (.v 5)))) (.mul (2866255865) (.v 8))) (.mul (358006478) (.v 9))) (.mul (548839047) (.v 10))) (.mul (20000000010) (.v 11))) (.mul (638072894) (.v 12))) (.mul (283726417) (.v 13))) (.mul (167117726) (.v 14))) (.k 0)
private noncomputable def lpef3b8b2b57r49:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpef3b8b2b57r50:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpef3b8b2b57r51:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpef3b8b2b57r52:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpef3b8b2b57r53:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpef3b8b2b57r54:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpef3b8b2b57r55:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpef3b8b2b57r56:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpef3b8b2b57r57:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpef3b8b2b57r58:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpef3b8b2b57r59:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpef3b8b2b57r60:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpef3b8b2b57r61:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpef3b8b2b57r62:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpef3b8b2b57r63:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lpef3b8b2b57r64:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lpef3b8b2b57r65:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpef3b8b2b57r66:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpef3b8b2b57r67:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpef3b8b2b57r68:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpef3b8b2b57r69:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpef3b8b2b57r70:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpef3b8b2b57r71:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpef3b8b2b57r72:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 2)))
private noncomputable def lpef3b8b2b57r73:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpef3b8b2b57r74:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpef3b8b2b57r75:FQ.R:=.le (.mul (128) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpef3b8b2b57r76:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpef3b8b2b57r77:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpef3b8b2b57r78:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpef3b8b2b57r79:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpef3b8b2b57r80:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpef3b8b2b57r81:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpef3b8b2b57r82:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpef3b8b2b57r83:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpef3b8b2b57r84:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpef3b8b2b57r85:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lpef3b8b2b57r86:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpef3b8b2b57r87:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpef3b8b2b57r88:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpef3b8b2b57r89:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpef3b8b2b57r90:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpef3b8b2b57r91:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpef3b8b2b57r92:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpef3b8b2b57r93:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpef3b8b2b57r94:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpef3b8b2b57r95:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpef3b8b2b57r96:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpef3b8b2b57r97:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpef3b8b2b57r98:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpef3b8b2b57r99:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpef3b8b2b57r100:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpef3b8b2b57r101:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpef3b8b2b57r102:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpef3b8b2b57r103:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpef3b8b2b57r104:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpef3b8b2b57r105:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpef3b8b2b57r106:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpef3b8b2b57r107:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpef3b8b2b57r108:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpef3b8b2b57r109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpef3b8b2b57r110:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpef3b8b2b57r111:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpef3b8b2b57r112:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpef3b8b2b57r113:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpef3b8b2b57r114:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpef3b8b2b57r115:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpef3b8b2b57r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpef3b8b2b57r117:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpef3b8b2b57r118:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpef3b8b2b57r119:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpef3b8b2b57r120:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpef3b8b2b57r121:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpef3b8b2b57r122:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpef3b8b2b57r123:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpef3b8b2b57r124:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpef3b8b2b57r125:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpef3b8b2b57r126:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpef3b8b2b57r127:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lpef3b8b2b57r128:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (18165849290) (.sub (.v 0) (.v 1))) (.mul (17343362987) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4159282992) (.v 3))) (.mul (12175283068) (.sub (.v 4) (.v 5)))) (.mul (-11700626022) (.v 6))) (.mul (-1336941810) (.sub (.v 7) (.v 5)))) (.mul (2866255865) (.v 8))) (.mul (20000000120) (.v 6))) (.mul (358006478) (.v 9))) (.mul (548839047) (.v 10))) (.mul (-8417002416) (.v 11))) (.mul (20000000010) (.v 12))) (.mul (638072894) (.v 13))) (.mul (283726417) (.v 14))) (.mul (167117726) (.v 15))) (.k 0)
private noncomputable def lpef3b8b2b57r129:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lpef3b8b2b57r130:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lpef3b8b2b57r131:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpef3b8b2b57r132:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lpef3b8b2b57r133:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lpef3b8b2b57r134:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpef3b8b2b57r135:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lpef3b8b2b57r136:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpef3b8b2b57r137:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpef3b8b2b57r138:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpef3b8b2b57r139:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpef3b8b2b57r140:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r141:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpef3b8b2b57r142:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpef3b8b2b57r143:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpef3b8b2b57r144:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lpef3b8b2b57r145:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lpef3b8b2b57r146:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lpef3b8b2b57r147:FQ.R:=.le (.mul (30) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r148:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lpef3b8b2b57r149:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r150:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lpef3b8b2b57r151:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def lpef3b8b2b57r152:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpef3b8b2b57r153:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpef3b8b2b57r154:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lpef3b8b2b57r155:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpef3b8b2b57r156:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lpef3b8b2b57r157:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lpef3b8b2b57r158:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r159:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpef3b8b2b57r160:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lpef3b8b2b57r161:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lpef3b8b2b57r162:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r163:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lpef3b8b2b57r164:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lpef3b8b2b57r165:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r166:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lpef3b8b2b57r167:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lpef3b8b2b57r168:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lpef3b8b2b57r169:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lpef3b8b2b57r170:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lpef3b8b2b57r171:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpef3b8b2b57r172:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpef3b8b2b57r173:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpef3b8b2b57r174:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lpef3b8b2b57r175:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpef3b8b2b57r176:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lpef3b8b2b57r177:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpef3b8b2b57r178:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpef3b8b2b57r179:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpef3b8b2b57r180:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lpef3b8b2b57r181:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lpef3b8b2b57r183:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r184:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def lpef3b8b2b57r185:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpef3b8b2b57r186:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lpef3b8b2b57r187:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lpef3b8b2b57r188:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lpef3b8b2b57r189:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lpef3b8b2b57r190:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def lpef3b8b2b57r191:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpef3b8b2b57r192:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpef3b8b2b57r193:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpef3b8b2b57r194:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpef3b8b2b57r195:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpef3b8b2b57r196:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lpef3b8b2b57r197:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r198:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpef3b8b2b57r199:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lpef3b8b2b57r200:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 42))
private noncomputable def lpef3b8b2b57r201:FQ.R:=.le (.v 9) (.k 146)
private noncomputable def lpef3b8b2b57r202:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpef3b8b2b57r203:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpef3b8b2b57r204:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def lpef3b8b2b57r205:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def lpef3b8b2b57r206:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def lpef3b8b2b57r207:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpef3b8b2b57r208:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpef3b8b2b57r209:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lpef3b8b2b57r210:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpef3b8b2b57r211:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpef3b8b2b57r212:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def lpef3b8b2b57r213:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def lpef3b8b2b57r214:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpef3b8b2b57r215:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpef3b8b2b57r216:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpef3b8b2b57r217:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpef3b8b2b57r218:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpef3b8b2b57r219:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r220:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpef3b8b2b57r221:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lpef3b8b2b57r222:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lpef3b8b2b57r223:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lpef3b8b2b57r224:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpef3b8b2b57r225:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lpef3b8b2b57r226:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpef3b8b2b57r227:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lpef3b8b2b57r228:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lpef3b8b2b57r229:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lpef3b8b2b57r230:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lpef3b8b2b57r231:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpef3b8b2b57c0:List FQ.C:=[⟨[lpef3b8b2b57r0,lpef3b8b2b57r1],[1,1]⟩,⟨[lpef3b8b2b57r1,lpef3b8b2b57r0],[1,1]⟩,⟨[lpef3b8b2b57r2,lpef3b8b2b57r3],[1,1]⟩]
private theorem lpef3b8b2b57k0:FQ.allOk 1 lpef3b8b2b57c0=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c1:List FQ.C:=[⟨[lpef3b8b2b57r1,lpef3b8b2b57r4,lpef3b8b2b57r5],[1,2,1]⟩,⟨[lpef3b8b2b57r6,lpef3b8b2b57r7,lpef3b8b2b57r8],[2,1,1]⟩,⟨[lpef3b8b2b57r9,lpef3b8b2b57r10,lpef3b8b2b57r11],[2,1,1]⟩,⟨[lpef3b8b2b57r6,lpef3b8b2b57r12,lpef3b8b2b57r13],[2,1,1]⟩]
private theorem lpef3b8b2b57k1:FQ.allOk 2 lpef3b8b2b57c1=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c2:List FQ.C:=[⟨[lpef3b8b2b57r14,lpef3b8b2b57r15],[1,1]⟩]
private theorem lpef3b8b2b57k2:FQ.allOk 3 lpef3b8b2b57c2=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c3:List FQ.C:=[⟨[lpef3b8b2b57r16,lpef3b8b2b57r17,lpef3b8b2b57r18,lpef3b8b2b57r19,lpef3b8b2b57r20],[4,4,4,1,4]⟩,⟨[lpef3b8b2b57r6,lpef3b8b2b57r21,lpef3b8b2b57r22,lpef3b8b2b57r23,lpef3b8b2b57r24,lpef3b8b2b57r25],[2,1,1,1,-3,1]⟩]
private theorem lpef3b8b2b57k3:FQ.allOk 6 lpef3b8b2b57c3=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c4:List FQ.C:=[⟨[lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r26,lpef3b8b2b57r27,lpef3b8b2b57r28,lpef3b8b2b57r29,lpef3b8b2b57r30,lpef3b8b2b57r31,lpef3b8b2b57r32],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpef3b8b2b57r16,lpef3b8b2b57r33,lpef3b8b2b57r34,lpef3b8b2b57r27,lpef3b8b2b57r35,lpef3b8b2b57r36,lpef3b8b2b57r37,lpef3b8b2b57r38,lpef3b8b2b57r39],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpef3b8b2b57r16,lpef3b8b2b57r33,lpef3b8b2b57r34,lpef3b8b2b57r27,lpef3b8b2b57r35,lpef3b8b2b57r36,lpef3b8b2b57r37,lpef3b8b2b57r38,lpef3b8b2b57r40],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpef3b8b2b57k4:FQ.allOk 8 lpef3b8b2b57c4=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c5:List FQ.C:=[⟨[lpef3b8b2b57r6,lpef3b8b2b57r21,lpef3b8b2b57r26,lpef3b8b2b57r41,lpef3b8b2b57r42,lpef3b8b2b57r43,lpef3b8b2b57r44,lpef3b8b2b57r45,lpef3b8b2b57r46,lpef3b8b2b57r47],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpef3b8b2b57k5:FQ.allOk 9 lpef3b8b2b57c5=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c6:List FQ.C:=[⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r55,lpef3b8b2b57r56,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r59,lpef3b8b2b57r60,lpef3b8b2b57r61,lpef3b8b2b57r62],[1,2866255865,474657046,5512570625,822486303,20000000010,358006478,548839047,4503773698,6334567560,4503773698,1336941810,4159282992,638072894,283726417,167117726]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r65,lpef3b8b2b57r16,lpef3b8b2b57r66,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r68,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r71,lpef3b8b2b57r72],[1,2866255865,638072894,283726417,11700626022,1008796927,5496224802,822486303,20000000010,358006478,5419170629,10838341258,167117726,19999997000,4870331582,1205525781]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r16,lpef3b8b2b57r66,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r71,lpef3b8b2b57r74,lpef3b8b2b57r75],[2,5732511730,1276145788,567452834,25339248976,5818741020,79596922,1724569528,40000000020,716012956,10838341258,334235452,33101715888,9740663164,23401252044,3439261449]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r65,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r76,lpef3b8b2b57r68,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r77,lpef3b8b2b57r78,lpef3b8b2b57r72],[1,2866255865,638072894,283726417,11699834318,1009588631,1832074934,20000000010,358006478,791704,12670416192,167117726,12670905560,9740663164,548839047,1205525781]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r68,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r77,lpef3b8b2b57r74,lpef3b8b2b57r78,lpef3b8b2b57r75],[2,5732511730,1276145788,567452834,23399668636,2019177262,3664149868,40000000020,716012956,1939580340,334235452,25343394528,19481326328,23401252044,1097678094,3439261449]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r65,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r79,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r80,lpef3b8b2b57r74,lpef3b8b2b57r81,lpef3b8b2b57r82],[1,2866255865,638072894,283726417,6878522898,5830900051,822486303,20000000010,358006478,11512462936,167117726,19999997000,1771799772,4822103124,6016238134,548839047]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r65,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r83,lpef3b8b2b57r79,lpef3b8b2b57r68,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r84,lpef3b8b2b57r72],[1,2866255865,638072894,283726417,11700626022,1008796927,822486303,20000000010,358006478,4244438362,5496224802,10838341258,167117726,19999997000,548839047,1205525781]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r65,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r83,lpef3b8b2b57r79,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r74,lpef3b8b2b57r84,lpef3b8b2b57r75],[2,5732511730,1276145788,567452834,1724569528,23694276370,1644972606,40000000020,716012956,8488876724,10992449604,334235452,39999994000,21676682516,1097678094,3008119067]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r85,lpef3b8b2b57r69,lpef3b8b2b57r86,lpef3b8b2b57r87,lpef3b8b2b57r77,lpef3b8b2b57r88,lpef3b8b2b57r81],[1,2866255865,638072894,283726417,17343362987,822486303,20000000010,358006478,548839047,1205525781,167117726,19999997000,8167283030,10838341258,11700626022,19005624288]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r59,lpef3b8b2b57r85,lpef3b8b2b57r69,lpef3b8b2b57r86,lpef3b8b2b57r77,lpef3b8b2b57r88,lpef3b8b2b57r89],[1,2866255865,638072894,283726417,11847138185,822486303,20000000010,358006478,548839047,5496224802,1205525781,167117726,-1830793862,10838341258,11700626022,10838341258]⟩]
private theorem lpef3b8b2b57k6:FQ.allOk 15 lpef3b8b2b57c6=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c7:List FQ.C:=[⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r92,lpef3b8b2b57r76,lpef3b8b2b57r57,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r95],[6,17197535190,3828437364,1702358502,31226213083,3499257403,4934917818,120000000060,75938126172,18241088725,716012956,82859956430,18570012785,23359228387,1002706356,32132365387,75938126172]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r54,lpef3b8b2b57r55,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r96,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r97,lpef3b8b2b57r98],[1,2866255865,638072894,283726417,984421063,748937367,822486303,20000000010,548839047,3678211698,7258276478,4531754412,11704664730,1325793604,167117726,179003239,1790032390]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r100],[1,2866255865,638072894,283726417,13485955070,9933871527,1041095023,3678211698,822486303,20000000010,1790032390,5419170629,16236419142,1325793604,167117726,4870331582,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r101,lpef3b8b2b57r102],[20,57325117300,12761457880,5674528340,73389392960,105869450740,16449726060,400000000200,56622548260,48265433300,60117979280,139881990720,26515872080,3342354520,37288652360,1041095023,2538969757]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r103,lpef3b8b2b57r104],[1,2866255865,638072894,283726417,8115857900,2773741967,1041095023,4573227893,822486303,20000000010,5419170629,10866321972,1325793604,167117726,4870331582,2685048585,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r105],[6,17197535190,3828437364,1702358502,22473597599,6246570138,41130690429,4934917818,120000000060,7160129560,30096055335,2418968439,54457737492,7954761624,1002706356,26803021053,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r106],[12,34395070380,7656874728,3404717004,54429517440,18964644484,12493140276,87099317736,9869835636,240000000120,7160129560,65030047548,123235734104,15909523248,2005412712,58443978984,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r34,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r107,lpef3b8b2b57r98],[1,2866255865,638072894,283726417,13485955070,748937367,8892776504,7258276478,822486303,20000000010,5419170629,16236419142,1325793604,167117726,4870331582,179003239,1790032390]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r100],[1,2866255865,638072894,283726417,14527050093,9933871527,3678211698,822486303,20000000010,1790032390,5419170629,1041095023,16236419142,1325793604,167117726,4870331582,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r54,lpef3b8b2b57r55,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r96,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r103,lpef3b8b2b57r108,lpef3b8b2b57r104],[20,57325117300,12761457880,5674528340,98141412525,16449726060,400000000200,10976780940,70271792860,143519309010,56480660990,140023877990,26515872080,3342354520,22468121010,1041095023,2538969757]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r109,lpef3b8b2b57r98],[1,2866255865,638072894,283726417,3669469648,748937367,9914632340,822486303,20000000010,4495461711,923708918,9076289582,1325793604,167117726,3946622664,179003239,1790032390]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r102],[2,5732511730,1276145788,567452834,8380034319,13710230143,1644972606,40000000020,3580064780,10032018445,2082190046,806322813,18152579164,2651587208,334235452,8934340351,358006478]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r103,lpef3b8b2b57r108,lpef3b8b2b57r104],[20,57325117300,12761457880,5674528340,98141412525,140023877990,16449726060,400000000200,104887981560,3495431020,196504538980,26515872080,3342354520,93911200620,22468121010,1041095023,2538969757]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r105],[6,17197535190,3828437364,1702358502,28720167737,41130690429,4934917818,120000000060,7160129560,30096055335,6246570138,2418968439,54457737492,7954761624,1002706356,26803021053,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r106],[12,34395070380,7656874728,3404717004,66922657716,18964644484,87099317736,9869835636,240000000120,7160129560,65030047548,12493140276,123235734104,15909523248,2005412712,58443978984,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r110,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r108,lpef3b8b2b57r111],[10,28662558650,6380728940,2837264170,33479218575,771490630,78726793360,8224863030,200000000100,46634087870,5038412280,97480778860,13257936040,1671177260,41145697400,811042657,978989733]⟩]
private theorem lpef3b8b2b57k7:FQ.allOk 16 lpef3b8b2b57c7=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c8:List FQ.C:=[⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r112,lpef3b8b2b57r98],[6,17197535190,3828437364,1702358502,25596882668,913559422,52327664480,4934917818,120000000060,26972770266,5542253508,54457737492,7954761624,1002706356,23679735984,179003239,7160129560]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r113],[12,34395070380,7656874728,3404717004,66922657716,18964644484,87099317736,9869835636,240000000120,7160129560,65030047548,12493140276,123235734104,15909523248,2005412712,58443978984,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r103,lpef3b8b2b57r114],[1,2866255865,638072894,283726417,1101807168,2773741967,4573227893,822486303,20000000010,5419170629,1041095023,10866321972,1325793604,167117726,4870331582,2685048585,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r96,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r101,lpef3b8b2b57r102],[20,57325117300,12761457880,5674528340,39376852980,16449726060,400000000200,56622548260,126610577040,108383412580,139881990720,26515872080,3342354520,97406631640,399999940000,1041095023,2538969757]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r116,lpef3b8b2b57r104],[11,31528814515,7018801834,3120990587,59738902465,14400870127,6081948083,79841041258,9047349333,220000000110,59610876919,114159444522,14583729644,1838294986,53573647402,537009717,1432025912]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r99,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r105],[6,17197535190,3828437364,1702358502,63604288028,6246570138,4934917818,120000000060,7160129560,43549658868,32515023774,54457737492,7954761624,1002706356,29221989492,4837936878,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r106],[12,34395070380,7656874728,3404717004,141528835176,18964644484,12493140276,9869835636,240000000120,7160129560,87099317736,65030047548,123235734104,15909523248,2005412712,58443978984,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r109,lpef3b8b2b57r98],[1,2866255865,638072894,283726417,2745760730,748937367,10838341258,822486303,20000000010,5419170629,9076289582,1325793604,167117726,4870331582,1847417836,179003239,1790032390]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r96,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r100],[1,2866255865,638072894,283726417,1041095023,927747626,822486303,20000000010,1790032390,2750464072,5419170629,16236419142,1325793604,167117726,4870331582,22538966757,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r102],[1,2866255865,638072894,283726417,2745760730,1041095023,7258276478,822486303,20000000010,1790032390,5419170629,9076289582,1325793604,167117726,4870331582,806322813,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r105],[6,17197535190,3828437364,1702358502,20054629160,6246570138,43549658868,4934917818,120000000060,7160129560,32515023774,54457737492,7954761624,1002706356,29221989492,4837936878,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r116,lpef3b8b2b57r111],[11,31528814515,7018801834,3120990587,59738902465,14400870127,6081948083,79841041258,9047349333,220000000110,59610876919,114159444522,14583729644,1838294986,53573647402,537009717,1432025912]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r112,lpef3b8b2b57r98],[6,17197535190,3828437364,1702358502,20054629160,913559422,57869917988,4934917818,120000000060,32515023774,54457737492,7954761624,1002706356,29221989492,11084507016,179003239,7160129560]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r100],[1,2866255865,638072894,283726417,17164166768,9933871527,1041095023,822486303,20000000010,1790032390,3678211698,5419170629,16236419142,1325793604,167117726,4870331582,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r113],[12,34395070380,7656874728,3404717004,54429517440,18964644484,12493140276,87099317736,9869835636,240000000120,7160129560,65030047548,123235734104,15909523248,2005412712,58443978984,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r92,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r116,lpef3b8b2b57r86,lpef3b8b2b57r117,lpef3b8b2b57r77,lpef3b8b2b57r88,lpef3b8b2b57r118],[50,143312793250,31903644700,14186320850,330446281618,41124315150,1000000000500,1747989846,57549730970,8355886300,14509803954,6328177181,999999850000,506254174480,562892941052,553390415195,1322982477480]⟩]
private theorem lpef3b8b2b57k8:FQ.allOk 16 lpef3b8b2b57c8=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c9:List FQ.C:=[⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r96,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r119,lpef3b8b2b57r70,lpef3b8b2b57r104],[10,28662558650,6380728940,2837264170,10410950230,20912686795,8224863030,200000000100,51670077985,54191706290,108663219720,13257936040,1671177260,48703315820,537009717,189589019770,1253022673]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r70,lpef3b8b2b57r105],[6,17197535190,3828437364,1702358502,69850858166,4934917818,120000000060,7160129560,43549658868,32515023774,6246570138,54457737492,7954761624,1002706356,29221989492,4837936878,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r106],[12,34395070380,7656874728,3404717004,154021975452,18964644484,9869835636,240000000120,7160129560,87099317736,65030047548,12493140276,123235734104,15909523248,2005412712,58443978984,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r119,lpef3b8b2b57r104],[10,28662558650,6380728940,2837264170,56993141735,27737419670,10410950230,72582764780,8224863030,200000000100,54191706290,108663219720,13257936040,1671177260,48703315820,537009717,1253022673]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r99,lpef3b8b2b57r90,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r67,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r119,lpef3b8b2b57r111],[10,28662558650,6380728940,2837264170,56993141735,27737419670,10410950230,72582764780,8224863030,200000000100,54191706290,108663219720,13257936040,1671177260,48703315820,537009717,1253022673]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r91,lpef3b8b2b57r115,lpef3b8b2b57r67,lpef3b8b2b57r76,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r71,lpef3b8b2b57r100],[1,2866255865,638072894,283726417,18205261791,9933871527,822486303,20000000010,1790032390,3678211698,5419170629,1041095023,16236419142,1325793604,167117726,4870331582,179003239]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r54,lpef3b8b2b57r92,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r119,lpef3b8b2b57r86,lpef3b8b2b57r117,lpef3b8b2b57r77,lpef3b8b2b57r88,lpef3b8b2b57r118],[120,343950703800,76568747280,34047170040,1025947996144,98698356360,2400000001200,25926971448,1663904758,150775708690,20054127120,18984531543,2399999640000,1328917208010,1320567808056,1309152464925,3478910450640]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r90,lpef3b8b2b57r120,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r121,lpef3b8b2b57r122,lpef3b8b2b57r57,lpef3b8b2b57r58,lpef3b8b2b57r93,lpef3b8b2b57r94,lpef3b8b2b57r123],[4,11465023460,2552291576,1134905668,38445400720,83241057416,9911349351,3627382100,3289945212,80000000040,883186865,2825448981,16107038300,65513484408,5397809056,668470904,548839047]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r65,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r79,lpef3b8b2b57r85,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r123,lpef3b8b2b57r80,lpef3b8b2b57r124,lpef3b8b2b57r74,lpef3b8b2b57r125],[2,5732511730,1276145788,567452834,12464763868,15102120898,1644972606,40000000020,53953226964,571945713,334235452,39999994000,716012956,39436674008,3580064780,7356423396,1766373730]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r65,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r83,lpef3b8b2b57r68,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r123,lpef3b8b2b57r124,lpef3b8b2b57r126,lpef3b8b2b57r127,lpef3b8b2b57r72],[1,2866255865,638072894,283726417,9910593632,3872848751,822486303,20000000010,9024650208,30654825180,167117726,19999997000,358006478,1790032390,26976613482,883186865,1205525781]⟩,⟨[lpef3b8b2b57r48,lpef3b8b2b57r49,lpef3b8b2b57r63,lpef3b8b2b57r64,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r52,lpef3b8b2b57r83,lpef3b8b2b57r68,lpef3b8b2b57r69,lpef3b8b2b57r70,lpef3b8b2b57r123,lpef3b8b2b57r124,lpef3b8b2b57r74,lpef3b8b2b57r126,lpef3b8b2b57r127,lpef3b8b2b57r75],[1,2866255865,638072894,283726417,13783442383,822486303,20000000010,9024650208,20744231548,167117726,19999997000,358006478,1790032390,9910593632,26976613482,883186865,1272122627]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r131,lpef3b8b2b57r132,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r85,lpef3b8b2b57r135,lpef3b8b2b57r71,lpef3b8b2b57r136],[1,638072894,283726417,8298582394,1009588631,1832074934,20000000010,358006478,3233009046,4372323166,2866255865,19790085833,8299374098,4373129829,167117726,2684169999,12670416192]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r83,lpef3b8b2b57r132,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r85,lpef3b8b2b57r135,lpef3b8b2b57r137,lpef3b8b2b57r70,lpef3b8b2b57r136],[1,638072894,283726417,8298582394,1009588631,1832074934,20000000010,358006478,10838341258,2866255865,19790085833,791704,4373129829,167117726,548839047,12670905560,12670416192]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r131,lpef3b8b2b57r132,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r138,lpef3b8b2b57r139,lpef3b8b2b57r140],[1,638072894,283726417,5368339998,15600658588,1009588631,1832074934,20000000010,358006478,548839047,9740663164,2866255865,7119669641,2931034100,12670416192,123783281,167117726]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r141,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r122,lpef3b8b2b57r142,lpef3b8b2b57r143,lpef3b8b2b57r144,lpef3b8b2b57r145,lpef3b8b2b57r146,lpef3b8b2b57r147],[5,14331279325,41496870490,36252269295,915396931,3217149293,7329580808,100000000050,1790032390,2744195235,27095853145,-2475665620,35340830884,42085012080,3190364470,1418632085,835588630]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r34,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r134,lpef3b8b2b57r144,lpef3b8b2b57r148,lpef3b8b2b57r62,lpef3b8b2b57r149,lpef3b8b2b57r150,lpef3b8b2b57r77,lpef3b8b2b57r151],[6,17197535190,3828437364,141518049692,47995528958,52930446776,120000000060,2148038868,3293034282,49796244588,50502014496,-11227198979,1702358502,1002706356,117960494324,65030047548,125813991516]⟩]
private theorem lpef3b8b2b57k9:FQ.allOk 16 lpef3b8b2b57c9=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c10:List FQ.C:=[⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r55,lpef3b8b2b57r152,lpef3b8b2b57r132,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r135,lpef3b8b2b57r153,lpef3b8b2b57r154],[5,3190364470,1418632085,33076575646,24112962460,12896256223,17008687738,100000000050,1790032390,2744195235,16443111322,23544939204,14331279325,67557176893,8420294844,835588630,24110515620,23544939204]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r155,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r152,lpef3b8b2b57r132,lpef3b8b2b57r133,lpef3b8b2b57r85,lpef3b8b2b57r135,lpef3b8b2b57r71,lpef3b8b2b57r154],[5,3190364470,1418632085,41496870490,25336873864,25334427024,17718359347,21830790862,100000000050,1790032390,8080620817,12676821552,14331279325,48268764397,6027628905,835588630,5336425582,38011248576]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r155,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r152,lpef3b8b2b57r132,lpef3b8b2b57r133,lpef3b8b2b57r135,lpef3b8b2b57r137,lpef3b8b2b57r70,lpef3b8b2b57r153,lpef3b8b2b57r154],[15,9571093410,4255896255,124490611470,47078002848,16443111322,38688768669,51026063214,300000000150,5370097170,54191706290,42993837975,202671530679,2506765890,8232585705,41703995854,72331546860,70634817612]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r34,lpef3b8b2b57r155,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r152,lpef3b8b2b57r132,lpef3b8b2b57r133,lpef3b8b2b57r85,lpef3b8b2b57r135,lpef3b8b2b57r137,lpef3b8b2b57r154],[15,9571093410,4255896255,124490611470,76010621592,16161241634,59842039438,53155078041,65492372586,300000000150,5370097170,54191706290,42993837975,144806293191,18082886715,2506765890,8232585705,114033745728]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r131,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r142,lpef3b8b2b57r61,lpef3b8b2b57r156,lpef3b8b2b57r157,lpef3b8b2b57r158,lpef3b8b2b57r159],[1,2866255865,5368339998,2930242396,1009588631,1832074934,20000000010,358006478,548839047,9740663164,16923829968,2931034100,-495133124,638072894,283726417,6335208096,167117726,6335208096]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r131,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r142,lpef3b8b2b57r160,lpef3b8b2b57r161,lpef3b8b2b57r62,lpef3b8b2b57r162,lpef3b8b2b57r159],[1,2866255865,5368339998,2930242396,1009588631,1832074934,20000000010,358006478,548839047,9740663164,16923829968,2931034100,-495133124,6335208096,638072894,283726417,167117726,6335208096]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r131,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r142,lpef3b8b2b57r163,lpef3b8b2b57r161,lpef3b8b2b57r164,lpef3b8b2b57r165,lpef3b8b2b57r159],[1,2866255865,5368339998,2930242396,1009588631,1832074934,20000000010,358006478,548839047,9740663164,16923829968,2931034100,-495133124,6335208096,638072894,283726417,167117726,6335208096]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r83,lpef3b8b2b57r67,lpef3b8b2b57r131,lpef3b8b2b57r132,lpef3b8b2b57r134,lpef3b8b2b57r142,lpef3b8b2b57r166,lpef3b8b2b57r167,lpef3b8b2b57r168,lpef3b8b2b57r169,lpef3b8b2b57r159,lpef3b8b2b57r170],[1,8298582394,1009588631,1832074934,20000000010,358006478,5368339998,548839047,4372323166,2866255865,8299374098,-495133124,638072894,283726417,1478805213,167117726,6335208096,4577820155]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r141,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r122,lpef3b8b2b57r142,lpef3b8b2b57r143,lpef3b8b2b57r167,lpef3b8b2b57r168,lpef3b8b2b57r169,lpef3b8b2b57r171,lpef3b8b2b57r172,lpef3b8b2b57r173],[5,41496870490,36252269295,915396931,3217149293,7329580808,100000000050,1790032390,2744195235,27095853145,-2475665620,35340830884,1418632085,7394026065,835588630,3190364470,5596575235,-14331279325]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r141,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r122,lpef3b8b2b57r142,lpef3b8b2b57r143,lpef3b8b2b57r167,lpef3b8b2b57r169,lpef3b8b2b57r171,lpef3b8b2b57r172,lpef3b8b2b57r174,lpef3b8b2b57r175],[15,124490611470,108756807885,2746190793,9651447879,21988742424,300000000150,5370097170,8232585705,81287559435,-7426996860,106022492652,4255896255,2506765890,9571093410,16789725705,-7850798870,14331279325]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r79,lpef3b8b2b57r122,lpef3b8b2b57r132,lpef3b8b2b57r134,lpef3b8b2b57r142,lpef3b8b2b57r143,lpef3b8b2b57r167,lpef3b8b2b57r169,lpef3b8b2b57r171,lpef3b8b2b57r172,lpef3b8b2b57r176],[1,5731621252,12292671850,822486303,20000000010,358006478,548839047,5496224802,2122219181,1387450652,2567752846,1336941810,8716122077,283726417,167117726,638072894,1119315047,1478805213]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r34,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r152,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r177,lpef3b8b2b57r178,lpef3b8b2b57r179,lpef3b8b2b57r180,lpef3b8b2b57r61,lpef3b8b2b57r181],[3,8598767595,851179251,100249148427,43747224896,6715762971,60000000030,1074019434,1646517141,9740663164,33729239914,44647582711,19749460417,33416872177,-29490123581,10113149450,1914218682,501353178]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r34,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r55,lpef3b8b2b57r152,lpef3b8b2b57r133,lpef3b8b2b57r177,lpef3b8b2b57r179,lpef3b8b2b57r182,lpef3b8b2b57r183,lpef3b8b2b57r184],[8,22930046920,5104583152,2269811336,133663573764,42154875396,47857262680,160000000080,2864051824,4390712376,214731748228,100479492764,134500469340,438751570,-100918244334,15829441141,1336941808,66833744354]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r152,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r182,lpef3b8b2b57r183,lpef3b8b2b57r185],[9,25796302785,5742656046,2553537753,94164163562,130665264128,18826960843,26229337570,180000000090,3222058302,4939551423,29221989492,45860633228,-29221989492,17309042760,3756282053,1504059534,65330429908]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r34,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r67,lpef3b8b2b57r152,lpef3b8b2b57r133,lpef3b8b2b57r177,lpef3b8b2b57r179,lpef3b8b2b57r186,lpef3b8b2b57r61,lpef3b8b2b57r156,lpef3b8b2b57r162],[15,42993837975,189821041378,10680191684,10672851164,118485507949,161942678,300000000150,5370097170,8232585705,48703315820,101812455216,65330429908,-114033745728,17148875073,9571093410,4255896255,2506765890]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r34,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r55,lpef3b8b2b57r152,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r148,lpef3b8b2b57r62,lpef3b8b2b57r149,lpef3b8b2b57r187],[3,8598767595,1914218682,133666020604,23997764479,26465223388,60000000030,1074019434,1646517141,156205963500,62906995758,100562984268,24898122294,-62906995758,10113149450,851179251,501353178,66833744354]⟩]
private theorem lpef3b8b2b57k10:FQ.allOk 17 lpef3b8b2b57c10=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c11:List FQ.C:=[⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r148,lpef3b8b2b57r62,lpef3b8b2b57r149,lpef3b8b2b57r150,lpef3b8b2b57r77,lpef3b8b2b57r70,lpef3b8b2b57r188],[1,2866255865,638072894,8299374098,17343362987,822486303,20000000010,358006478,548839047,5496224802,19409452020,-1039820748,283726417,167117726,21830790862,10838341258,19999997000,5496224802]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r133,lpef3b8b2b57r179,lpef3b8b2b57r148,lpef3b8b2b57r62,lpef3b8b2b57r149,lpef3b8b2b57r77,lpef3b8b2b57r70,lpef3b8b2b57r189,lpef3b8b2b57r190],[4,11465023460,2552291576,33197496392,69373451948,3289945212,80000000040,1432025912,2195356188,9685355368,-21676682516,6756112439,1134905668,668470904,43353365032,79999988000,21676682516,43661581724]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r133,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r148,lpef3b8b2b57r62,lpef3b8b2b57r149,lpef3b8b2b57r77,lpef3b8b2b57r86,lpef3b8b2b57r191],[5,14331279325,3190364470,66833744354,17718359347,21830790862,100000000050,1790032390,2744195235,33937485072,41496870490,-38011248576,5716291691,1418632085,835588630,54191706290,-28820048938,-38011248576]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r83,lpef3b8b2b57r131,lpef3b8b2b57r133,lpef3b8b2b57r179,lpef3b8b2b57r148,lpef3b8b2b57r62,lpef3b8b2b57r149,lpef3b8b2b57r137,lpef3b8b2b57r192],[5,14331279325,3190364470,41496870490,25336873864,17718359347,21830790862,100000000050,1790032390,41514884738,12676821552,33937485072,-38011248576,5716291691,1418632085,835588630,2744195235,38011248576]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r193,lpef3b8b2b57r152,lpef3b8b2b57r134,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r199],[336,963061970640,95332076112,1653987183816,276355397808,6720000003360,74187696660,1060219287736,2172168660748,2346912101515,4631229929393,871902760879,2702924264502,-958779964128,214392492384,56151555936,46102479948,3268033234095]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r134,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r77,lpef3b8b2b57r200,lpef3b8b2b57r201],[15,42993837975,4255896255,231313724510,363904444566,12337294545,300000000150,299999955000,325535508605,1057894085250,939901172320,-178172430090,9571093410,2506765890,16257511887,113594923686,56797461843,10887414717]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r34,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r202,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r203,lpef3b8b2b57r77,lpef3b8b2b57r200,lpef3b8b2b57r204],[8,22930046920,2269811336,601285770492,6579890424,160000000080,761285746492,14320259120,207501427588,925982247920,-245962706525,5104583152,1336941808,2864051824,265567639412,72197201664,7065494920,836014489204]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r203,lpef3b8b2b57r77,lpef3b8b2b57r200,lpef3b8b2b57r205],[2,5732511730,567452834,100214295082,1644972606,40000000020,32927156576,3580064780,1768209356,23994134392,2911467151,1276145788,334235452,716012956,12748343600,18049300416,1766373730,48604952828]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r34,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r193,lpef3b8b2b57r134,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r203,lpef3b8b2b57r77,lpef3b8b2b57r204],[32,91720187680,9079245344,508437581444,26319561696,640000000320,7065494920,1148437485444,565049650852,1724168009356,1457481492616,-391327411059,20418332608,5347767232,4390712376,288788806656,302919796496,1200060134092]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r193,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r203,lpef3b8b2b57r77,lpef3b8b2b57r205],[12,34395070380,3404717004,409634220787,9869835636,240000000120,2649560595,211693929296,10882146300,7076508676,122768321592,10403307986,7656874728,2005412712,1646517141,101219293820,113594923686,178581798248]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r193,lpef3b8b2b57r131,lpef3b8b2b57r134,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r80,lpef3b8b2b57r192,lpef3b8b2b57r206],[32,91720187680,9079245344,26319561696,640000000320,7065494920,391607519125,248392384875,265034617329,524107875264,257421358524,-91312377536,20418332608,5347767232,4390712376,88687722629,300015033523,311241260390]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r193,lpef3b8b2b57r131,lpef3b8b2b57r179,lpef3b8b2b57r202,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r198,lpef3b8b2b57r80,lpef3b8b2b57r207],[20,57325117300,5674528340,550275703544,32264155405,16449726060,400000000200,4415934325,399999940000,18136910500,61886102308,452158278552,-57070235960,12761457880,3342354520,2744195235,210675067190,242379106468]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r67,lpef3b8b2b57r133,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r71,lpef3b8b2b57r208,lpef3b8b2b57r199,lpef3b8b2b57r209],[32,91720187680,9079245344,379108421920,26319561696,640000000320,173413460128,171126616622,93567806733,-33099733501,143673658945,-33274263936,20418332608,5347767232,155850610624,65305268220,489758314309,11456207296]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r67,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r71,lpef3b8b2b57r210,lpef3b8b2b57r211,lpef3b8b2b57r203,lpef3b8b2b57r70,lpef3b8b2b57r212],[62,177707863630,17591037854,50994150786,1240000000620,335988578998,456916785212,1082409927437,2686674004666,-429279669806,39560519428,10361299012,301960558084,717599144007,36481078343,659954735143,783083028788,50765755050]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r67,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r71,lpef3b8b2b57r210,lpef3b8b2b57r203,lpef3b8b2b57r70,lpef3b8b2b57r213],[1,2866255865,283726417,19137715356,17343362987,822486303,20000000010,5419170629,2748112401,13913227218,-1039820748,638072894,167117726,4870331582,2748112401,13586453659,19999997000,358006478]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r16,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r54,lpef3b8b2b57r134,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r211,lpef3b8b2b57r203,lpef3b8b2b57r86,lpef3b8b2b57r191,lpef3b8b2b57r77],[1,2866255865,283726417,47115521469,822486303,20000000010,548839047,37290294520,12656354362,33729711140,-2829853138,638072894,167117726,179003239,28990920422,-17290297520,10866321972,10838341258]⟩]
private theorem lpef3b8b2b57k11:FQ.allOk 17 lpef3b8b2b57c11=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c12:List FQ.C:=[⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r16,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r67,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r71,lpef3b8b2b57r214,lpef3b8b2b57r215,lpef3b8b2b57r70],[9,25796302785,2553537753,20644774142,16551952641,7402376727,180000000090,48772535661,59596672143,146127772278,129621877728,-25468678242,5742656046,1504059534,43832984238,23283290995,1611029151,235503847015]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r34,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r67,lpef3b8b2b57r134,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r144,lpef3b8b2b57r196,lpef3b8b2b57r61,lpef3b8b2b57r197,lpef3b8b2b57r71,lpef3b8b2b57r216,lpef3b8b2b57r217],[1,2866255865,283726417,13234380613,9877910099,822486303,20000000010,5419170629,29877907099,13234378016,34234889960,23949270272,-4619885528,638072894,167117726,4870331582,7258276478,358006478]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r54,lpef3b8b2b57r193,lpef3b8b2b57r152,lpef3b8b2b57r134,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r144,lpef3b8b2b57r218,lpef3b8b2b57r219],[21,60191373165,13399530774,5958254757,110016954691,6005302749,17272212363,420000000210,11525619987,7518136038,75868388806,148845503266,77057465861,156816842066,48821511232,182160871424,36872507784,3509472246]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r54,lpef3b8b2b57r193,lpef3b8b2b57r152,lpef3b8b2b57r134,lpef3b8b2b57r194,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r144,lpef3b8b2b57r140,lpef3b8b2b57r220],[21,60191373165,13399530774,5958254757,110016954691,6005302749,17272212363,420000000210,11525619987,7518136038,75868388806,148845503266,77057465861,156816842066,48821511232,182160871424,3509472246,36872507784]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r152,lpef3b8b2b57r194,lpef3b8b2b57r177,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r221,lpef3b8b2b57r173,lpef3b8b2b57r222],[12,7656874728,3404717004,132406235642,64579017630,37137417913,2904142355,240000000120,4296077736,6586068564,43353365032,10762190869,22051555597,-33118348022,24205951790,-42676500908,-34395070380,2005412712]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r152,lpef3b8b2b57r194,lpef3b8b2b57r177,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r174,lpef3b8b2b57r175,lpef3b8b2b57r222],[12,7656874728,3404717004,132406235642,64579017630,37137417913,2904142355,240000000120,4296077736,6586068564,43353365032,10762190869,22051555597,-33118348022,24205951790,-31211477448,11465023460,2005412712]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r129,lpef3b8b2b57r130,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r152,lpef3b8b2b57r194,lpef3b8b2b57r177,lpef3b8b2b57r179,lpef3b8b2b57r195,lpef3b8b2b57r223,lpef3b8b2b57r176,lpef3b8b2b57r222],[12,7656874728,3404717004,132406235642,64579017630,37137417913,2904142355,240000000120,4296077736,6586068564,43353365032,10762190869,22051555597,-33118348022,24205951790,8281430528,34395070380,2005412712]⟩]
private theorem lpef3b8b2b57k12:FQ.allOk 17 lpef3b8b2b57c12=true:=by decide +kernel
@[reducible] private noncomputable def lpef3b8b2b57c13:List FQ.C:=[⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r34,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r152,lpef3b8b2b57r133,lpef3b8b2b57r142,lpef3b8b2b57r224,lpef3b8b2b57r61,lpef3b8b2b57r156,lpef3b8b2b57r225,lpef3b8b2b57r158,lpef3b8b2b57r226],[15,42993837975,124490611470,63673327047,16161241634,59842039438,12337294545,300000000150,5370097170,8232585705,54191706290,101812455216,-62389244880,65492372586,9571093410,4255896255,28508436432,2506765890,28508436432]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r34,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r152,lpef3b8b2b57r133,lpef3b8b2b57r142,lpef3b8b2b57r224,lpef3b8b2b57r227,lpef3b8b2b57r161,lpef3b8b2b57r62,lpef3b8b2b57r162,lpef3b8b2b57r226],[15,42993837975,124490611470,63673327047,16161241634,59842039438,12337294545,300000000150,5370097170,8232585705,54191706290,101812455216,-62389244880,65492372586,28508436432,9571093410,4255896255,2506765890,28508436432]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r49,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r34,lpef3b8b2b57r155,lpef3b8b2b57r51,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r152,lpef3b8b2b57r133,lpef3b8b2b57r142,lpef3b8b2b57r224,lpef3b8b2b57r228,lpef3b8b2b57r161,lpef3b8b2b57r164,lpef3b8b2b57r165,lpef3b8b2b57r226],[15,42993837975,124490611470,63673327047,16161241634,59842039438,12337294545,300000000150,5370097170,8232585705,54191706290,101812455216,-62389244880,65492372586,28508436432,9571093410,4255896255,2506765890,28508436432]⟩,⟨[lpef3b8b2b57r128,lpef3b8b2b57r50,lpef3b8b2b57r16,lpef3b8b2b57r155,lpef3b8b2b57r21,lpef3b8b2b57r73,lpef3b8b2b57r60,lpef3b8b2b57r53,lpef3b8b2b57r54,lpef3b8b2b57r152,lpef3b8b2b57r56,lpef3b8b2b57r132,lpef3b8b2b57r134,lpef3b8b2b57r142,lpef3b8b2b57r229,lpef3b8b2b57r230,lpef3b8b2b57r168,lpef3b8b2b57r231,lpef3b8b2b57r226],[9,83245715960,42209305438,33614431858,30174952971,37577329698,180000000090,3222058302,4939551423,29651534018,8590469268,25796302785,39120190,37721112468,5742656046,2553537753,76575212793,1504059534,15816491469]⟩]
private theorem lpef3b8b2b57k13:FQ.allOk 18 lpef3b8b2b57c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x158p0r5

section ProofsLocalPay71PriceProofF12863x100
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp71b10c9266r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp71b10c9266r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp71b10c9266r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp71b10c9266r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp71b10c9266r4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp71b10c9266r5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp71b10c9266r6:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp71b10c9266r7:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp71b10c9266r8:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp71b10c9266r9:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def lp71b10c9266r10:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def lp71b10c9266r11:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp71b10c9266r12:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp71b10c9266r13:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp71b10c9266r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp71b10c9266r15:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp71b10c9266r16:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp71b10c9266r17:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp71b10c9266r18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp71b10c9266r19:FQ.R:=.le (.k 512) (.v 2)
private noncomputable def lp71b10c9266r20:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp71b10c9266r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp71b10c9266r22:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp71b10c9266r23:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp71b10c9266r24:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp71b10c9266r25:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp71b10c9266r26:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp71b10c9266r27:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp71b10c9266r28:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp71b10c9266r29:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp71b10c9266r30:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp71b10c9266r31:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp71b10c9266r32:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp71b10c9266r33:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp71b10c9266r34:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp71b10c9266r35:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp71b10c9266r36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp71b10c9266r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp71b10c9266r38:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp71b10c9266r39:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp71b10c9266r40:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp71b10c9266r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp71b10c9266r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp71b10c9266r43:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp71b10c9266r44:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp71b10c9266r45:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp71b10c9266r46:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp71b10c9266r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp71b10c9266r48:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp71b10c9266r49:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp71b10c9266r50:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp71b10c9266r51:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp71b10c9266r52:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp71b10c9266r53:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp71b10c9266r54:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp71b10c9266r55:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1000003000) (.sub (.v 0) (.v 1))) (.mul (979067899) (.v 1))) (.mul (-939808584) (.v 2))) (.mul (214083219) (.v 3))) (.mul (553553158) (.sub (.v 4) (.v 5)))) (.mul (-767620377) (.v 6))) (.mul (-65023847) (.sub (.v 7) (.v 5)))) (.mul (141292295) (.v 8))) (.mul (13957234) (.v 9))) (.mul (1011887032) (.v 10))) (.mul (100) (.v 11))) (.mul (28933054) (.v 12))) (.mul (10022723) (.v 13))) (.mul (8127981) (.v 14))) (.k 0)
private noncomputable def lp71b10c9266r56:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp71b10c9266r57:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp71b10c9266r58:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp71b10c9266r59:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp71b10c9266r60:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp71b10c9266r61:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp71b10c9266r62:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp71b10c9266r63:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp71b10c9266r64:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp71b10c9266r65:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp71b10c9266r66:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp71b10c9266r67:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp71b10c9266r68:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp71b10c9266r69:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp71b10c9266r70:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp71b10c9266r71:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp71b10c9266r72:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp71b10c9266r73:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp71b10c9266r74:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp71b10c9266r75:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp71b10c9266r76:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp71b10c9266r77:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 2)))
private noncomputable def lp71b10c9266r78:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp71b10c9266r79:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp71b10c9266r80:FQ.R:=.le (.mul (512) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71b10c9266r81:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp71b10c9266r82:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def lp71b10c9266r83:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp71b10c9266r84:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp71b10c9266r85:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp71b10c9266r86:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp71b10c9266r87:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp71b10c9266r88:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp71b10c9266r89:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp71b10c9266r90:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp71b10c9266r91:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp71b10c9266r92:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp71b10c9266r93:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp71b10c9266r94:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp71b10c9266r95:FQ.R:=.le (.k 512) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71b10c9266r96:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp71b10c9266r97:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp71b10c9266r98:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp71b10c9266r99:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp71b10c9266r100:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp71b10c9266r101:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp71b10c9266r102:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp71b10c9266r103:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp71b10c9266r104:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp71b10c9266r105:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp71b10c9266r106:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp71b10c9266r107:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp71b10c9266r108:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp71b10c9266r109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp71b10c9266r110:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp71b10c9266r111:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp71b10c9266r112:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp71b10c9266r113:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp71b10c9266r114:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp71b10c9266r115:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp71b10c9266r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp71b10c9266r117:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp71b10c9266r118:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp71b10c9266r119:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp71b10c9266r120:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp71b10c9266r121:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1000003000) (.sub (.v 0) (.v 1))) (.mul (979067899) (.v 1))) (.mul (-939808584) (.v 2))) (.mul (214083219) (.v 3))) (.mul (553553158) (.sub (.v 4) (.v 5)))) (.mul (-767620377) (.v 6))) (.mul (-65023847) (.sub (.v 7) (.v 5)))) (.mul (141292295) (.v 8))) (.mul (857634504) (.v 6))) (.mul (13957234) (.v 9))) (.mul (1011887032) (.v 10))) (.mul (-389633812) (.v 11))) (.mul (100) (.v 12))) (.mul (28933054) (.v 13))) (.mul (10022723) (.v 14))) (.mul (8127981) (.v 15))) (.k 0)
private noncomputable def lp71b10c9266r122:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp71b10c9266r123:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp71b10c9266r124:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp71b10c9266r125:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp71b10c9266r126:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp71b10c9266r127:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp71b10c9266r128:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def lp71b10c9266r129:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp71b10c9266r130:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp71b10c9266r131:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp71b10c9266r132:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71b10c9266r133:FQ.R:=.le (.mul (-15) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r134:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp71b10c9266r135:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp71b10c9266r136:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp71b10c9266r137:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp71b10c9266r138:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp71b10c9266r139:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp71b10c9266r140:FQ.R:=.le (.mul (30) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r141:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp71b10c9266r142:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r143:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp71b10c9266r144:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp71b10c9266r145:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp71b10c9266r146:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def lp71b10c9266r147:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp71b10c9266r148:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp71b10c9266r149:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp71b10c9266r150:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp71b10c9266r151:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp71b10c9266r152:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp71b10c9266r153:FQ.R:=.le (.mul (-10) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r154:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp71b10c9266r155:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp71b10c9266r156:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp71b10c9266r157:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r158:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def lp71b10c9266r159:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp71b10c9266r160:FQ.R:=.le (.mul (6) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r161:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp71b10c9266r162:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp71b10c9266r163:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp71b10c9266r164:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp71b10c9266r165:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp71b10c9266r166:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp71b10c9266r167:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp71b10c9266r168:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp71b10c9266r169:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp71b10c9266r170:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp71b10c9266r171:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp71b10c9266r172:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp71b10c9266r173:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp71b10c9266r174:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp71b10c9266r175:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r176:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp71b10c9266r177:FQ.R:=.le (.mul (-13) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp71b10c9266r179:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp71b10c9266r180:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp71b10c9266r181:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 179))
private noncomputable def lp71b10c9266r182:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp71b10c9266r183:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp71b10c9266r184:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp71b10c9266r185:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp71b10c9266r186:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp71b10c9266r187:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r188:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp71b10c9266r189:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp71b10c9266r190:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def lp71b10c9266r191:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp71b10c9266r192:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp71b10c9266r193:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp71b10c9266r194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp71b10c9266r195:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp71b10c9266r196:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp71b10c9266r197:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71b10c9266r198:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r199:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71b10c9266r200:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp71b10c9266r201:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp71b10c9266r202:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp71b10c9266r203:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp71b10c9266r204:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp71b10c9266r205:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp71b10c9266r206:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp71b10c9266r207:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp71b10c9266r208:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp71b10c9266r209:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp71b10c9266r210:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp71b10c9266c0:List FQ.C:=[⟨[lp71b10c9266r0,lp71b10c9266r1],[1,1]⟩,⟨[lp71b10c9266r2,lp71b10c9266r3],[1,1]⟩]
private theorem lp71b10c9266k0:FQ.allOk 1 lp71b10c9266c0=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c1:List FQ.C:=[⟨[lp71b10c9266r4,lp71b10c9266r5],[1,1]⟩]
private theorem lp71b10c9266k1:FQ.allOk 3 lp71b10c9266c1=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c2:List FQ.C:=[⟨[lp71b10c9266r6,lp71b10c9266r7,lp71b10c9266r8,lp71b10c9266r9,lp71b10c9266r10],[4,4,4,1,4]⟩,⟨[lp71b10c9266r11,lp71b10c9266r12,lp71b10c9266r13,lp71b10c9266r14,lp71b10c9266r15,lp71b10c9266r16,lp71b10c9266r17],[10,12,-6,1,-6,2,10]⟩,⟨[lp71b10c9266r11,lp71b10c9266r18,lp71b10c9266r19,lp71b10c9266r20,lp71b10c9266r21,lp71b10c9266r22,lp71b10c9266r23],[19,6,8,2,3,3,12]⟩,⟨[lp71b10c9266r11,lp71b10c9266r18,lp71b10c9266r24,lp71b10c9266r25,lp71b10c9266r26,lp71b10c9266r27],[2,1,1,1,-3,1]⟩]
private theorem lp71b10c9266k2:FQ.allOk 6 lp71b10c9266c2=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c3:List FQ.C:=[⟨[lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r28,lp71b10c9266r29,lp71b10c9266r30,lp71b10c9266r31,lp71b10c9266r32,lp71b10c9266r33,lp71b10c9266r34],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp71b10c9266r6,lp71b10c9266r35,lp71b10c9266r36,lp71b10c9266r29,lp71b10c9266r37,lp71b10c9266r38,lp71b10c9266r39,lp71b10c9266r40,lp71b10c9266r41],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp71b10c9266r6,lp71b10c9266r35,lp71b10c9266r36,lp71b10c9266r29,lp71b10c9266r37,lp71b10c9266r38,lp71b10c9266r39,lp71b10c9266r40,lp71b10c9266r42],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp71b10c9266k3:FQ.allOk 8 lp71b10c9266c3=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c4:List FQ.C:=[⟨[lp71b10c9266r11,lp71b10c9266r18,lp71b10c9266r28,lp71b10c9266r29,lp71b10c9266r43,lp71b10c9266r44,lp71b10c9266r45,lp71b10c9266r46,lp71b10c9266r47,lp71b10c9266r48],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r36,lp71b10c9266r49,lp71b10c9266r38,lp71b10c9266r50,lp71b10c9266r51,lp71b10c9266r52,lp71b10c9266r53,lp71b10c9266r54],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem lp71b10c9266k4:FQ.allOk 9 lp71b10c9266c4=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c5:List FQ.C:=[⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r61,lp71b10c9266r62,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r65,lp71b10c9266r66,lp71b10c9266r67,lp71b10c9266r68,lp71b10c9266r69],[1,141292295,402228748,20935101,100,13957234,1011887032,190797226,297732085,190797226,279091066,16000,-214067219,28933054,10022723,8127981]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r74,lp71b10c9266r65,lp71b10c9266r75,lp71b10c9266r76,lp71b10c9266r77],[2,282584590,57866108,20045446,772051850,1186051948,41870202,200,27914468,1535244753,488529311,763188904,558214132,977058622,16255962,97960997]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r78,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r76,lp71b10c9266r79,lp71b10c9266r80,lp71b10c9266r81,lp71b10c9266r82],[4,565169180,115732216,40090892,2799843332,1116428264,83740404,400,55828936,3070489506,977058622,32511924,3070481508,292607317,3759234336,1116364264]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r76,lp71b10c9266r79,lp71b10c9266r80,lp71b10c9266r81,lp71b10c9266r84],[4,565169180,115732216,40090892,64000,3916271596,83740404,400,55828936,3070489506,977058622,32511924,3070545508,571714383,3759234336,1116428264]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r36,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r74,lp71b10c9266r86,lp71b10c9266r76,lp71b10c9266r87],[2,282584590,57866108,20045446,1232337623,1493831471,725766175,767636377,200,27914468,1535244753,488529311,302903131,97960997,16255962,1744694999]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r86,lp71b10c9266r76,lp71b10c9266r88,lp71b10c9266r89,lp71b10c9266r90,lp71b10c9266r22,lp71b10c9266r91],[2,282584590,57866108,20045446,1958135798,41870202,200,27914468,2023774064,97960997,16255962,1744694999,1879617168,767636377,977058622,1535240754]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r75,lp71b10c9266r76,lp71b10c9266r79,lp71b10c9266r80,lp71b10c9266r92,lp71b10c9266r81],[4,565169180,115732216,40090892,3916207596,83740404,400,55828936,3070489506,977058622,64000,32511924,3070481508,571698383,1116428264,3759234336]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r65,lp71b10c9266r86,lp71b10c9266r76,lp71b10c9266r93,lp71b10c9266r89,lp71b10c9266r22,lp71b10c9266r91],[2,282584590,57866108,20045446,1399921666,41870202,200,27914468,2023774064,558214132,97960997,16255962,977058622,-213869718,977058622,1535240754]⟩]
private theorem lp71b10c9266k5:FQ.allOk 15 lp71b10c9266c5=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c6:List FQ.C:=[⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r83,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r94,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r74,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r97,lp71b10c9266r98],[4,565169180,115732216,40090892,2922634366,7118815224,139624582,279144680,83740404,400,549892828,697913942,4466164424,479765263,32511924,3042627280,55828936]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r100,lp71b10c9266r74,lp71b10c9266r63,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r101],[12,1695507540,347196648,120272676,446357088,2648780620,251221212,1200,6699020952,10049216010,753533910,55828936,6252471864,2512615572,1997472307,97535772,6699020952]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r102],[4,565169180,115732216,40090892,697925700,790001636,2940146040,83740404,400,279144680,3908028030,139520098,837538524,2791296344,200620583,32511924,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r64,lp71b10c9266r103,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r104],[4,565169180,115732216,40090892,484003740,790001636,837538524,83740404,400,279144680,3070489506,977058622,2158761848,632534496,200620583,32511924,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r105,lp71b10c9266r106],[4,565169180,115732216,40090892,790001636,1190928340,83740404,400,279144680,3275389050,772159078,204899544,1674717624,200620583,32511924,353430300,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r107,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r108,lp71b10c9266r105,lp71b10c9266r109],[220,31084304900,6365271880,2204999060,50607065620,77780522940,4605722220,22000,178097402310,44517744730,6146986320,100305451080,11034132065,1788155820,665198098,21740159270,870097642]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r105,lp71b10c9266r110],[12,1695507540,347196648,120272676,2370004908,3572785020,251221212,1200,558289360,9826167150,2316477234,614698632,5024152872,601861749,97535772,781146220,13957234]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r105,lp71b10c9266r111],[12,1695507540,347196648,120272676,2370004908,4131074380,251221212,1200,279144680,9267877790,2874766594,56409272,5582442232,601861749,97535772,781146220,6978617]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r112,lp71b10c9266r104],[4,565169180,115732216,40090892,1954076760,1069146316,2940146040,83740404,400,3908028030,139520098,837538524,2791296344,200620583,32511924,279144680,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r112,lp71b10c9266r106],[4,565169180,115732216,40090892,1069146316,706860600,837498040,83740404,400,3628819350,418728778,558329844,1674717624,200620583,32511924,279144680,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r94,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r108,lp71b10c9266r109],[500,70646147500,14466527000,5011361500,83394008380,49273676240,121435328540,37686960840,10467550500,50000,383811188250,122132327750,259588984120,25077572875,4063990500,1116538236,2372770264]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r112,lp71b10c9266r110],[12,1695507540,347196648,120272676,2928294268,1562292440,2791638800,251221212,1200,10607313370,1535331014,1395844852,5024152872,601861749,97535772,558289360,13957234]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r112,lp71b10c9266r111],[12,1695507540,347196648,120272676,2649149588,1562292440,3349928160,251221212,1200,10049024010,2093620374,837555492,5582442232,601861749,97535772,279144680,6978617]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r113,lp71b10c9266r73,lp71b10c9266r62,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r114,lp71b10c9266r115],[4,565169180,115732216,40090892,148490272,64000,83740404,400,3465490324,187045228,582057804,790001636,1953862304,200620583,32511924,418717020,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r104],[4,565169180,115732216,40090892,1116538236,790001636,1265068992,837538524,83740404,400,279144680,3070489506,977058622,2791296344,200620583,32511924,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r106],[4,565169180,115732216,40090892,790001636,706860600,837498040,83740404,400,279144680,3628819350,418728778,558329844,1674717624,200620583,32511924,27914468]⟩]
private theorem lp71b10c9266k6:FQ.allOk 16 lp71b10c9266c6=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c7:List FQ.C:=[⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r62,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r116,lp71b10c9266r109],[44,6216860980,1273054376,440999812,8012448516,13818365660,921144444,4400,34553623870,9969405538,1515003520,20737544,20655051304,2206826413,357631164,83743404,223315744]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r110],[12,1695507540,347196648,120272676,2370004908,1562292440,2791638800,251221212,1200,558289360,10607313370,1535331014,1395844852,5024152872,601861749,97535772,13957234]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r99,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r63,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r111],[12,1695507540,347196648,120272676,2370004908,1562292440,3349928160,251221212,1200,279144680,10049024010,2093620374,837555492,5582442232,601861749,97535772,6978617]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r43,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r62,lp71b10c9266r64,lp71b10c9266r95,lp71b10c9266r96,lp71b10c9266r117,lp71b10c9266r109],[20,2825845900,578661080,200454460,3461302570,742451360,6490433810,418702020,2000,15596800335,4640940305,488705610,9769311520,1003102915,162559620,41871702,97700638]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r107,lp71b10c9266r118,lp71b10c9266r76,lp71b10c9266r79,lp71b10c9266r80,lp71b10c9266r81,lp71b10c9266r97,lp71b10c9266r98],[68,9607876060,1967447672,681545164,21491259428,37545068884,1423586868,6800,781554116,837688980,29031548248,552702708,29869237228,4136635409,63069294732,65792637848,167537796]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r119,lp71b10c9266r73,lp71b10c9266r86,lp71b10c9266r76,lp71b10c9266r81,lp71b10c9266r120,lp71b10c9266r114],[12,1695507540,347196648,120272676,9043957716,1616305272,1479325348,1730546560,1200,9211468518,167486808,2931175866,2402247151,97535772,4355516768,14348362544,7257924676]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r86,lp71b10c9266r76,lp71b10c9266r81,lp71b10c9266r120,lp71b10c9266r114,lp71b10c9266r108],[12,1695507540,347196648,120272676,8792727504,4296094200,1144351732,1395572944,1200,9211468518,2931175866,2402247151,97535772,5695411232,17028151472,7257924676,83743404]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r86,lp71b10c9266r76,lp71b10c9266r81,lp71b10c9266r120,lp71b10c9266r114,lp71b10c9266r116],[4,565169180,115732216,40090892,2930909168,1152886720,474498804,558239208,400,3070489506,977058622,963583447,32511924,1526277504,6141291624,1954067092,27914468]⟩,⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r72,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r58,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r86,lp71b10c9266r76,lp71b10c9266r81,lp71b10c9266r120,lp71b10c9266r114,lp71b10c9266r117],[12,1695507540,347196648,120272676,8792727504,2621226120,1702641092,1953862304,1200,9211468518,2931175866,2960536511,97535772,3462253792,18144730192,6141345956,83743404]⟩,⟨[lp71b10c9266r121,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r6,lp71b10c9266r124,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r125,lp71b10c9266r126,lp71b10c9266r127,lp71b10c9266r86,lp71b10c9266r128,lp71b10c9266r129],[12,347196648,120272676,8483961164,5731820428,865207052,1116428264,1200,167486808,9211468518,2931175866,1695507540,10977461788,1080169524,2332460981,97535772,6978779996]⟩,⟨[lp71b10c9266r121,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r6,lp71b10c9266r124,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r125,lp71b10c9266r127,lp71b10c9266r130,lp71b10c9266r131,lp71b10c9266r132,lp71b10c9266r133],[12,347196648,120272676,15462741160,1733138636,865207052,1116428264,1200,167486808,9211468518,2931175866,1695507540,5078851316,2980098204,3998681792,84035525,97535772]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r134,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r135,lp71b10c9266r136,lp71b10c9266r137,lp71b10c9266r138,lp71b10c9266r139,lp71b10c9266r140],[6,847753770,540084762,4199764998,390857180,279107066,125610606,600,83743404,4605734259,1465587933,-168071050,2819425752,2337802872,173598324,60136338,48767886]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r122,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r137,lp71b10c9266r141,lp71b10c9266r69,lp71b10c9266r142,lp71b10c9266r81,lp71b10c9266r143],[12,1695507540,347196648,8058949520,8650751208,865207052,1116428264,1200,167486808,9211468518,2931175866,4675605744,-84035525,120272676,97535772,6811989952,6978779996]⟩]
private theorem lp71b10c9266k7:FQ.allOk 16 lp71b10c9266c7=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c8:List FQ.C:=[⟨[lp71b10c9266r55,lp71b10c9266r56,lp71b10c9266r70,lp71b10c9266r71,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r58,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r144,lp71b10c9266r74,lp71b10c9266r76,lp71b10c9266r80,lp71b10c9266r81,lp71b10c9266r101,lp71b10c9266r145,lp71b10c9266r146],[4,565169180,115732216,40090892,6986753104,83740404,400,55828936,3070489506,977058622,1116428264,3070481508,32511924,850821449,688752828,1116428264,1116428264,4186973772]⟩,⟨[lp71b10c9266r121,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r61,lp71b10c9266r147,lp71b10c9266r125,lp71b10c9266r126,lp71b10c9266r127,lp71b10c9266r128,lp71b10c9266r148,lp71b10c9266r149],[5,144665270,50113615,311242528,1606768790,746145944,850821449,500,69786170,5059435160,1028140496,1156929017,706461475,3031370389,138828107,40639905,979609970,1156929017]⟩,⟨[lp71b10c9266r121,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r150,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r147,lp71b10c9266r125,lp71b10c9266r126,lp71b10c9266r86,lp71b10c9266r128,lp71b10c9266r149],[10,289330540,100227230,900141270,3719569342,2465251702,1884135876,2093486886,1000,139572340,9212431209,906439111,1024138296,1412922950,4495364826,489804985,81279810,3489389998]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r6,lp71b10c9266r124,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r126,lp71b10c9266r127,lp71b10c9266r135,lp71b10c9266r68,lp71b10c9266r151,lp71b10c9266r152,lp71b10c9266r153,lp71b10c9266r154],[6,847753770,4241980582,2865910214,432603526,558214132,600,83743404,4605734259,1465587933,4640977124,540084762,-168071050,173598324,60136338,1744694999,48767886,1744694999]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r6,lp71b10c9266r124,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r126,lp71b10c9266r127,lp71b10c9266r135,lp71b10c9266r155,lp71b10c9266r156,lp71b10c9266r69,lp71b10c9266r157,lp71b10c9266r154],[6,847753770,4241980582,2865910214,432603526,558214132,600,83743404,4605734259,1465587933,4640977124,540084762,-168071050,1744694999,173598324,60136338,48767886,1744694999]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r6,lp71b10c9266r124,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r126,lp71b10c9266r127,lp71b10c9266r135,lp71b10c9266r158,lp71b10c9266r156,lp71b10c9266r159,lp71b10c9266r160,lp71b10c9266r154],[6,847753770,4241980582,2865910214,432603526,558214132,600,83743404,4605734259,1465587933,4640977124,540084762,-168071050,1744694999,173598324,60136338,48767886,1744694999]⟩,⟨[lp71b10c9266r121,lp71b10c9266r6,lp71b10c9266r124,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r125,lp71b10c9266r127,lp71b10c9266r135,lp71b10c9266r161,lp71b10c9266r162,lp71b10c9266r163,lp71b10c9266r164,lp71b10c9266r154,lp71b10c9266r165],[6,4241980582,2865910214,432603526,558214132,600,83743404,4605734259,1465587933,847753770,540084762,-168071050,173598324,60136338,420247266,48767886,1744694999,1267120907]⟩,⟨[lp71b10c9266r121,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r134,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r135,lp71b10c9266r136,lp71b10c9266r162,lp71b10c9266r163,lp71b10c9266r164,lp71b10c9266r166,lp71b10c9266r167,lp71b10c9266r168],[6,540084762,4199764998,390857180,279107066,125610606,600,83743404,4605734259,1465587933,-168071050,2819425752,60136338,420247266,48767886,173598324,303975768,-847753770]⟩,⟨[lp71b10c9266r121,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r43,lp71b10c9266r134,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r135,lp71b10c9266r136,lp71b10c9266r162,lp71b10c9266r164,lp71b10c9266r166,lp71b10c9266r167,lp71b10c9266r169,lp71b10c9266r170],[6,540084762,4199764998,390857180,279107066,125610606,600,83743404,4605734259,1465587933,-168071050,2819425752,60136338,48767886,173598324,303975768,-137662676,282584590]⟩,⟨[lp71b10c9266r121,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r134,lp71b10c9266r57,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r125,lp71b10c9266r135,lp71b10c9266r136,lp71b10c9266r162,lp71b10c9266r164,lp71b10c9266r154,lp71b10c9266r166,lp71b10c9266r171],[30,2700423810,18393256022,1178440974,193864318,434188712,3000,418717020,23028671295,7327939665,2137532520,-840355250,13228751336,300681690,243839430,1519878840,867991620,2101236330]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r123,lp71b10c9266r36,lp71b10c9266r150,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r147,lp71b10c9266r126,lp71b10c9266r127,lp71b10c9266r172,lp71b10c9266r173,lp71b10c9266r174,lp71b10c9266r68,lp71b10c9266r175],[12,1695507540,120272676,9196857792,3157092876,4108847296,4360068508,1200,167486808,12142644384,1954117244,5546814496,1080169524,4619710612,-5111210120,1537784597,347196648,97535772]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r150,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r147,lp71b10c9266r126,lp71b10c9266r173,lp71b10c9266r176,lp71b10c9266r177],[60,8477537700,1735983240,601363380,5400847620,22317416052,3625756444,11165753768,11304815256,12560921316,6000,837434040,60713221920,9770586220,18494651256,-20936339988,3069212373,487678860]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r150,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r147,lp71b10c9266r126,lp71b10c9266r173,lp71b10c9266r178,lp71b10c9266r68,lp71b10c9266r151,lp71b10c9266r157],[60,8477537700,5400847620,22317416052,3625756444,11165753768,11304815256,12560921316,6000,837434040,60713221920,9770586220,18494651256,-20936339988,3069212373,1735983240,601363380,487678860]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r122,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r61,lp71b10c9266r73,lp71b10c9266r179,lp71b10c9266r173,lp71b10c9266r137,lp71b10c9266r141,lp71b10c9266r69,lp71b10c9266r142,lp71b10c9266r180,lp71b10c9266r81,lp71b10c9266r181],[4,565169180,115732216,1767155472,1032687860,400,55828936,6140979012,4047548128,558214132,-558214132,442106984,65023847,40090892,32511924,2314173752,1526377808,918270640]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r122,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r182,lp71b10c9266r127,lp71b10c9266r173,lp71b10c9266r137,lp71b10c9266r141,lp71b10c9266r69,lp71b10c9266r142,lp71b10c9266r89,lp71b10c9266r183,lp71b10c9266r22,lp71b10c9266r143],[4,565169180,115732216,7905012516,83740404,400,4047548128,55828936,5719437936,1786375496,5131286240,-325741091,40090892,32511924,-1960203600,1730546560,1954117244,5303552492]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r147,lp71b10c9266r127,lp71b10c9266r184,lp71b10c9266r173,lp71b10c9266r185,lp71b10c9266r137,lp71b10c9266r186,lp71b10c9266r68,lp71b10c9266r187,lp71b10c9266r97,lp71b10c9266r188],[12,1695507540,120272676,1806059720,2090491260,251221212,1200,1395827884,4298563588,4187019744,12002665388,1395827884,11932857544,-2317117737,347196648,97535772,9127881840,167486808]⟩]
private theorem lp71b10c9266k8:FQ.allOk 17 lp71b10c9266c8=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c9:List FQ.C:=[⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r123,lp71b10c9266r72,lp71b10c9266r36,lp71b10c9266r150,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r184,lp71b10c9266r185,lp71b10c9266r137,lp71b10c9266r186,lp71b10c9266r68,lp71b10c9266r187,lp71b10c9266r189,lp71b10c9266r190],[4,565169180,40090892,1886840212,5172793600,790001636,83740404,400,3070489506,977058622,170285652,2233006984,877392640,-493227899,115732216,32511924,27914468,2417182372]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r173,lp71b10c9266r137,lp71b10c9266r186,lp71b10c9266r68,lp71b10c9266r187,lp71b10c9266r191,lp71b10c9266r189,lp71b10c9266r192,lp71b10c9266r81],[4,565169180,40090892,1755884392,2743863940,83740404,400,3070489506,977058622,1256075832,4070686912,-493227899,115732216,32511924,976931152,27914468,2372759036,3759234336]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r123,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r127,lp71b10c9266r173,lp71b10c9266r137,lp71b10c9266r186,lp71b10c9266r68,lp71b10c9266r187,lp71b10c9266r189,lp71b10c9266r192,lp71b10c9266r89,lp71b10c9266r183,lp71b10c9266r22],[4,565169180,40090892,8407472940,83740404,400,4047548128,5663609000,2233006984,6024549216,-493227899,115732216,32511924,27914468,5303552492,-1904374664,1953862304,1954117244]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r123,lp71b10c9266r6,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r184,lp71b10c9266r173,lp71b10c9266r137,lp71b10c9266r186,lp71b10c9266r68,lp71b10c9266r187,lp71b10c9266r193,lp71b10c9266r194,lp71b10c9266r81,lp71b10c9266r192],[36,5086522620,360818028,13736994644,753663636,3600,27634405554,8793527598,9211323072,25121667096,27424859136,-4439051091,1041589944,292607316,3313489960,251230212,42171203224,7537846716]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r36,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r127,lp71b10c9266r184,lp71b10c9266r173,lp71b10c9266r137,lp71b10c9266r186,lp71b10c9266r68,lp71b10c9266r187,lp71b10c9266r195,lp71b10c9266r196],[12,1695507540,120272676,6241366292,1426731708,251221212,1200,9211468518,2931175866,12704434716,6978675512,17585976924,11932857544,-2317117737,347196648,97535772,4187483652,167486808]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r182,lp71b10c9266r73,lp71b10c9266r147,lp71b10c9266r173,lp71b10c9266r185,lp71b10c9266r137,lp71b10c9266r197,lp71b10c9266r198],[12,1695507540,347196648,120272676,1247656332,1253171248,10048419772,251221212,1200,9379337736,167486808,2763306648,111912812,55573996,5303552492,4786753736,977223273,97535772]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r60,lp71b10c9266r182,lp71b10c9266r73,lp71b10c9266r147,lp71b10c9266r173,lp71b10c9266r185,lp71b10c9266r137,lp71b10c9266r133,lp71b10c9266r199],[12,1695507540,347196648,120272676,1247656332,1253171248,10048419772,251221212,1200,9379337736,167486808,2763306648,111912812,55573996,5303552492,4786753736,97535772,977223273]⟩,⟨[lp71b10c9266r121,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r61,lp71b10c9266r147,lp71b10c9266r184,lp71b10c9266r173,lp71b10c9266r185,lp71b10c9266r200,lp71b10c9266r168,lp71b10c9266r201],[14,405062756,140318122,2026066996,6351260004,1205491119,1498582533,1400,195401276,14166418448,4384438862,3741283072,765869218,-1443675418,855426743,-2474046470,-1978092130,113791734]⟩,⟨[lp71b10c9266r121,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r61,lp71b10c9266r147,lp71b10c9266r184,lp71b10c9266r173,lp71b10c9266r185,lp71b10c9266r169,lp71b10c9266r170,lp71b10c9266r201],[42,1215188268,420954366,6078200988,19053780012,3616473357,4495747599,4200,586203828,42499255344,13153316586,11223849216,2297607654,-4331026254,2566280229,-5444047280,1978092130,341375202]⟩,⟨[lp71b10c9266r121,lp71b10c9266r122,lp71b10c9266r123,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r61,lp71b10c9266r147,lp71b10c9266r184,lp71b10c9266r173,lp71b10c9266r185,lp71b10c9266r202,lp71b10c9266r171,lp71b10c9266r201],[14,405062756,140318122,2026066996,6351260004,1205491119,1498582533,1400,195401276,14166418448,4384438862,3741283072,765869218,-1443675418,855426743,495954340,1978092130,113791734]⟩]
private theorem lp71b10c9266k9:FQ.allOk 17 lp71b10c9266c9=true:=by decide +kernel
@[reducible] private noncomputable def lp71b10c9266c10:List FQ.C:=[⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r150,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r73,lp71b10c9266r147,lp71b10c9266r126,lp71b10c9266r135,lp71b10c9266r203,lp71b10c9266r68,lp71b10c9266r151,lp71b10c9266r204,lp71b10c9266r153,lp71b10c9266r205],[20,2825845900,1800282540,7020436664,4930503404,418702020,2000,279144680,18424862418,1812878222,2048276592,6164883752,-4281664380,4186973772,578661080,200454460,1744694999,162559620,1744694999]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r150,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r147,lp71b10c9266r126,lp71b10c9266r135,lp71b10c9266r203,lp71b10c9266r206,lp71b10c9266r156,lp71b10c9266r69,lp71b10c9266r157,lp71b10c9266r205],[60,8477537700,5400847620,21061309992,3625756444,11165753768,1256106060,6000,837434040,60713221920,9770586220,18494651256,-12844993140,12560921316,5234084997,1735983240,601363380,487678860,5234084997]⟩,⟨[lp71b10c9266r121,lp71b10c9266r56,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r36,lp71b10c9266r150,lp71b10c9266r57,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r147,lp71b10c9266r126,lp71b10c9266r135,lp71b10c9266r203,lp71b10c9266r207,lp71b10c9266r156,lp71b10c9266r159,lp71b10c9266r160,lp71b10c9266r205],[60,8477537700,5400847620,21061309992,3625756444,11165753768,1256106060,6000,837434040,60713221920,9770586220,18494651256,-12844993140,12560921316,5234084997,1735983240,601363380,487678860,5234084997]⟩,⟨[lp71b10c9266r121,lp71b10c9266r83,lp71b10c9266r6,lp71b10c9266r134,lp71b10c9266r18,lp71b10c9266r85,lp71b10c9266r67,lp71b10c9266r59,lp71b10c9266r60,lp71b10c9266r61,lp71b10c9266r147,lp71b10c9266r125,lp71b10c9266r203,lp71b10c9266r136,lp71b10c9266r208,lp71b10c9266r209,lp71b10c9266r163,lp71b10c9266r210,lp71b10c9266r205],[30,2700423810,12075396180,831244326,920706603,1548759633,3000,418717020,30356610960,13998566190,9551481840,4238768850,2763649655,696569264,867991620,300681690,11652718170,243839430,2387870460]⟩]
private theorem lp71b10c9266k10:FQ.allOk 18 lp71b10c9266c10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x100:Rules53 .f 512 ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ez ezr erz t0 y0 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr t0 y0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d0x3
   ·rcases h.zero66 with d1x0|d1x0|d1x0|d1x0
    ·exact False.elim (FQ.f1 lp71b10c9266k0 0 d0x0 d1x0)
    ·exact False.elim (FQ.f3 lp71b10c9266k1 0 d0x1 d1x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp71b10c9266k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp71b10c9266k1 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut av erz t0 y0 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp71b10c9266k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp71b10c9266k1 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ezr erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 ut erz t0 y0 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ezr erz t0 y0 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 re ut ue erz t0 y0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 lp71b10c9266k3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d1x0)
    ·exact False.elim (FQ.f1 lp71b10c9266k0 0 d0x0 d1x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp71b10c9266k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp71b10c9266k1 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut ue ezr erz t0 y0 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x0
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 lp71b10c9266k3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d1x0)
    ·exact False.elim (FQ.f1 lp71b10c9266k0 0 d0x0 d1x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp71b10c9266k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp71b10c9266k1 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k6 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ue erz t0 y0 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x0
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases splitGap53 h.q.hp (by decide) (63) with d0x0|d0x0
   ·exact False.elim (FQ.f6 lp71b10c9266k2 0 h.q.hv.1 ez kwz tf d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ez kz kwz y0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos av uk y0 d0x0 d1x0 d3x0 d4x0 d4x1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (128) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 ut y0 d0x0 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ay ez y0 d1x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut y0 d0x0 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ez tf y0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ut tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ut tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2 d4x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x0 d3x3 d3x5 ve
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut kwz y0 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp71b10c9266k5 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d2x1 d3x0 d3x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 10 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp71b10c9266k10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 3 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp71b10c9266k10 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 4 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp71b10c9266k10 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 5 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ut hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp71b10c9266k10 3 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs rv lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 6 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp71b10c9266k0 1 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 7 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ut hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 8 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ut hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 9 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut cm hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lp71b10c9266k3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp71b10c9266k3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp71b10c9266k4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lp71b10c9266k4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos un ut la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71b10c9266k7 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut g0x0 wax0 wax1 wax2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp71b10c9266k2 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k8 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut lm high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp71b10c9266k2 2 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lp71b10c9266k2 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp71b10c9266k9 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x100

section ProofsLocalPay71PriceProofF12863x239
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp1a9eb8ce5cr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp1a9eb8ce5cr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp1a9eb8ce5cr2:FQ.R:=.le (.mul (2) (.k 1024)) (.v 0)
private noncomputable def lp1a9eb8ce5cr3:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def lp1a9eb8ce5cr4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp1a9eb8ce5cr5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp1a9eb8ce5cr6:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp1a9eb8ce5cr7:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def lp1a9eb8ce5cr8:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp1a9eb8ce5cr9:FQ.R:=.le (.add (.k 1380) (.k 1)) (.v 1)
private noncomputable def lp1a9eb8ce5cr10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 345))
private noncomputable def lp1a9eb8ce5cr11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp1a9eb8ce5cr12:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp1a9eb8ce5cr13:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def lp1a9eb8ce5cr14:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def lp1a9eb8ce5cr15:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp1a9eb8ce5cr16:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp1a9eb8ce5cr17:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp1a9eb8ce5cr18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp1a9eb8ce5cr19:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 1024))
private noncomputable def lp1a9eb8ce5cr20:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lp1a9eb8ce5cr21:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 127))
private noncomputable def lp1a9eb8ce5cr22:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 1024))
private noncomputable def lp1a9eb8ce5cr23:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp1a9eb8ce5cr24:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp1a9eb8ce5cr25:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp1a9eb8ce5cr26:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 128))
private noncomputable def lp1a9eb8ce5cr27:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp1a9eb8ce5cr28:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp1a9eb8ce5cr29:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 1024))
private noncomputable def lp1a9eb8ce5cr30:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 127))
private noncomputable def lp1a9eb8ce5cr31:FQ.R:=.le (.k 1024) (.v 1)
private noncomputable def lp1a9eb8ce5cr32:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp1a9eb8ce5cr33:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 1024))
private noncomputable def lp1a9eb8ce5cr34:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 358))
private noncomputable def lp1a9eb8ce5cr35:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp1a9eb8ce5cr36:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp1a9eb8ce5cr37:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp1a9eb8ce5cr38:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def lp1a9eb8ce5cr39:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp1a9eb8ce5cr40:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lp1a9eb8ce5cr41:FQ.R:=.le (.k 1024) (.v 2)
private noncomputable def lp1a9eb8ce5cr42:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp1a9eb8ce5cr43:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp1a9eb8ce5cr44:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp1a9eb8ce5cr45:FQ.R:=.le (.v 5) (.k 682)
private noncomputable def lp1a9eb8ce5cr46:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lp1a9eb8ce5cr47:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp1a9eb8ce5cr48:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp1a9eb8ce5cr49:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp1a9eb8ce5cr50:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp1a9eb8ce5cr51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 3))
private noncomputable def lp1a9eb8ce5cr52:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 3))
private noncomputable def lp1a9eb8ce5cr53:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 5)
private noncomputable def lp1a9eb8ce5cr54:FQ.R:=.le (.v 4) (.k 684)
private noncomputable def lp1a9eb8ce5cr55:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp1a9eb8ce5cr56:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp1a9eb8ce5cr57:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp1a9eb8ce5cr58:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp1a9eb8ce5cr59:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1a9eb8ce5cr60:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp1a9eb8ce5cr61:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp1a9eb8ce5cr62:FQ.R:=.le (.k 1024) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp1a9eb8ce5cr63:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp1a9eb8ce5cr64:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp1a9eb8ce5cr65:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp1a9eb8ce5cr66:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1a9eb8ce5cr67:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def lp1a9eb8ce5cr68:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp1a9eb8ce5cr69:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp1a9eb8ce5cr70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 1024))
private noncomputable def lp1a9eb8ce5cr71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def lp1a9eb8ce5cr72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 1024))
private noncomputable def lp1a9eb8ce5cr73:FQ.R:=.le (.v 7) (.k 716)
private noncomputable def lp1a9eb8ce5cr74:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp1a9eb8ce5cr75:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp1a9eb8ce5cr76:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp1a9eb8ce5cr77:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def lp1a9eb8ce5cr78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 1024))
private noncomputable def lp1a9eb8ce5cr79:FQ.R:=.le (.v 7) (.k 852)
private noncomputable def lp1a9eb8ce5cr80:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def lp1a9eb8ce5cr81:FQ.R:=.le (.v 5) (.k 3)
private noncomputable def lp1a9eb8ce5cr82:FQ.R:=.le (.v 7) (.k 853)
private noncomputable def lp1a9eb8ce5cr83:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp1a9eb8ce5cr84:FQ.R:=.eq (.v 5) (.k 1024)
private noncomputable def lp1a9eb8ce5cr85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 7)) (.v 4))) (.mul (6) (.k 1024))
private noncomputable def lp1a9eb8ce5cr86:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 4))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp1a9eb8ce5cr87:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 7) (.v 3))
private noncomputable def lp1a9eb8ce5cr88:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 344))
private noncomputable def lp1a9eb8ce5cr89:FQ.R:=.le (.v 10) (.k 1307)
private noncomputable def lp1a9eb8ce5cr90:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp1a9eb8ce5cr91:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 5)) (.v 6)
private noncomputable def lp1a9eb8ce5cr92:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp1a9eb8ce5cr93:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def lp1a9eb8ce5cr94:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 8)) (.v 4)) (.v 9))
private noncomputable def lp1a9eb8ce5cr95:FQ.R:=.eq (.v 8) (.k 1024)
private noncomputable def lp1a9eb8ce5cr96:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 9)) (.v 2))) (.mul (6) (.k 1024))
private noncomputable def lp1a9eb8ce5cr97:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.v 4)) (.v 5))) (.mul (4) (.v 10))) (.mul (10) (.v 7))) (.mul (48) (.v 3))) (.k 28)) (.v 6)
private noncomputable def lp1a9eb8ce5cr98:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 1)
private noncomputable def lp1a9eb8ce5cr99:FQ.R:=.le (.v 6) (.k 1301)
private noncomputable def lp1a9eb8ce5cr100:FQ.R:=.le (.v 10) (.k 1380)
private noncomputable def lp1a9eb8ce5cr101:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def lp1a9eb8ce5cr102:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 3))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp1a9eb8ce5cr103:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 6))) (.v 5)) (.v 2))) (.mul (4) (.v 8))) (.mul (10) (.v 9))) (.mul (48) (.v 1))) (.k 28)) (.v 10)
private noncomputable def lp1a9eb8ce5cr104:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def lp1a9eb8ce5cr105:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 9))) (.mul (4) (.k 341))
private noncomputable def lp1a9eb8ce5cr106:FQ.R:=.le (.v 10) (.k 1329)
private noncomputable def lp1a9eb8ce5cr107:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11531089173) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1333246917) (.v 3))) (.mul (22480715911) (.sub (.v 4) (.v 5)))) (.mul (-21147452994) (.v 6))) (.mul (-1333254917) (.sub (.v 7) (.v 5)))) (.mul (2193752587) (.v 8))) (.mul (1580890758) (.v 9))) (.mul (2355349723) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (562662618) (.v 12))) (.mul (1612144097) (.v 13))) (.mul (166656924) (.v 14))) (.k 0)
private noncomputable def lp1a9eb8ce5cr108:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp1a9eb8ce5cr109:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp1a9eb8ce5cr110:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp1a9eb8ce5cr111:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp1a9eb8ce5cr112:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp1a9eb8ce5cr113:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp1a9eb8ce5cr114:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp1a9eb8ce5cr115:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp1a9eb8ce5cr116:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp1a9eb8ce5cr117:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp1a9eb8ce5cr118:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp1a9eb8ce5cr119:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp1a9eb8ce5cr120:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp1a9eb8ce5cr121:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def lp1a9eb8ce5cr122:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def lp1a9eb8ce5cr123:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp1a9eb8ce5cr124:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp1a9eb8ce5cr125:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp1a9eb8ce5cr126:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp1a9eb8ce5cr127:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp1a9eb8ce5cr128:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.neg (.k 2)))
private noncomputable def lp1a9eb8ce5cr129:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1a9eb8ce5cr130:FQ.R:=.le (.mul (1024) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1a9eb8ce5cr131:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp1a9eb8ce5cr132:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lp1a9eb8ce5cr133:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp1a9eb8ce5cr134:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp1a9eb8ce5cr135:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp1a9eb8ce5cr136:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp1a9eb8ce5cr137:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp1a9eb8ce5cr138:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp1a9eb8ce5cr139:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp1a9eb8ce5cr140:FQ.R:=.le (.mul (2) (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1a9eb8ce5cr141:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1a9eb8ce5cr142:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp1a9eb8ce5cr143:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp1a9eb8ce5cr144:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp1a9eb8ce5cr145:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp1a9eb8ce5cr146:FQ.R:=.le (.k 1024) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1a9eb8ce5cr147:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp1a9eb8ce5cr148:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1a9eb8ce5cr149:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp1a9eb8ce5cr150:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp1a9eb8ce5cr151:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp1a9eb8ce5cr152:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp1a9eb8ce5cr153:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp1a9eb8ce5cr154:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp1a9eb8ce5cr155:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp1a9eb8ce5cr156:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp1a9eb8ce5cr157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr158:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr159:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp1a9eb8ce5cr160:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr161:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr162:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr163:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp1a9eb8ce5cr164:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp1a9eb8ce5cr165:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp1a9eb8ce5cr166:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11531089173) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1333246917) (.v 3))) (.mul (22480715911) (.sub (.v 4) (.v 5)))) (.mul (-21147452994) (.v 6))) (.mul (-1333254917) (.sub (.v 7) (.v 5)))) (.mul (2193752587) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1580890758) (.v 9))) (.mul (2355349723) (.v 10))) (.mul (-12086784487) (.v 11))) (.mul (30000000100) (.v 12))) (.mul (562662618) (.v 13))) (.mul (1612144097) (.v 14))) (.mul (166656924) (.v 15))) (.k 0)
private noncomputable def lp1a9eb8ce5cr167:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp1a9eb8ce5cr168:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp1a9eb8ce5cr169:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp1a9eb8ce5cr170:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp1a9eb8ce5cr171:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp1a9eb8ce5cr172:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def lp1a9eb8ce5cr173:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def lp1a9eb8ce5cr174:FQ.R:=.le (.mul (3) (.k 1024)) (.v 14)
private noncomputable def lp1a9eb8ce5cr175:FQ.R:=.le (.mul (30) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr176:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def lp1a9eb8ce5cr177:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def lp1a9eb8ce5cr178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def lp1a9eb8ce5cr179:FQ.R:=.le (.mul (-13) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr180:FQ.R:=.le (.add (.k 921) (.k 1)) (.v 4)
private noncomputable def lp1a9eb8ce5cr181:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp1a9eb8ce5cr182:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp1a9eb8ce5cr183:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp1a9eb8ce5cr184:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def lp1a9eb8ce5cr185:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def lp1a9eb8ce5cr186:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 15)
private noncomputable def lp1a9eb8ce5cr187:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp1a9eb8ce5cr188:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp1a9eb8ce5cr189:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp1a9eb8ce5cr190:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp1a9eb8ce5cr191:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp1a9eb8ce5cr192:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def lp1a9eb8ce5cr193:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp1a9eb8ce5cr194:FQ.R:=.le (.mul (-15) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr195:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def lp1a9eb8ce5cr196:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def lp1a9eb8ce5cr197:FQ.R:=.le (.mul (-10) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr198:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp1a9eb8ce5cr199:FQ.R:=.le (.v 16) (.mul (2) (.k 1024))
private noncomputable def lp1a9eb8ce5cr200:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def lp1a9eb8ce5cr201:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr202:FQ.R:=.le (.v 16) (.mul (3) (.k 1024))
private noncomputable def lp1a9eb8ce5cr203:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def lp1a9eb8ce5cr204:FQ.R:=.le (.mul (6) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr205:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def lp1a9eb8ce5cr206:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp1a9eb8ce5cr207:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def lp1a9eb8ce5cr208:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp1a9eb8ce5cr209:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp1a9eb8ce5cr210:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp1a9eb8ce5cr211:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp1a9eb8ce5cr212:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp1a9eb8ce5cr213:FQ.R:=.eq (.v 11) (.mul (3) (.k 1024))
private noncomputable def lp1a9eb8ce5cr214:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp1a9eb8ce5cr215:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lp1a9eb8ce5cr216:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp1a9eb8ce5cr217:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp1a9eb8ce5cr218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def lp1a9eb8ce5cr219:FQ.R:=.le (.mul (0) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr220:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp1a9eb8ce5cr221:FQ.R:=.le (.v 4) (.k 921)
private noncomputable def lp1a9eb8ce5cr222:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp1a9eb8ce5cr223:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp1a9eb8ce5cr224:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp1a9eb8ce5cr225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def lp1a9eb8ce5cr226:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def lp1a9eb8ce5cr227:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr228:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 358))
private noncomputable def lp1a9eb8ce5cr229:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def lp1a9eb8ce5cr230:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1a9eb8ce5cr231:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp1a9eb8ce5cr232:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp1a9eb8ce5cr233:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr234:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1a9eb8ce5cr235:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def lp1a9eb8ce5cr236:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 341))
private noncomputable def lp1a9eb8ce5cr237:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1a9eb8ce5cr238:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 343))
private noncomputable def lp1a9eb8ce5cr239:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp1a9eb8ce5cr240:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp1a9eb8ce5cr241:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1a9eb8ce5cr242:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp1a9eb8ce5cr243:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 344))
private noncomputable def lp1a9eb8ce5cr244:FQ.R:=.le (.v 9) (.k 1307)
private noncomputable def lp1a9eb8ce5cr245:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def lp1a9eb8ce5cr246:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1a9eb8ce5cr247:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 16)
private noncomputable def lp1a9eb8ce5cr248:FQ.R:=.le (.mul (4) (.add (.k 345) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1a9eb8ce5cr249:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp1a9eb8ce5cr250:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp1a9eb8ce5cr251:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1a9eb8ce5cr252:FQ.R:=.le (.add (.k 1301) (.k 1)) (.v 9)
private noncomputable def lp1a9eb8ce5cr253:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 341))
private noncomputable def lp1a9eb8ce5cr254:FQ.R:=.le (.v 9) (.k 1329)
private noncomputable def lp1a9eb8ce5cr255:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def lp1a9eb8ce5cr256:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp1a9eb8ce5cr257:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def lp1a9eb8ce5cr258:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def lp1a9eb8ce5cr259:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp1a9eb8ce5cr260:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr261:FQ.R:=.le (.v 9) (.k 3358)
private noncomputable def lp1a9eb8ce5cr262:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp1a9eb8ce5cr263:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp1a9eb8ce5cr264:FQ.R:=.le (.add (.k 3358) (.k 1)) (.v 9)
private noncomputable def lp1a9eb8ce5cr265:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp1a9eb8ce5cr266:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr267:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp1a9eb8ce5cr268:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp1a9eb8ce5cr269:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr270:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1a9eb8ce5cr271:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp1a9eb8ce5cr272:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp1a9eb8ce5cr273:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1a9eb8ce5cr274:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr275:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp1a9eb8ce5cr276:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1a9eb8ce5cr277:FQ.R:=.eq (.v 11) (.mul (2) (.k 1024))
private noncomputable def lp1a9eb8ce5cr278:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def lp1a9eb8ce5cr279:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def lp1a9eb8ce5cr280:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def lp1a9eb8ce5cr281:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp1a9eb8ce5cr282:FQ.R:=.le (.v 17) (.mul (2) (.k 1024))
private noncomputable def lp1a9eb8ce5cr283:FQ.R:=.le (.v 17) (.mul (3) (.k 1024))
private noncomputable def lp1a9eb8ce5cr284:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def lp1a9eb8ce5cr285:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp1a9eb8ce5cr286:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp1a9eb8ce5cc0:List FQ.C:=[⟨[lp1a9eb8ce5cr0,lp1a9eb8ce5cr1],[1,1]⟩,⟨[lp1a9eb8ce5cr2,lp1a9eb8ce5cr3],[1,1]⟩,⟨[lp1a9eb8ce5cr1,lp1a9eb8ce5cr0],[1,1]⟩]
private theorem lp1a9eb8ce5ck0:FQ.allOk 1 lp1a9eb8ce5cc0=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc1:List FQ.C:=[⟨[lp1a9eb8ce5cr0,lp1a9eb8ce5cr4,lp1a9eb8ce5cr5],[1,2,1]⟩,⟨[lp1a9eb8ce5cr6,lp1a9eb8ce5cr7,lp1a9eb8ce5cr8],[1,1,1]⟩,⟨[lp1a9eb8ce5cr1,lp1a9eb8ce5cr9,lp1a9eb8ce5cr10],[2,1,1]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr12,lp1a9eb8ce5cr4],[2,1,1]⟩,⟨[lp1a9eb8ce5cr6,lp1a9eb8ce5cr13,lp1a9eb8ce5cr14],[1,1,1]⟩]
private theorem lp1a9eb8ce5ck1:FQ.allOk 2 lp1a9eb8ce5cc1=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc2:List FQ.C:=[⟨[lp1a9eb8ce5cr15,lp1a9eb8ce5cr16,lp1a9eb8ce5cr4,lp1a9eb8ce5cr17],[3,1,1,2]⟩]
private theorem lp1a9eb8ce5ck2:FQ.allOk 3 lp1a9eb8ce5cc2=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc3:List FQ.C:=[⟨[lp1a9eb8ce5cr15,lp1a9eb8ce5cr18,lp1a9eb8ce5cr19,lp1a9eb8ce5cr20,lp1a9eb8ce5cr21],[4,4,1,4,4]⟩,⟨[lp1a9eb8ce5cr22,lp1a9eb8ce5cr23,lp1a9eb8ce5cr24,lp1a9eb8ce5cr25,lp1a9eb8ce5cr26],[1,4,-4,4,4]⟩]
private theorem lp1a9eb8ce5ck3:FQ.allOk 5 lp1a9eb8ce5cc3=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc4:List FQ.C:=[⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr27,lp1a9eb8ce5cr28,lp1a9eb8ce5cr29,lp1a9eb8ce5cr30],[4,4,4,1,4]⟩,⟨[lp1a9eb8ce5cr15,lp1a9eb8ce5cr31,lp1a9eb8ce5cr32,lp1a9eb8ce5cr33,lp1a9eb8ce5cr34,lp1a9eb8ce5cr24,lp1a9eb8ce5cr35],[10,12,-6,1,10,-6,2]⟩,⟨[lp1a9eb8ce5cr15,lp1a9eb8ce5cr18,lp1a9eb8ce5cr36,lp1a9eb8ce5cr37,lp1a9eb8ce5cr38,lp1a9eb8ce5cr39,lp1a9eb8ce5cr40],[5,3,3,3,4,1,6]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr41,lp1a9eb8ce5cr42,lp1a9eb8ce5cr43,lp1a9eb8ce5cr44,lp1a9eb8ce5cr45],[3,3,4,3,1,2,8]⟩,⟨[lp1a9eb8ce5cr15,lp1a9eb8ce5cr18,lp1a9eb8ce5cr36,lp1a9eb8ce5cr46,lp1a9eb8ce5cr47,lp1a9eb8ce5cr48,lp1a9eb8ce5cr49],[5,3,3,4,1,3,6]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr31,lp1a9eb8ce5cr50,lp1a9eb8ce5cr51,lp1a9eb8ce5cr52,lp1a9eb8ce5cr53,lp1a9eb8ce5cr54],[3,4,3,1,2,3,8]⟩,⟨[lp1a9eb8ce5cr15,lp1a9eb8ce5cr18,lp1a9eb8ce5cr55,lp1a9eb8ce5cr56,lp1a9eb8ce5cr57,lp1a9eb8ce5cr58],[2,1,1,1,-3,1]⟩]
private theorem lp1a9eb8ce5ck4:FQ.allOk 6 lp1a9eb8ce5cc4=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc5:List FQ.C:=[⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr36,lp1a9eb8ce5cr37,lp1a9eb8ce5cr59,lp1a9eb8ce5cr60,lp1a9eb8ce5cr61,lp1a9eb8ce5cr62,lp1a9eb8ce5cr63],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr64,lp1a9eb8ce5cr65,lp1a9eb8ce5cr37,lp1a9eb8ce5cr66,lp1a9eb8ce5cr67,lp1a9eb8ce5cr68,lp1a9eb8ce5cr69,lp1a9eb8ce5cr70],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr64,lp1a9eb8ce5cr65,lp1a9eb8ce5cr37,lp1a9eb8ce5cr66,lp1a9eb8ce5cr67,lp1a9eb8ce5cr68,lp1a9eb8ce5cr69,lp1a9eb8ce5cr71],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr64,lp1a9eb8ce5cr65,lp1a9eb8ce5cr37,lp1a9eb8ce5cr66,lp1a9eb8ce5cr67,lp1a9eb8ce5cr69,lp1a9eb8ce5cr72,lp1a9eb8ce5cr73],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr64,lp1a9eb8ce5cr74,lp1a9eb8ce5cr75,lp1a9eb8ce5cr76,lp1a9eb8ce5cr77,lp1a9eb8ce5cr78,lp1a9eb8ce5cr79],[12,8,4,4,12,8,-3,12]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr74,lp1a9eb8ce5cr75,lp1a9eb8ce5cr76,lp1a9eb8ce5cr77,lp1a9eb8ce5cr78,lp1a9eb8ce5cr80,lp1a9eb8ce5cr81,lp1a9eb8ce5cr82],[3,3,1,4,4,-1,2,1,4]⟩]
private theorem lp1a9eb8ce5ck5:FQ.allOk 8 lp1a9eb8ce5cc5=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc6:List FQ.C:=[⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr50,lp1a9eb8ce5cr83,lp1a9eb8ce5cr84,lp1a9eb8ce5cr85,lp1a9eb8ce5cr86,lp1a9eb8ce5cr87,lp1a9eb8ce5cr88,lp1a9eb8ce5cr17,lp1a9eb8ce5cr89,lp1a9eb8ce5cr90],[105,2,105,60,120,-10,1,100,4,153,1,55]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr91,lp1a9eb8ce5cr92,lp1a9eb8ce5cr93,lp1a9eb8ce5cr94,lp1a9eb8ce5cr95,lp1a9eb8ce5cr96,lp1a9eb8ce5cr97,lp1a9eb8ce5cr98,lp1a9eb8ce5cr99,lp1a9eb8ce5cr100,lp1a9eb8ce5cr101],[406,106,600,406,812,1624,203,60,4060,166,240,406]⟩,⟨[lp1a9eb8ce5cr11,lp1a9eb8ce5cr74,lp1a9eb8ce5cr75,lp1a9eb8ce5cr76,lp1a9eb8ce5cr102,lp1a9eb8ce5cr77,lp1a9eb8ce5cr78,lp1a9eb8ce5cr103,lp1a9eb8ce5cr104,lp1a9eb8ce5cr105,lp1a9eb8ce5cr106,lp1a9eb8ce5cr82],[292,292,92,316,80,584,-139,8,16,32,8,236]⟩]
private theorem lp1a9eb8ce5ck6:FQ.allOk 11 lp1a9eb8ce5cc6=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc7:List FQ.C:=[⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr113,lp1a9eb8ce5cr114,lp1a9eb8ce5cr115,lp1a9eb8ce5cr116,lp1a9eb8ce5cr117,lp1a9eb8ce5cr118,lp1a9eb8ce5cr119,lp1a9eb8ce5cr120],[3,6581257761,32000,16150832037,55406749481,8000,90000000300,4742672274,59132085838,7066049169,18442411482,44999979500,3999756751,1687987854,4836432291,499970772]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr90,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr123,lp1a9eb8ce5cr124,lp1a9eb8ce5cr125,lp1a9eb8ce5cr126,lp1a9eb8ce5cr127,lp1a9eb8ce5cr128],[12,26325031044,6751951416,19345729164,138372846076,221626997924,32000,360000001200,18970689096,126884765964,115396589852,253769563928,1999883088,98620569288,244603246148,45443433765]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr124,lp1a9eb8ce5cr125,lp1a9eb8ce5cr126,lp1a9eb8ce5cr129,lp1a9eb8ce5cr127,lp1a9eb8ce5cr130],[12,26325031044,6751951416,19345729164,138372846076,221626997924,32000,360000001200,18970689096,126884765964,128000,1999883088,98620569288,253769435928,359999836000,17998925217]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr132,lp1a9eb8ce5cr125,lp1a9eb8ce5cr92,lp1a9eb8ce5cr133,lp1a9eb8ce5cr134,lp1a9eb8ce5cr135,lp1a9eb8ce5cr136],[4,8775010348,2250650472,6448576388,46124356692,73875655308,120000000400,6323563032,9421398892,15147811255,666627696,126884781964,119999988000,42294937988,84589843976,84589811976]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr90,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr125,lp1a9eb8ce5cr126,lp1a9eb8ce5cr137,lp1a9eb8ce5cr138,lp1a9eb8ce5cr127,lp1a9eb8ce5cr128],[4,8775010348,2250650472,6448576388,84589811976,46124356692,73875655308,120000000400,6323563032,42294921988,666627696,32873523096,32000,84589875976,35410112024,15147811255]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr125,lp1a9eb8ce5cr126,lp1a9eb8ce5cr137,lp1a9eb8ce5cr138,lp1a9eb8ce5cr129,lp1a9eb8ce5cr127,lp1a9eb8ce5cr130],[4,8775010348,2250650472,6448576388,46124356692,73875655308,120000000400,6323563032,42294921988,666627696,32873523096,32000,64000,84589811976,119999924000,5999641739]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr139,lp1a9eb8ce5cr125,lp1a9eb8ce5cr138,lp1a9eb8ce5cr133,lp1a9eb8ce5cr135,lp1a9eb8ce5cr136,lp1a9eb8ce5cr140],[1,2193752587,562662618,1612144097,11531081173,18468913827,30000000100,1580890758,2355349723,8000,166656924,5999649739,24000331261,21147460994,5999641739,15147811255]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr90,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr124,lp1a9eb8ce5cr125,lp1a9eb8ce5cr127,lp1a9eb8ce5cr135,lp1a9eb8ce5cr129,lp1a9eb8ce5cr141],[3,6581257761,1687987854,4836432291,17998925217,16594286302,55406749481,8000,90000000300,4742672274,17998957217,499970772,89999959000,49310284644,45443433765,7066049169]⟩]
private theorem lp1a9eb8ce5ck7:FQ.allOk 15 lp1a9eb8ce5cc7=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc8:List FQ.C:=[⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr109,lp1a9eb8ce5cr65,lp1a9eb8ce5cr142,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr143,lp1a9eb8ce5cr144,lp1a9eb8ce5cr123,lp1a9eb8ce5cr116,lp1a9eb8ce5cr145,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr148],[4,8775010348,2250650472,6448576388,279768499794,440198629345,14709265793,73875655308,120000000400,3968213309,15744961924,152773044271,6900730487,188939575088,24157027667,666627696,2355349723]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr109,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr149,lp1a9eb8ce5cr123,lp1a9eb8ce5cr116,lp1a9eb8ce5cr145,lp1a9eb8ce5cr150,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr151,lp1a9eb8ce5cr152],[108,236925279396,60767562744,174111562476,8486331405842,10047799907166,1994642693316,3240000010800,989477266548,7589378413422,576563768712,2272646816160,853681009320,465346464913,17998947792,52201367842,14132098338]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr142,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr154,lp1a9eb8ce5cr114,lp1a9eb8ce5cr123,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr151,lp1a9eb8ce5cr126,lp1a9eb8ce5cr155],[4,8775010348,2250650472,6448576388,124759586780,170709034524,21354213656,73875655308,120000000400,94853477480,42294921988,74050540256,45363470419,666627696,2107854344,32873523096,126471292640]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr143,lp1a9eb8ce5cr114,lp1a9eb8ce5cr145,lp1a9eb8ce5cr156,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr151,lp1a9eb8ce5cr126,lp1a9eb8ce5cr157],[60,131625155220,33759757080,96728645820,3142308027960,3197126394300,1108134829620,1800000006000,12829501880,634423829820,1084065336770,1133317257670,259570243025,9999415440,13243007204,493102846440,21147460994]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr142,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr154,lp1a9eb8ce5cr114,lp1a9eb8ce5cr123,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr151,lp1a9eb8ce5cr126,lp1a9eb8ce5cr158],[36,78975093132,20255854248,58037187492,364008525180,809171378036,571601800824,664880897772,1080000003600,474267419400,380654297892,634837039144,186946471651,5999649264,6323559832,295861707864,18970693896]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr114,lp1a9eb8ce5cr123,lp1a9eb8ce5cr150,lp1a9eb8ce5cr156,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr126,lp1a9eb8ce5cr159,lp1a9eb8ce5cr160],[4,8775010348,2250650472,6448576388,113668974628,164888058232,73875655308,120000000400,42294921988,68780904396,52145018168,42708459312,24284918979,666627696,32873523096,21354213656,3161781516]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr142,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr154,lp1a9eb8ce5cr114,lp1a9eb8ce5cr123,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr151,lp1a9eb8ce5cr126,lp1a9eb8ce5cr161],[60,131625155220,33759757080,96728645820,1302272984820,2023132524140,320313204840,1108134829620,1800000006000,1233095223240,634423829820,1079140280680,269420355205,9999415440,18970685896,493102846440,18970693896]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr142,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr154,lp1a9eb8ce5cr114,lp1a9eb8ce5cr123,lp1a9eb8ce5cr146,lp1a9eb8ce5cr147,lp1a9eb8ce5cr151,lp1a9eb8ce5cr126,lp1a9eb8ce5cr162],[12,26325031044,6751951416,19345729164,279425290860,425178089882,64062640968,221626965924,360000001200,284560432440,126884765964,214247164978,57045853357,1999883088,3161780716,98620569288,4742673474]⟩,⟨[lp1a9eb8ce5cr107,lp1a9eb8ce5cr108,lp1a9eb8ce5cr121,lp1a9eb8ce5cr122,lp1a9eb8ce5cr90,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr111,lp1a9eb8ce5cr112,lp1a9eb8ce5cr163,lp1a9eb8ce5cr132,lp1a9eb8ce5cr125,lp1a9eb8ce5cr127,lp1a9eb8ce5cr148,lp1a9eb8ce5cr164,lp1a9eb8ce5cr165,lp1a9eb8ce5cr129],[4,8775010348,2250650472,6448576388,35330213845,17860128016,73875655308,120000000400,3968213309,141321015380,5777098876,666627696,119999988000,2355349723,80284668634,11776748615,37482849516]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr167,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr171,lp1a9eb8ce5cr172,lp1a9eb8ce5cr173,lp1a9eb8ce5cr174,lp1a9eb8ce5cr175],[3,6581257761,14132194338,22363562877,55406741481,90000000300,4742672274,7066049169,24655142322,12425461680,3999740751,8000,38787248660,36260353461,1687987854,4836432291,499970772]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr172,lp1a9eb8ce5cr178,lp1a9eb8ce5cr179,lp1a9eb8ce5cr180,lp1a9eb8ce5cr127,lp1a9eb8ce5cr135],[12,26325031044,6751951416,19345729164,106230624072,138372974076,221626997924,32000,360000001200,18970689096,28264196676,145041413844,3999756751,1999883088,253769563928,359999836000,253769531928]⟩]
private theorem lp1a9eb8ce5ck8:FQ.allOk 16 lp1a9eb8ce5cc8=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc9:List FQ.C:=[⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr181,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr182,lp1a9eb8ce5cr183,lp1a9eb8ce5cr163,lp1a9eb8ce5cr184,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr186,lp1a9eb8ce5cr187],[4,2250650472,6448576388,158451520844,231042001342,5404934109,73875655308,120000000400,323913293,9421398892,5999649739,5999649739,66590894759,8775010348,81610362440,41409857763,666627696,60591245020]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr188,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr184,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr132,lp1a9eb8ce5cr186,lp1a9eb8ce5cr189],[20,11253252360,32242881940,153903099652,15277196300,453968184516,84589907976,600000002000,31617815160,47106994460,292527883004,238492367628,43875051740,309678489856,23147940468,12296665293,3333138480,253769563928]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr182,lp1a9eb8ce5cr114,lp1a9eb8ce5cr190,lp1a9eb8ce5cr183,lp1a9eb8ce5cr184,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr191,lp1a9eb8ce5cr192,lp1a9eb8ce5cr193,lp1a9eb8ce5cr194],[8,4501300944,12897152776,162090436407,147751310616,240000000800,11313879147,1333246917,18842797784,127494351633,1333246917,17550020696,45683730599,111172377450,124827985799,39018714485,15999027004,1333255392]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr11,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr190,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr119,lp1a9eb8ce5cr195,lp1a9eb8ce5cr196,lp1a9eb8ce5cr197,lp1a9eb8ce5cr198],[3,6581257761,11840526893,14132018338,55406741481,90000000300,4742672274,7066049169,49310284644,90624428503,26557656018,3999740751,8000,1687987854,4836432291,31721195491,499970772,31721195491]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr11,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr190,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr199,lp1a9eb8ce5cr200,lp1a9eb8ce5cr120,lp1a9eb8ce5cr201,lp1a9eb8ce5cr198],[3,6581257761,11840526893,14132018338,55406741481,90000000300,4742672274,7066049169,49310284644,90624428503,26557656018,3999740751,8000,31721195491,1687987854,4836432291,499970772,31721195491]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr11,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr190,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr202,lp1a9eb8ce5cr200,lp1a9eb8ce5cr203,lp1a9eb8ce5cr204,lp1a9eb8ce5cr198],[3,6581257761,11840526893,14132018338,55406741481,90000000300,4742672274,7066049169,49310284644,90624428503,26557656018,3999740751,8000,31721195491,1687987854,4836432291,499970772,31721195491]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr11,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr190,lp1a9eb8ce5cr184,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr205,lp1a9eb8ce5cr206,lp1a9eb8ce5cr207,lp1a9eb8ce5cr208,lp1a9eb8ce5cr198,lp1a9eb8ce5cr209],[3,11840526893,14132018338,55406741481,90000000300,4742672274,7066049169,49310284644,6581257761,26557656018,3999740751,8000,1687987854,4836432291,6418000320,499970772,31721195491,22696921486]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr167,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr171,lp1a9eb8ce5cr206,lp1a9eb8ce5cr207,lp1a9eb8ce5cr208,lp1a9eb8ce5cr210,lp1a9eb8ce5cr211,lp1a9eb8ce5cr212],[3,14132194338,22363562877,55406741481,90000000300,4742672274,7066049169,24655142322,12425461680,3999740751,8000,38787248660,4836432291,6418000320,499970772,1687987854,7336286151,-6581257761]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr167,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr171,lp1a9eb8ce5cr206,lp1a9eb8ce5cr208,lp1a9eb8ce5cr210,lp1a9eb8ce5cr211,lp1a9eb8ce5cr213,lp1a9eb8ce5cr214],[3,14132194338,22363562877,55406741481,90000000300,4742672274,7066049169,24655142322,12425461680,3999740751,8000,38787248660,4836432291,499970772,1687987854,7336286151,-4224247733,2193752587]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr167,lp1a9eb8ce5cr184,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr171,lp1a9eb8ce5cr206,lp1a9eb8ce5cr208,lp1a9eb8ce5cr198,lp1a9eb8ce5cr210,lp1a9eb8ce5cr211,lp1a9eb8ce5cr215],[6,58859320092,110813482962,180000000600,9485344548,14132098338,49310284644,326514882,53115312036,7999481502,16000,63442302982,9672864582,999941544,7066097169,3375975708,7606475133,12836000640]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr188,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr183,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr216,lp1a9eb8ce5cr217,lp1a9eb8ce5cr218,lp1a9eb8ce5cr119,lp1a9eb8ce5cr219],[12,26325031044,19345729164,156958762912,83062204346,303161530640,81534564716,360000001200,18970689096,28264196676,84589843976,190262682800,106230624072,76951549826,-167652048322,44767023109,6751951416,1999883088]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr188,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr183,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr220,lp1a9eb8ce5cr217,lp1a9eb8ce5cr178,lp1a9eb8ce5cr179,lp1a9eb8ce5cr221],[12,26325031044,6751951416,19345729164,238493327628,78479189456,384696095356,360000001200,18970689096,28264196676,84589843976,344165782452,187765188788,81534564716,-244603598148,44767023109,1999883088,153903099652]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr149,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr178,lp1a9eb8ce5cr179,lp1a9eb8ce5cr127,lp1a9eb8ce5cr222,lp1a9eb8ce5cr223],[20,43875051740,11253252360,32242881940,153903099652,453968184516,84589907976,600000002000,31617815160,422949219880,265803438116,23147940468,-253769563928,48961188573,3333138480,238492367628,47106994460,253769563928]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr178,lp1a9eb8ce5cr179,lp1a9eb8ce5cr133,lp1a9eb8ce5cr224,lp1a9eb8ce5cr135],[20,43875051740,11253252360,32242881940,153903099652,453968184516,84589907976,600000002000,31617815160,47106994460,265803438116,177051040120,-253769563928,48961188573,3333138480,84589267976,-253769563928,422949219880]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr109,lp1a9eb8ce5cr188,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr225,lp1a9eb8ce5cr119,lp1a9eb8ce5cr195,lp1a9eb8ce5cr201],[20,43875051740,153903099652,15277196300,453968184516,84589907976,600000002000,31617815160,47106994460,292527883004,238492367628,265803438116,23147940468,-253769563928,48961188573,11253252360,32242881940,3333138480]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr183,lp1a9eb8ce5cr185,lp1a9eb8ce5cr220,lp1a9eb8ce5cr217,lp1a9eb8ce5cr226,lp1a9eb8ce5cr120,lp1a9eb8ce5cr227,lp1a9eb8ce5cr228,lp1a9eb8ce5cr229,lp1a9eb8ce5cr127],[4,8775010348,2250650472,2292928564,95791369372,120000000400,6323563032,9421398892,21915682064,17399940244,10957857032,-32873539096,6812175433,6448576388,666627696,46368065056,76168687872,54252877808]⟩]
private theorem lp1a9eb8ce5ck9:FQ.allOk 17 lp1a9eb8ce5cc9=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc10:List FQ.C:=[⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr110,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr114,lp1a9eb8ce5cr183,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr226,lp1a9eb8ce5cr120,lp1a9eb8ce5cr227,lp1a9eb8ce5cr230],[12,26325031044,6751951416,43831716128,279215989436,243542679988,21915714064,360000001200,18970689096,28264196676,65747046192,206590061552,-65747046192,13547321460,14957597783,19345729164,1999883088,144191153608]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr135,lp1a9eb8ce5cr235,lp1a9eb8ce5cr127,lp1a9eb8ce5cr1,lp1a9eb8ce5cr236],[12,26325031044,19345729164,221626965924,360000001200,11904639927,173194613164,566818725264,585900411716,-90470030793,6751951416,1999883088,7066049169,183109040238,485959883392,359999964000,411084247041,326660123008]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr135,lp1a9eb8ce5cr127,lp1a9eb8ce5cr1,lp1a9eb8ce5cr237],[12,26325031044,19345729164,485959883392,221626965924,360000001200,11904639927,173194613164,566818725264,585900411716,-90470030793,6751951416,1999883088,7066049169,183109040238,359999964000,411084247041,159299760384]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr135,lp1a9eb8ce5cr238,lp1a9eb8ce5cr235,lp1a9eb8ce5cr239],[12,26325031044,19345729164,188880104312,221626965924,360000001200,548880068312,347795998760,1138241441760,1030340302324,-185707150209,6751951416,1999883088,18970689096,159299760384,47618559708,64062640968,554458218716]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr135,lp1a9eb8ce5cr241,lp1a9eb8ce5cr242,lp1a9eb8ce5cr1],[28,61425072436,45140034716,517129587156,840000002800,44264941224,495285071936,203148674544,445000807672,86178711016,415836882804,-79197154029,15754553304,4666393872,460229323344,65949792244,208710157184,1249682343812]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr135,lp1a9eb8ce5cr243,lp1a9eb8ce5cr239,lp1a9eb8ce5cr244,lp1a9eb8ce5cr245],[5,10968762935,8060720485,52868572485,92344569135,150000000500,97131412515,52868652485,166171227405,41318058010,2813313090,833284620,10573730497,61036346746,30518173373,715194494721,2669276707,581555217335]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr135,lp1a9eb8ce5cr242,lp1a9eb8ce5cr243,lp1a9eb8ce5cr239,lp1a9eb8ce5cr245],[2,4387505174,3224288194,26485982408,36937827654,60000000200,33514011592,10470354166,45114277306,13857946497,1125325236,333313848,3161781516,26549960064,5338553414,7936426618,234827685114,179236552794]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr135,lp1a9eb8ce5cr246,lp1a9eb8ce5cr245,lp1a9eb8ce5cr127,lp1a9eb8ce5cr247],[166,364162929442,267615920102,3065839695282,4980000016600,208341702706,1948296151312,-797694225870,411017773102,733526153839,93401994588,27665049384,54086163122,2620330090724,174643401530,6542965773662,3031703350688,1276466744186]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr135,lp1a9eb8ce5cr242,lp1a9eb8ce5cr245,lp1a9eb8ce5cr248],[2,4387505174,3224288194,14953054650,54086163122,36937827654,60000000200,3161781516,5474226950,20866885528,-14823897962,7534383465,1125325236,333313848,32873523096,17985679478,52765292154,4710699446]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr135,lp1a9eb8ce5cr242,lp1a9eb8ce5cr246,lp1a9eb8ce5cr249],[4,8775010348,6448576388,135436693608,73875655308,120000000400,6323563032,255436681608,35176861436,75882788384,59405268972,-11313879147,2250650472,666627696,65747046192,35971358956,9421398892,178526049116]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr135,lp1a9eb8ce5cr242,lp1a9eb8ce5cr246,lp1a9eb8ce5cr127,lp1a9eb8ce5cr250,lp1a9eb8ce5cr1],[4,8775010348,6448576388,73875655308,120000000400,6323563032,35176861436,75882788384,59405268972,-11313879147,2250650472,666627696,65747046192,35971358956,9421398892,119999988000,76910632492,255436681608]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr251,lp1a9eb8ce5cr135,lp1a9eb8ce5cr242,lp1a9eb8ce5cr245,lp1a9eb8ce5cr127,lp1a9eb8ce5cr252,lp1a9eb8ce5cr250,lp1a9eb8ce5cr239],[4,8775010348,6448576388,73875655308,120000000400,48347137948,13110003532,2250650472,666627696,2355349723,37482849516,61036346746,11776748615,141321015380,119999988000,3968213309,84669806155,159181143396]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr190,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr164,lp1a9eb8ce5cr253,lp1a9eb8ce5cr254,lp1a9eb8ce5cr255],[5,10968762935,8060720485,97131412515,565194509721,92344569135,150000000500,149999985000,52868652485,166171227405,41318058010,2813313090,833284620,10573730497,88963638254,30518173373,2669276707,581555217335]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr149,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr256,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr237,lp1a9eb8ce5cr253,lp1a9eb8ce5cr257],[8,17550020696,12897152776,1250877354884,147751310616,240000000800,106199840256,1490877330884,63235630320,438037619068,1975316012808,-497453791261,4501300944,1333255392,12647126064,480746046380,31745706472,1494596097820]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr190,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr164,lp1a9eb8ce5cr223,lp1a9eb8ce5cr253,lp1a9eb8ce5cr255],[2,4387505174,3224288194,33514011592,174827691114,36937827654,60000000200,59999994000,10470354166,45114277306,13857946497,1125325236,333313848,3161781516,33450033936,5338553414,7936426618,179236552794]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr11,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr190,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr164,lp1a9eb8ce5cr223,lp1a9eb8ce5cr255],[4,8775010348,6448576388,51155169948,36166530817,73875655308,120000000400,3968213309,119999988000,-10804998140,26737141668,19779466376,2250650472,666627696,2355349723,58963641254,26549960064,199744573228]⟩]
private theorem lp1a9eb8ce5ck10:FQ.allOk 17 lp1a9eb8ce5cc10=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc11:List FQ.C:=[⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr149,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr256,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr234,lp1a9eb8ce5cr258],[20,43875051740,32242881940,85140471735,82975335667,369378276540,600000002000,19841066545,305181733730,602165076068,78724809620,173194613164,1091963761636,-150783384655,11253252360,3333138480,11776748615,438694213804]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr259,lp1a9eb8ce5cr260,lp1a9eb8ce5cr261],[20,43875051740,32242881940,6528696334452,3145101295412,369378276540,600000002000,211474609940,2714746999400,2114746579400,4471228848540,-839232365175,11253252360,3333138480,164367615480,1268847979640,84589859976,137561904792]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr260,lp1a9eb8ce5cr251,lp1a9eb8ce5cr262],[4,8775010348,6448576388,166421616055,73875655308,120000000400,42294921988,126620694395,86521065225,39950227415,221389268398,-30284568243,2250650472,666627696,32873523096,3161781516,91210486371,54903250065]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr263,lp1a9eb8ce5cr259,lp1a9eb8ce5cr260,lp1a9eb8ce5cr127,lp1a9eb8ce5cr242,lp1a9eb8ce5cr1],[12,26325031044,19345729164,221626965924,360000001200,126884765964,168352709304,481746832452,-90853704729,6751951416,1999883088,98620569288,176117653768,34943514848,9485344548,325056449152,137561904792,329898430636]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr263,lp1a9eb8ce5cr251,lp1a9eb8ce5cr264,lp1a9eb8ce5cr239],[4,8775010348,6448576388,64000,73875655308,120000000400,42294921988,120000052000,16000,48347169948,1333246917,2250650472,666627696,32873523096,16000,84589859976,6323563032,166124408692]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr131,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr260,lp1a9eb8ce5cr133,lp1a9eb8ce5cr224,lp1a9eb8ce5cr135],[4,8775010348,6448576388,121613981828,73875655308,120000000400,9421398892,35410208024,56117569768,70353722872,160582277484,-30284568243,2250650472,666627696,3161781516,-318439093340,24499754608,84589843976]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr90,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr265,lp1a9eb8ce5cr266,lp1a9eb8ce5cr127,lp1a9eb8ce5cr267],[4,8775010348,6448576388,265141230212,73875655308,120000000400,42294921988,66794676596,189706922960,160582277484,-30284568243,2250650472,666627696,32873523096,80291618064,3161781516,263527236384,20940708332]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr90,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr265,lp1a9eb8ce5cr127,lp1a9eb8ce5cr268,lp1a9eb8ce5cr259,lp1a9eb8ce5cr269],[4,8775010348,6448576388,164949215318,73875655308,120000000400,42294921988,56117569768,160582277484,-30284568243,2250650472,666627696,32873523096,113688956362,163335221490,45853968264,70353722872,3161781516]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr90,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr256,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr127,lp1a9eb8ce5cr270,lp1a9eb8ce5cr1],[4,8775010348,6448576388,3325667688,73875655308,120000000400,42294921988,3972551600,-19700160360,41881416664,160582277484,-30284568243,2250650472,666627696,32873523096,183235618320,3161781516,181523944460]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr271,lp1a9eb8ce5cr272],[4,8775010348,6448576388,357174905052,37299808068,73875655308,120000000400,42294921988,439875084984,130168142024,400768027576,329210625004,-61902383403,2250650472,666627696,32873523096,21354213656,6323563032]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr177,lp1a9eb8ce5cr90,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr232,lp1a9eb8ce5cr119,lp1a9eb8ce5cr233,lp1a9eb8ce5cr126,lp1a9eb8ce5cr271,lp1a9eb8ce5cr272],[4,8775010348,6448576388,37299808068,357174905052,73875655308,120000000400,42294921988,477174893052,130168142024,400768027576,329210625004,-61902383403,2250650472,666627696,32873523096,21354213656,6323563032]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr183,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr172,lp1a9eb8ce5cr273,lp1a9eb8ce5cr274,lp1a9eb8ce5cr275],[108,236925279396,60767562744,174111562476,5901658093734,4702435839982,1994642693316,3240000010800,156604103526,714201601324,2121046751340,937706539476,2326182612320,400993394272,2206911791332,418531523673,17998947792,14132098338]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr172,lp1a9eb8ce5cr273,lp1a9eb8ce5cr274,lp1a9eb8ce5cr126,lp1a9eb8ce5cr259,lp1a9eb8ce5cr260],[4,8775010348,2250650472,6448576388,269439584124,97114227220,73875655308,120000000400,42294921988,84409717240,56117569768,45853968264,160582277484,30284568243,666627696,32873523096,24499754608,3161781516]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr90,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr256,lp1a9eb8ce5cr172,lp1a9eb8ce5cr273,lp1a9eb8ce5cr274,lp1a9eb8ce5cr126,lp1a9eb8ce5cr266],[4,8775010348,2250650472,6448576388,184849612148,73875655308,120000000400,42294921988,181523944460,3116714670,-22267671150,427918465,42309335129,160582277484,30284568243,666627696,32873523096,3161781516]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr273,lp1a9eb8ce5cr274,lp1a9eb8ce5cr126,lp1a9eb8ce5cr271,lp1a9eb8ce5cr272],[4,8775010348,2250650472,6448576388,357174905052,37299808068,73875655308,120000000400,42294921988,439875084984,130168142024,400768027576,329210625004,61902383403,666627696,32873523096,21354213656,6323563032]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr90,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr114,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr172,lp1a9eb8ce5cr273,lp1a9eb8ce5cr274,lp1a9eb8ce5cr126,lp1a9eb8ce5cr271,lp1a9eb8ce5cr272],[4,8775010348,2250650472,6448576388,37299808068,357174905052,73875655308,120000000400,42294921988,477174893052,130168142024,400768027576,329210625004,61902383403,666627696,32873523096,21354213656,6323563032]⟩]
private theorem lp1a9eb8ce5ck11:FQ.allOk 17 lp1a9eb8ce5cc11=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc12:List FQ.C:=[⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr65,lp1a9eb8ce5cr153,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr182,lp1a9eb8ce5cr114,lp1a9eb8ce5cr183,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr172,lp1a9eb8ce5cr194,lp1a9eb8ce5cr276],[4,8775010348,2250650472,6448576388,255742113916,178526049116,73875655308,120000000400,6323563032,9421398892,21915682064,62854955600,21121184544,47771434600,28111353784,59405268972,666627696,11313879147]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr182,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr277,lp1a9eb8ce5cr212,lp1a9eb8ce5cr278],[24,13503902832,38691458328,173370411474,443253931848,720000002400,33941637441,56528393352,3999740751,77161718547,194900260801,86143424191,43052846770,-61741979740,109739060752,-58262580960,-52650062088,3999766176]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr182,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr168,lp1a9eb8ce5cr231,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr213,lp1a9eb8ce5cr214,lp1a9eb8ce5cr278],[24,13503902832,38691458328,173370411474,443253931848,720000002400,33941637441,56528393352,3999740751,77161718547,194900260801,86143424191,43052846770,-61741979740,109739060752,-40712560264,17550020696,3999766176]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr176,lp1a9eb8ce5cr177,lp1a9eb8ce5cr109,lp1a9eb8ce5cr65,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr182,lp1a9eb8ce5cr114,lp1a9eb8ce5cr183,lp1a9eb8ce5cr168,lp1a9eb8ce5cr217,lp1a9eb8ce5cr240,lp1a9eb8ce5cr279,lp1a9eb8ce5cr215,lp1a9eb8ce5cr278],[16,9002601888,25794305552,115580274316,172211387080,295502621232,480000001600,22627758294,20353321647,2666493834,17332273921,101231609354,28727051614,-98565115520,130563169528,3741679248,35100041392,2666510784]⟩]
private theorem lp1a9eb8ce5ck12:FQ.allOk 17 lp1a9eb8ce5cc12=true:=by decide +kernel
@[reducible] private noncomputable def lp1a9eb8ce5cc13:List FQ.C:=[⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr109,lp1a9eb8ce5cr188,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr119,lp1a9eb8ce5cr195,lp1a9eb8ce5cr280,lp1a9eb8ce5cr197,lp1a9eb8ce5cr281],[10,21937525870,76951549826,7638598150,184689138270,300000001000,15808907580,23553497230,146263941502,119246183814,132901719058,11573970234,13332469170,42294953988,5626626180,16121440970,31721195491,1666569240,31721195491]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr109,lp1a9eb8ce5cr188,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr282,lp1a9eb8ce5cr200,lp1a9eb8ce5cr120,lp1a9eb8ce5cr201,lp1a9eb8ce5cr281],[10,21937525870,76951549826,7638598150,184689138270,300000001000,15808907580,23553497230,146263941502,119246183814,132901719058,11573970234,13332469170,42294953988,31721195491,5626626180,16121440970,1666569240,31721195491]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr108,lp1a9eb8ce5cr109,lp1a9eb8ce5cr188,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr185,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr283,lp1a9eb8ce5cr200,lp1a9eb8ce5cr203,lp1a9eb8ce5cr204,lp1a9eb8ce5cr281],[10,21937525870,76951549826,7638598150,184689138270,300000001000,15808907580,23553497230,146263941502,119246183814,132901719058,11573970234,13332469170,42294953988,31721195491,5626626180,16121440970,1666569240,31721195491]⟩,⟨[lp1a9eb8ce5cr166,lp1a9eb8ce5cr109,lp1a9eb8ce5cr142,lp1a9eb8ce5cr18,lp1a9eb8ce5cr118,lp1a9eb8ce5cr112,lp1a9eb8ce5cr131,lp1a9eb8ce5cr113,lp1a9eb8ce5cr183,lp1a9eb8ce5cr184,lp1a9eb8ce5cr168,lp1a9eb8ce5cr169,lp1a9eb8ce5cr170,lp1a9eb8ce5cr171,lp1a9eb8ce5cr284,lp1a9eb8ce5cr285,lp1a9eb8ce5cr207,lp1a9eb8ce5cr286,lp1a9eb8ce5cr281],[6,50107607034,2291579445,110813482962,180000000600,9485344548,14132098338,89697810156,72194192040,13162515522,3007705002,7999481502,24064746680,4269549119,3375975708,9672864582,85030192680,999941544,18048548010]⟩]
private theorem lp1a9eb8ce5ck13:FQ.allOk 18 lp1a9eb8ce5cc13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x239
