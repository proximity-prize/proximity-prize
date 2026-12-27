import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofG12863x363
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp3a80333f76r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp3a80333f76r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp3a80333f76r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp3a80333f76r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp3a80333f76r4:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp3a80333f76r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp3a80333f76r6:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def lp3a80333f76r7:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def lp3a80333f76r8:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def lp3a80333f76r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp3a80333f76r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp3a80333f76r11:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp3a80333f76r12:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def lp3a80333f76r13:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def lp3a80333f76r14:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp3a80333f76r15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp3a80333f76r16:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp3a80333f76r17:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp3a80333f76r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp3a80333f76r19:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp3a80333f76r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp3a80333f76r21:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp3a80333f76r22:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp3a80333f76r23:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp3a80333f76r24:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp3a80333f76r25:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp3a80333f76r26:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp3a80333f76r27:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp3a80333f76r28:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3a80333f76r29:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp3a80333f76r30:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp3a80333f76r31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def lp3a80333f76r32:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp3a80333f76r33:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 128))
private noncomputable def lp3a80333f76r34:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp3a80333f76r35:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp3a80333f76r36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp3a80333f76r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3a80333f76r38:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp3a80333f76r39:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp3a80333f76r40:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp3a80333f76r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp3a80333f76r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp3a80333f76r43:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp3a80333f76r44:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp3a80333f76r45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def lp3a80333f76r46:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp3a80333f76r47:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp3a80333f76r48:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp3a80333f76r49:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lp3a80333f76r50:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7508089148) (.v 3))) (.mul (16151988220) (.sub (.v 4) (.v 5)))) (.mul (-23660061368) (.v 6))) (.mul (-172718703) (.sub (.v 7) (.v 5)))) (.mul (3273111490) (.v 8))) (.mul (798963576) (.v 9))) (.mul (4605745889) (.v 10))) (.mul (2185075521) (.v 11))) (.mul (1156579993) (.v 12))) (.mul (1531915571) (.v 13))) (.mul (14393263) (.v 14))) (.mul (326579925) (.v 15))) (.k 0)
private noncomputable def lp3a80333f76r51:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp3a80333f76r52:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp3a80333f76r53:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp3a80333f76r54:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp3a80333f76r55:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp3a80333f76r56:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp3a80333f76r57:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp3a80333f76r58:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp3a80333f76r59:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp3a80333f76r60:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp3a80333f76r61:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp3a80333f76r62:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp3a80333f76r63:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp3a80333f76r64:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp3a80333f76r65:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp3a80333f76r66:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r67:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp3a80333f76r68:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp3a80333f76r69:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp3a80333f76r70:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp3a80333f76r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp3a80333f76r72:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp3a80333f76r73:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r74:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp3a80333f76r75:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3a80333f76r76:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp3a80333f76r77:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp3a80333f76r78:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp3a80333f76r79:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp3a80333f76r80:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp3a80333f76r81:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp3a80333f76r82:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp3a80333f76r83:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp3a80333f76r84:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp3a80333f76r85:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp3a80333f76r86:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp3a80333f76r87:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp3a80333f76r88:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp3a80333f76r89:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp3a80333f76r90:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp3a80333f76r91:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp3a80333f76r92:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp3a80333f76r93:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def lp3a80333f76r94:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp3a80333f76r95:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp3a80333f76r96:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp3a80333f76r97:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def lp3a80333f76r98:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def lp3a80333f76r99:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp3a80333f76r100:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp3a80333f76r101:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp3a80333f76r102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp3a80333f76r103:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp3a80333f76r104:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp3a80333f76r105:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp3a80333f76r106:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp3a80333f76r107:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp3a80333f76r108:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp3a80333f76r109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp3a80333f76r110:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp3a80333f76r111:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp3a80333f76r112:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp3a80333f76r113:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp3a80333f76r114:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp3a80333f76r115:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp3a80333f76r116:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp3a80333f76r117:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp3a80333f76r118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp3a80333f76r119:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp3a80333f76r120:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp3a80333f76r121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp3a80333f76r122:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp3a80333f76r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp3a80333f76r124:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp3a80333f76r125:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp3a80333f76r126:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp3a80333f76r127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp3a80333f76r128:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp3a80333f76r129:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp3a80333f76r130:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp3a80333f76r131:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp3a80333f76r132:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp3a80333f76r133:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp3a80333f76r134:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def lp3a80333f76r135:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3a80333f76r136:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def lp3a80333f76r137:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp3a80333f76r138:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp3a80333f76r139:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp3a80333f76r140:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7508089148) (.v 3))) (.mul (16151988220) (.sub (.v 4) (.v 5)))) (.mul (-23660061368) (.v 6))) (.mul (-172718703) (.sub (.v 7) (.v 5)))) (.mul (3273111490) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (798963576) (.v 9))) (.mul (4605745889) (.v 10))) (.mul (-14250298934) (.v 11))) (.mul (2185075521) (.v 12))) (.mul (1156579993) (.v 13))) (.mul (1531915571) (.v 14))) (.mul (14393263) (.v 15))) (.mul (326579925) (.v 16))) (.k 0)
private noncomputable def lp3a80333f76r141:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp3a80333f76r142:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp3a80333f76r143:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r144:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp3a80333f76r145:FQ.R:=.le (.mul (-6) (.k 128)) (.v 16)
private noncomputable def lp3a80333f76r146:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp3a80333f76r147:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp3a80333f76r148:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp3a80333f76r149:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp3a80333f76r150:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp3a80333f76r151:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp3a80333f76r152:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp3a80333f76r153:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp3a80333f76r154:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp3a80333f76r155:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3a80333f76r156:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp3a80333f76r157:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp3a80333f76r158:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp3a80333f76r159:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp3a80333f76r160:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp3a80333f76r161:FQ.R:=.le (.mul (9) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r162:FQ.R:=.le (.mul (3) (.k 128)) (.v 16)
private noncomputable def lp3a80333f76r163:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3a80333f76r164:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def lp3a80333f76r165:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp3a80333f76r166:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def lp3a80333f76r167:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def lp3a80333f76r168:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def lp3a80333f76r169:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp3a80333f76r170:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp3a80333f76r171:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp3a80333f76r172:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp3a80333f76r173:FQ.R:=.le (.mul (15) (.k 128)) (.v 16)
private noncomputable def lp3a80333f76r174:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp3a80333f76r175:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r176:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def lp3a80333f76r177:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lp3a80333f76r178:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def lp3a80333f76r179:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def lp3a80333f76r180:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def lp3a80333f76r181:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp3a80333f76r182:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp3a80333f76r183:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lp3a80333f76r184:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def lp3a80333f76r185:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp3a80333f76r186:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp3a80333f76r187:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp3a80333f76r188:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lp3a80333f76r189:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp3a80333f76r190:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp3a80333f76r191:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp3a80333f76r192:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp3a80333f76r193:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3a80333f76r194:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3a80333f76r195:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp3a80333f76r196:FQ.R:=.le (.mul (-5) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r197:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp3a80333f76r198:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp3a80333f76r199:FQ.R:=.le (.mul (2) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r200:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp3a80333f76r201:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def lp3a80333f76r202:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp3a80333f76r203:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def lp3a80333f76r204:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp3a80333f76r205:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp3a80333f76r206:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp3a80333f76r207:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r208:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp3a80333f76r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp3a80333f76r210:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def lp3a80333f76r211:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3a80333f76r212:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp3a80333f76r213:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r214:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lp3a80333f76r215:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def lp3a80333f76r216:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def lp3a80333f76r217:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def lp3a80333f76r218:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp3a80333f76r219:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp3a80333f76r220:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp3a80333f76r221:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp3a80333f76r222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp3a80333f76r223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp3a80333f76r224:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lp3a80333f76r225:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp3a80333f76r226:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp3a80333f76r227:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp3a80333f76r228:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp3a80333f76r229:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3a80333f76r230:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp3a80333f76r231:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp3a80333f76r232:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp3a80333f76r233:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp3a80333f76r234:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp3a80333f76r235:FQ.R:=.le (.mul (-8) (.k 128)) (.v 15)
private noncomputable def lp3a80333f76r236:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3a80333f76r237:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp3a80333f76r238:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def lp3a80333f76r239:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp3a80333f76r240:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def lp3a80333f76r241:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def lp3a80333f76r242:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def lp3a80333f76r243:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def lp3a80333f76r244:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp3a80333f76r245:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp3a80333f76r246:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp3a80333f76r247:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lp3a80333f76r248:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp3a80333f76r249:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp3a80333f76r250:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp3a80333f76r251:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp3a80333f76r252:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lp3a80333f76r253:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def lp3a80333f76r254:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
private noncomputable def lp3a80333f76r255:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lp3a80333f76r256:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lp3a80333f76r257:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp3a80333f76r258:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lp3a80333f76r259:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp3a80333f76r260:FQ.R:=.le (.sub (.v 19) (.k 128)) (.v 13)
private noncomputable def lp3a80333f76r261:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lp3a80333f76r262:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def lp3a80333f76c0:List FQ.C:=[⟨[lp3a80333f76r0,lp3a80333f76r1],[1,1]⟩,⟨[lp3a80333f76r1,lp3a80333f76r0],[1,1]⟩,⟨[lp3a80333f76r2,lp3a80333f76r3],[1,1]⟩]
private theorem lp3a80333f76k0:FQ.allOk 1 lp3a80333f76c0=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c1:List FQ.C:=[⟨[lp3a80333f76r4,lp3a80333f76r5,lp3a80333f76r6],[4,1,1]⟩,⟨[lp3a80333f76r4,lp3a80333f76r5,lp3a80333f76r7],[4,1,1]⟩,⟨[lp3a80333f76r4,lp3a80333f76r5,lp3a80333f76r8],[4,1,1]⟩]
private theorem lp3a80333f76k1:FQ.allOk 2 lp3a80333f76c1=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c2:List FQ.C:=[⟨[lp3a80333f76r9,lp3a80333f76r10],[1,1]⟩,⟨[lp3a80333f76r11,lp3a80333f76r12],[1,1]⟩,⟨[lp3a80333f76r13,lp3a80333f76r14],[1,1]⟩,⟨[lp3a80333f76r14,lp3a80333f76r13],[1,1]⟩]
private theorem lp3a80333f76k2:FQ.allOk 3 lp3a80333f76c2=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c3:List FQ.C:=[⟨[lp3a80333f76r15,lp3a80333f76r16,lp3a80333f76r17,lp3a80333f76r18,lp3a80333f76r19],[4,4,4,1,4]⟩,⟨[lp3a80333f76r20,lp3a80333f76r21,lp3a80333f76r22,lp3a80333f76r23,lp3a80333f76r24,lp3a80333f76r25],[2,1,1,1,-3,1]⟩]
private theorem lp3a80333f76k3:FQ.allOk 6 lp3a80333f76c3=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c4:List FQ.C:=[⟨[lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r26,lp3a80333f76r27,lp3a80333f76r28,lp3a80333f76r29,lp3a80333f76r30,lp3a80333f76r31,lp3a80333f76r32],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r26,lp3a80333f76r27,lp3a80333f76r28,lp3a80333f76r29,lp3a80333f76r30,lp3a80333f76r33,lp3a80333f76r32],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r26,lp3a80333f76r27,lp3a80333f76r28,lp3a80333f76r29,lp3a80333f76r30,lp3a80333f76r34,lp3a80333f76r32],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp3a80333f76r15,lp3a80333f76r35,lp3a80333f76r36,lp3a80333f76r27,lp3a80333f76r37,lp3a80333f76r38,lp3a80333f76r39,lp3a80333f76r40,lp3a80333f76r41],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp3a80333f76r15,lp3a80333f76r35,lp3a80333f76r36,lp3a80333f76r27,lp3a80333f76r37,lp3a80333f76r38,lp3a80333f76r39,lp3a80333f76r40,lp3a80333f76r42],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp3a80333f76k4:FQ.allOk 8 lp3a80333f76c4=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c5:List FQ.C:=[⟨[lp3a80333f76r20,lp3a80333f76r21,lp3a80333f76r26,lp3a80333f76r43,lp3a80333f76r44,lp3a80333f76r45,lp3a80333f76r46,lp3a80333f76r47,lp3a80333f76r48,lp3a80333f76r49],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp3a80333f76k5:FQ.allOk 9 lp3a80333f76c5=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c6:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r56,lp3a80333f76r57,lp3a80333f76r58,lp3a80333f76r59,lp3a80333f76r60,lp3a80333f76r61,lp3a80333f76r62,lp3a80333f76r63,lp3a80333f76r64],[1,3273111490,13659116281,2185075521,798963576,4605745889,7319190649,8660078868,7319190649,7680791851,16000,-7508073148,1156579993,1531915571,14393263,326579925]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r15,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r56,lp3a80333f76r57,lp3a80333f76r58,lp3a80333f76r59,lp3a80333f76r60,lp3a80333f76r61,lp3a80333f76r62,lp3a80333f76r63,lp3a80333f76r65,lp3a80333f76r66],[1,3273111490,13659116281,798963576,4605745889,7319190649,8660078868,7319190649,7680791851,16000,-7508073148,1156579993,1531915571,14393263,2185075521,326579925]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r70,lp3a80333f76r71,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r74,lp3a80333f76r75,lp3a80333f76r76,lp3a80333f76r77],[6,19638668940,6939479958,30723135404,133915170894,15361615702,15361615702,13110453126,4793781456,86359578,-3840404605,9191493426,1959479550,118553519192,111237232804,95875617102,27634475334]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r15,lp3a80333f76r78,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r70,lp3a80333f76r71,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r74,lp3a80333f76r75,lp3a80333f76r76,lp3a80333f76r79],[1,3273111490,1156579993,29999987000,16000,2185075521,798963576,4605745889,14393263,-1920198076,1531915571,326579925,29999997000,23660061368,15979269517,7680791851]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r68,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r76,lp3a80333f76r82],[1,3273111490,1156579993,18169948316,22810270788,11830038684,11830038684,2185075521,798963576,4605745889,5490113052,3994817266,14393263,1531915571,326579925,15979269517,27809308201]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r83,lp3a80333f76r84,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r86],[1,3273111490,1156579993,30000003000,2185075521,798963576,4605745889,3994817266,14393263,1531915571,326579925,29999997000,11830038684,15979269517,23660061368,27809308201]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r59,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r83,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r87],[1,3273111490,1156579993,22319195149,2185075521,798963576,4605745889,7680807851,3994817266,14393263,1531915571,326579925,-1340888219,15979269517,23660061368,15979269517]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r53,lp3a80333f76r70,lp3a80333f76r71,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r74,lp3a80333f76r75,lp3a80333f76r76,lp3a80333f76r77],[6,19638668940,6939479958,9191493426,30723135404,133915170894,15361615702,15361615702,4793781456,86359578,-3840404605,13110453126,1959479550,118553519192,111237232804,95875617102,27634475334]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r78,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r70,lp3a80333f76r71,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r74,lp3a80333f76r75,lp3a80333f76r76,lp3a80333f76r79],[1,3273111490,1156579993,1531915571,29999987000,16000,798963576,4605745889,14393263,-1920198076,2185075521,326579925,29999997000,23660061368,15979269517,7680791851]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r76,lp3a80333f76r82],[1,3273111490,1156579993,1531915571,18169948316,22810270788,11830038684,11830038684,798963576,4605745889,5490113052,3994817266,14393263,2185075521,326579925,15979269517,27809308201]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r83,lp3a80333f76r84,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r86],[1,3273111490,1156579993,1531915571,30000003000,798963576,4605745889,3994817266,14393263,2185075521,326579925,29999997000,11830038684,15979269517,23660061368,27809308201]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r59,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r83,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r87],[1,3273111490,1156579993,1531915571,22319195149,798963576,4605745889,7680807851,3994817266,14393263,2185075521,326579925,-1340888219,15979269517,23660061368,15979269517]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r91,lp3a80333f76r80,lp3a80333f76r59,lp3a80333f76r92,lp3a80333f76r70,lp3a80333f76r93,lp3a80333f76r94],[1,3273111490,1156579993,1531915571,29999987000,2185075521,798963576,4605745889,1504625136,5263152603,23660061368,2417655248,15979269517,14393263,3994817266,326579925]⟩]
private theorem lp3a80333f76k6:FQ.allOk 16 lp3a80333f76c6=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c7:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r57,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r99,lp3a80333f76r100],[4,13092445960,4626319972,6127662284,1649599444,377230784,8740302084,78661045964,18422979550,4006,57355286604,31958535028,-41821016199,57573052,1306319700,1065284768,94640317484]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r104,lp3a80333f76r105,lp3a80333f76r106],[2,6546222980,2313159986,3063831142,15076773992,40824892176,23325294635,4370151042,15979269517,58402078848,-11743680334,28786526,6767777739,653159850,2448675707,798963576,12886987174]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r107,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r108],[36,117832013640,41636879748,55148960556,1238660378784,1143118399084,78662718756,143813419644,4006,287626851306,231965793168,1139389672608,-211386233994,518157468,121819999302,11756877300,14381342365]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r57,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r109,lp3a80333f76r110],[20,65462229800,23131599860,30638311420,66487815440,44331705620,43701510420,208766229340,92114917780,169076292180,244330841260,55669128740,-117436803340,287865260,6531598500,6443493587,1546142173]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r104,lp3a80333f76r111],[2,6546222980,2313159986,3063831142,31958579046,31548039138,12886987174,3994813874,4370151042,15979269517,39330522982,-11743680334,28786526,6767777739,653159850,11984453640,798963576]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r112],[2,6546222980,2313159986,3063831142,10652883686,15568767618,12886987174,15979267514,4370151042,5326423840,15979269517,31340887222,-11743680334,28786526,6767777739,653159850,133160596]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r113],[2,6546222980,2313159986,3063831142,15979307526,26221615298,12886987174,15979267514,4370151042,2663211920,15979269517,36667311062,-11743680334,28786526,6767777739,653159850,66580298]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r115,lp3a80333f76r106],[40,130924459600,46263199720,61276622840,812465263145,669577301100,515479406840,87403020840,319585390340,1070094548680,-234873606680,575730520,135355554780,13063197000,2448675707,13530595813,208766229340]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r108],[40,130924459600,46263199720,61276622840,1376289179565,1270131323080,87403020840,159792755260,319585390340,257739703420,1265988445000,-234873606680,575730520,135355554780,13063197000,2003,15979269517]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r57,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r110],[2,6546222980,2313159986,3063831142,36855926454,47527302646,4370151042,7989635760,9211489775,2003,12886987174,15979267514,31340887222,-11743680334,28786526,653159850,798963576]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r111],[2,6546222980,2313159986,3063831142,10889614240,7579131858,23968903274,4370151042,15979269517,4897351414,31340887222,-11743680334,28786526,6767777739,653159850,399481788,399481788]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r112],[2,6546222980,2313159986,3063831142,23539870860,15568767618,15979267514,4370151042,5326423840,15979269517,12886987174,31340887222,-11743680334,28786526,6767777739,653159850,133160596]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r113],[2,6546222980,2313159986,3063831142,28866294700,26221615298,15979267514,4370151042,2663211920,15979269517,12886987174,36667311062,-11743680334,28786526,6767777739,653159850,66580298]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r57,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r117,lp3a80333f76r106],[40,130924459600,46263199720,61276622840,71758738205,186091383100,87403020840,184229835560,560829099320,599999940000,528870716160,-234873606680,575730520,13063197000,2448675707,13530595813,208766229340]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r118],[2,6546222980,2313159986,3063831142,10889614240,7579131858,23968903274,4370151042,15979269517,4897351414,31340887222,-11743680334,28786526,6767777739,653159850,399481788,399481788]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r57,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r119,lp3a80333f76r106],[260,851008987400,300710798180,398298048460,567911266930,4241335770800,568119635460,1344353165990,732951871220,3167047738780,-1526678443420,3742248380,146859234850,84910780500,22681690002,13530595813,1221674532580]⟩]
private theorem lp3a80333f76k7:FQ.allOk 17 lp3a80333f76c7=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c8:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r57,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r111],[1,3273111490,1156579993,1531915571,14980583050,27758469203,2448675707,2185075521,4605745889,7989633757,11984451637,15670443611,-5871840167,14393263,326579925,199740894,199740894]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r57,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r114,lp3a80333f76r120,lp3a80333f76r106],[80,261848919200,92526399440,122553245680,124188053820,1352606508160,174806041680,496912333000,142258447680,1057741432320,-469747213360,1151461040,128452661880,26126394000,8763235932,1932942259,340214768320]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r120,lp3a80333f76r108],[240,785546757600,277579198320,367659737040,8257735618200,7620788739680,524418125040,958756130960,1917512342040,1546438460880,7595930830240,-1409241640080,3454383120,812133328680,78379182000,2003,95875605084]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r110],[2,6546222980,2313159986,3063831142,20876658940,15568767618,15979267514,4370151042,7989635760,15979269517,12886987174,31340887222,-11743680334,28786526,6767777739,653159850,798963576]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r104,lp3a80333f76r121],[2,6546222980,2313159986,3063831142,8892205300,31548039138,3994813874,4370151042,15979269517,12886987174,39330522982,-11743680334,28786526,6767777739,653159850,11984453640,798963576]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r115,lp3a80333f76r106],[80,261848919200,92526399440,122553245680,1833067961385,1486075144620,1030958813680,174806041680,639170780680,2238136125640,-469747213360,1151461040,270711109560,26126394000,2448675707,29509867333,490992729890]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r108],[20,65462229800,23131599860,30638311420,559274532765,635065361090,128869851710,43701510420,79896497810,159792695170,632994062260,-117436803340,287865260,67677777390,6531598500,2003,7989633757]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r110],[2,6546222980,2313159986,3063831142,7989671766,15568767618,12886987174,15979267514,4370151042,7989635760,15979269517,31340887222,-11743680334,28786526,6767777739,653159850,798963576]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r111],[22,72008452780,25444759846,33702142562,219715379466,275121708678,117787951634,175771942654,48071661462,175771964687,408666845522,-129180483674,316651786,74445555129,7184758350,2396890728,6391708608]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r74,lp3a80333f76r117,lp3a80333f76r106],[80,261848919200,92526399440,122553245680,1621156160340,174806041680,639170780680,995265510915,62475921405,-469747213360,1151461040,270711109560,26126394000,2448675707,409468738170,29509867333,490992729890]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r123,lp3a80333f76r108],[40,130924459600,46263199720,61276622840,1118549526220,1270131323080,257739703420,87403020840,159792755260,319585390340,1265988445000,-234873606680,575730520,135355554780,13063197000,2003,15979269517]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r118],[22,72008452780,25444759846,33702142562,337503331100,275121708678,175771942654,48071661462,175771964687,117787951634,408666845522,-129180483674,316651786,74445555129,7184758350,2396890728,6391708608]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r74,lp3a80333f76r119,lp3a80333f76r106],[500,1636555745000,578289996500,765957785500,9984676665460,1092537760500,3994817379250,5814648767390,206037837950,-2935920083500,7196631500,1691944434750,163289962500,22681690002,3370700965220,29509867333,2994929893480]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r119,lp3a80333f76r108],[120,392773378800,138789599160,183829868520,3355648498540,3810394209600,773219230440,262209062520,479378105540,958756171020,3797965335000,-704620820040,1727191560,406066664340,39189591000,2003,47937802542]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r74,lp3a80333f76r109,lp3a80333f76r110],[6,19638668940,6939479958,9191493426,68814461482,13110453126,44845566220,47937808551,17784302582,52269343786,-35231041002,86359578,20303333217,1959479550,57676991846,1043832947,1353057781]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r111],[22,72008452780,25444759846,33702142562,337503331100,275121708678,175771942654,48071661462,175771964687,117787951634,408666845522,-129180483674,316651786,74445555129,7184758350,2396890728,6391708608]⟩]
private theorem lp3a80333f76k8:FQ.allOk 17 lp3a80333f76c8=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c9:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r74,lp3a80333f76r120,lp3a80333f76r106],[1040,3404035949600,1202843192720,1593192193840,20484832737760,2272478541840,8309220148840,12495803631900,1254834988260,-6106713773680,14968993520,3519244424280,339643122000,61342651524,6208389616200,29509867333,6087806815240]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r120,lp3a80333f76r108],[240,785546757600,277579198320,367659737040,6711297157320,7620788739680,1546438460880,524418125040,958756130960,1917512342040,7595930830240,-1409241640080,3454383120,812133328680,78379182000,2003,95875605084]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r115],[120,392773378800,138789599160,183829868520,2238136125640,262209062520,552689506680,-704620820040,1727191560,39189591000,31649715131,3925761628580,2694858204770,1917512342040,1866553817055,6022710471800,16288099429]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r117],[80,261848919200,92526399440,122553245680,1057741432320,174806041680,368459671120,-469747213360,1151461040,26126394000,15670443611,2399999760000,1416516483170,1278341561360,1325809708515,3472203666900,16288099429]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r118],[120,392773378800,138789599160,183829868520,1586612148480,262209062520,552689506680,-704620820040,1727191560,39189591000,31649715131,3599999640000,2043334227610,1917512342040,1866553817055,5045424506060,16288099429]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r119],[480,1571093515200,555158396640,735319474080,6020686605340,1048836250080,2210758026720,-2818483280160,6908766240,156758364000,94022661666,14399998560000,8173336910440,7670049368160,7629096262510,20181698024240,16288099429]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r122,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r120],[1040,3404035949600,1202843192720,1593192193840,13750638620160,2272478541840,4789975724560,-6106713773680,14968993520,339643122000,220003866372,31199996880000,18251833286920,16618440297680,16991204719260,44812885681120,16288099429]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r74,lp3a80333f76r115,lp3a80333f76r106],[60,196386689400,69394799580,91914934260,490843899505,131104531260,331348724895,479378085510,1654115337160,-352310410020,863595780,203033332170,19594795500,2448675707,2230404451460,21520231573,386609615220]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r108],[20,65462229800,23131599860,30638311420,688144444565,635065461240,43701510420,79896477780,159792695170,128869871740,632994102320,-117436803340,287865260,67677777390,6531598500,2003,7989633757]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r110],[2,6546222980,2313159986,3063831142,36855926454,15568767618,4370151042,7989635760,15979267514,15979269517,12886987174,31340887222,-11743680334,28786526,6767777739,653159850,798963576]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r111],[10,32731114900,11565799930,15319155710,250194127290,157740195690,21850755210,79896337570,79896347585,64434935870,196652614910,-58718401670,143932630,33838888695,3265799250,1198445364,2796372516]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r112],[2,6546222980,2313159986,3063831142,39519138374,15568767618,4370151042,5326423840,15979267514,15979269517,12886987174,31340887222,-11743680334,28786526,6767777739,653159850,133160596]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r113],[2,6546222980,2313159986,3063831142,44845562214,26221615298,4370151042,2663211920,15979267514,15979269517,12886987174,36667311062,-11743680334,28786526,6767777739,653159850,66580298]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r74,lp3a80333f76r117,lp3a80333f76r106],[60,196386689400,69394799580,91914934260,1252597255860,131104531260,479378085510,761753356355,31552717885,-352310410020,863595780,203033332170,19594795500,2448675707,276493107290,21520231573,386609615220]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r123,lp3a80333f76r108],[40,130924459600,46263199720,61276622840,1376289229640,1270131323080,87403020840,159792755260,319585390340,257739703420,1265988445000,-234873606680,575730520,135355554780,13063197000,2003,15979269517]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r111],[10,32731114900,11565799930,15319155710,105862853850,157740195690,64434935870,79896337570,21850755210,79896347585,196652614910,-58718401670,143932630,33838888695,3265799250,1198445364,2796372516]⟩]
private theorem lp3a80333f76k9:FQ.allOk 17 lp3a80333f76c9=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c10:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r118],[10,32731114900,11565799930,15319155710,170297789720,157740195690,79896337570,21850755210,79896347585,64434935870,196652614910,-58718401670,143932630,33838888695,3265799250,1198445364,2796372516]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r74,lp3a80333f76r119,lp3a80333f76r106],[20,65462229800,23131599860,30638311420,417532418620,43701510420,159792695170,240703608170,1078874570,-117436803340,287865260,67677777390,6531598500,1193773158,118592723660,1132643767,128869871740]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r119,lp3a80333f76r108],[120,392773378800,138789599160,183829868520,4128867728980,3810394209600,262209062520,479378105540,958756171020,773219230440,3797965335000,-704620820040,1727191560,406066664340,39189591000,2003,47937802542]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r111],[10,32731114900,11565799930,15319155710,170297789720,157740195690,79896337570,21850755210,79896347585,64434935870,196652614910,-58718401670,143932630,33838888695,3265799250,1198445364,2796372516]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r116,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r73,lp3a80333f76r127,lp3a80333f76r74,lp3a80333f76r120,lp3a80333f76r106],[800,2618489192000,925263994400,1225532456800,16701296744800,1748060416800,6391707806800,10013243207580,564171115620,-4697472133600,11514610400,2707111095600,261263940000,61342651524,3973511184840,21520231573,5154794869600]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r73,lp3a80333f76r99,lp3a80333f76r127,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125],[240,785546757600,277579198320,367659737040,2675316476820,524418125040,1105379013360,-1326257003390,3454383120,78379182000,16596927338,70980238113,7199999280000,4719662757840,3835024684080,5240528901065,11356837617360]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r128,lp3a80333f76r89,lp3a80333f76r58,lp3a80333f76r129,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r103,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r99],[2,6546222980,2313159986,3063831142,2663243920,71496209926,36855894454,7989633757,15979269517,47320154736,2003,-9080468414,28786526,6767777739,4370151042,653159850,532642384]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r128,lp3a80333f76r52,lp3a80333f76r130,lp3a80333f76r58,lp3a80333f76r129,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r131,lp3a80333f76r132,lp3a80333f76r73],[42,137470682580,48576359706,64340453982,1510041830640,331704165714,3523819112870,55927436299,91773171882,111854872598,2335982057136,42063,-414399637974,604517046,4229674755,29326795437,13716356850]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r128,lp3a80333f76r130,lp3a80333f76r58,lp3a80333f76r129,lp3a80333f76r97,lp3a80333f76r98,lp3a80333f76r131,lp3a80333f76r132,lp3a80333f76r65,lp3a80333f76r66],[42,137470682580,48576359706,64340453982,1510041830640,331704165714,3523819112870,55927436299,111854872598,2335982057136,42063,-414399637974,604517046,4229674755,29326795437,91773171882,13716356850]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r57,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r99,lp3a80333f76r100,lp3a80333f76r66],[4,13092445960,4626319972,6127662284,1649599444,377230784,8740302084,78661045964,18422979550,4006,57355286604,31958535028,-41821016199,57573052,1065284768,94640317484,1306319700]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r99,lp3a80333f76r103,lp3a80333f76r105,lp3a80333f76r66],[60,196386689400,69394799580,91914934260,985833367385,1905197465340,131104531260,239688952620,479378085510,386609735400,1898982787680,-352310389990,863595780,4006,203033332170,23968901271,19594795500]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r57,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r99,lp3a80333f76r114,lp3a80333f76r66],[180,589160068200,208184398740,275744802780,1043082738065,241246242060,315478217040,393313593780,2120142306120,829034260020,2839209163980,2857738838520,-1053842950970,2590787340,617655818,70980238113,58784386500]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r103,lp3a80333f76r104,lp3a80333f76r121,lp3a80333f76r66],[2,6546222980,2313159986,3063831142,31548039138,8892205300,3994813874,4370151042,15979269517,3994781874,39330522982,-11743680334,28786526,6767777739,11984453640,798963576,653159850]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r56,lp3a80333f76r80,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r99,lp3a80333f76r103,lp3a80333f76r122,lp3a80333f76r74,lp3a80333f76r66],[600,1963866894000,693947995800,919149342600,1311045312600,10379552132340,828151378730,2810966417365,3965628875470,8366692196890,-3197342111620,8635957800,65152397716,47518883965,141960476226,9633306003110,195947955000]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r99,lp3a80333f76r122,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r66],[300,981933447000,346973997900,459574671300,2989244405460,655522656300,1381723766700,-1598671055810,4317978900,32576198858,70980238113,8999999100000,5189776066170,4793780855100,6580236225545,12776442259440,97973977500]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r56,lp3a80333f76r80,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r99,lp3a80333f76r103,lp3a80333f76r127,lp3a80333f76r74,lp3a80333f76r66],[480,1571093515200,555158396640,735319474080,1048836250080,9439325515680,1277683166630,2556354165715,2557341036730,6646033598770,-2652514006780,6908766240,33193854676,345596138995,141960476226,7753964961230,156758364000]⟩]
private theorem lp3a80333f76k10:FQ.allOk 17 lp3a80333f76c10=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c11:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r99,lp3a80333f76r127,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r66],[240,785546757600,277579198320,367659737040,2675316476820,524418125040,1105379013360,-1326257003390,3454383120,16596927338,70980238113,7199999280000,4719662757840,3835024684080,5240528901065,11356837617360,78379182000]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r57,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r99,lp3a80333f76r100,lp3a80333f76r66],[4,13092445960,4626319972,6127662284,1649599444,377230784,8740302084,78661045964,18422979550,4006,57355286604,31958535028,41821016199,57573052,1065284768,94640317484,1306319700]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r99,lp3a80333f76r103,lp3a80333f76r105,lp3a80333f76r66],[60,196386689400,69394799580,91914934260,985833367385,1905197465340,131104531260,239688952620,479378085510,386609735400,1898982787680,352310389990,863595780,4006,203033332170,23968901271,19594795500]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r57,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r99,lp3a80333f76r114,lp3a80333f76r66],[180,589160068200,208184398740,275744802780,1043082738065,241246242060,315478217040,393313593780,2120142306120,829034260020,2839209163980,2857738838520,1053842950970,2590787340,617655818,70980238113,58784386500]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r36,lp3a80333f76r95,lp3a80333f76r102,lp3a80333f76r52,lp3a80333f76r89,lp3a80333f76r80,lp3a80333f76r58,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r103,lp3a80333f76r104,lp3a80333f76r121,lp3a80333f76r66],[2,6546222980,2313159986,3063831142,31548039138,8892205300,3994813874,4370151042,15979269517,3994781874,39330522982,11743680334,28786526,6767777739,11984453640,798963576,653159850]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r56,lp3a80333f76r80,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r99,lp3a80333f76r103,lp3a80333f76r122,lp3a80333f76r74,lp3a80333f76r66],[600,1963866894000,693947995800,919149342600,1311045312600,10379552132340,828151378730,2810966417365,3965628875470,8366692196890,3197342111620,8635957800,65152397716,47518883965,141960476226,9633306003110,195947955000]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r99,lp3a80333f76r122,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r66],[300,981933447000,346973997900,459574671300,2989244405460,655522656300,1381723766700,1598671055810,4317978900,32576198858,70980238113,8999999100000,5189776066170,4793780855100,6580236225545,12776442259440,97973977500]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r52,lp3a80333f76r96,lp3a80333f76r126,lp3a80333f76r89,lp3a80333f76r56,lp3a80333f76r80,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r99,lp3a80333f76r103,lp3a80333f76r127,lp3a80333f76r74,lp3a80333f76r66],[480,1571093515200,555158396640,735319474080,1048836250080,9439325515680,1277683166630,2556354165715,2557341036730,6646033598770,2652514006780,6908766240,33193854676,345596138995,141960476226,7753964961230,156758364000]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r99,lp3a80333f76r127,lp3a80333f76r83,lp3a80333f76r124,lp3a80333f76r76,lp3a80333f76r85,lp3a80333f76r125,lp3a80333f76r66],[240,785546757600,277579198320,367659737040,2675316476820,524418125040,1105379013360,1326257003390,3454383120,16596927338,70980238113,7199999280000,4719662757840,3835024684080,5240528901065,11356837617360,78379182000]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r68,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r107,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104],[6,19638668940,6939479958,69742936494,19178925754,32938814374,32938814374,13110453126,27634475334,4793781456,67423650258,53775620737,86359578,9191493426,1959479550,95875617102,233659955672,119226868564]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r74,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104,lp3a80333f76r114],[6,19638668940,6939479958,129975914568,9276853038,23351251462,23351251462,13110453126,27634475334,53775620737,86359578,9191493426,1959479550,86594976152,95875617102,310360458968,119226868564,2396890728]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r68,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r74,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104,lp3a80333f76r122],[6,19638668940,6939479958,115283860326,31340887222,31340887222,13110453126,27634475334,14692054242,67757483317,86359578,9191493426,1959479550,39944378870,95875617102,350308637768,79278689764,2396890728]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r68,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r52,lp3a80333f76r54,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104,lp3a80333f76r127],[6,19638668940,6939479958,91314953046,15983071450,39330522982,39330522982,13110453126,27634475334,38660961522,69754892257,86359578,9191493426,1959479550,95875617102,342319002008,87268325524,2396890728]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r91,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r74,lp3a80333f76r75,lp3a80333f76r138,lp3a80333f76r139,lp3a80333f76r131],[36,117832013640,41636879748,414680883306,250801518684,78662718756,19551196958,829198589316,46057454813,518157468,55148960556,11756877300,1079999892000,391023867052,346059804484,46057458890,9211491778]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r54,lp3a80333f76r107,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104],[6,19638668940,6939479958,9191493426,69742936494,19178925754,32938814374,32938814374,27634475334,4793781456,67423650258,53775620737,86359578,13110453126,1959479550,95875617102,233659955672,119226868564]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r54,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r74,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104,lp3a80333f76r114],[6,19638668940,6939479958,9191493426,129975914568,9276853038,23351251462,23351251462,27634475334,53775620737,86359578,13110453126,1959479550,86594976152,95875617102,310360458968,119226868564,2396890728]⟩]
private theorem lp3a80333f76k11:FQ.allOk 17 lp3a80333f76c11=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c12:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r54,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r74,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104,lp3a80333f76r122],[6,19638668940,6939479958,9191493426,115283860326,31340887222,31340887222,27634475334,14692054242,67757483317,86359578,13110453126,1959479550,39944378870,95875617102,350308637768,79278689764,2396890728]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r54,lp3a80333f76r80,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r76,lp3a80333f76r137,lp3a80333f76r104,lp3a80333f76r127],[6,19638668940,6939479958,9191493426,91314953046,15983071450,39330522982,39330522982,27634475334,38660961522,69754892257,86359578,13110453126,1959479550,95875617102,342319002008,87268325524,2396890728]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r68,lp3a80333f76r15,lp3a80333f76r53,lp3a80333f76r91,lp3a80333f76r81,lp3a80333f76r70,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r74,lp3a80333f76r75,lp3a80333f76r138,lp3a80333f76r139,lp3a80333f76r131],[36,117832013640,41636879748,55148960556,414680883306,250801518684,19551196958,829198589316,46057454813,518157468,78662718756,11756877300,1079999892000,391023867052,346059804484,46057458890,9211491778]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r141,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r144,lp3a80333f76r63,lp3a80333f76r145],[6,6939479958,100624790848,39907190966,15361615702,15361615702,13110453126,4793781456,27634475334,40606666434,19638668940,156611340944,38039661792,-3581325871,86359578,111237232804,9191493426,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r142,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r144,lp3a80333f76r147,lp3a80333f76r148,lp3a80333f76r145],[6,6939479958,9191493426,100624790848,39907190966,15361615702,15361615702,13110453126,4793781456,27634475334,40606666434,38039661792,-3581325871,86359578,111237232804,156611340944,-19638668940,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r142,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r144,lp3a80333f76r149,lp3a80333f76r150,lp3a80333f76r145],[6,6939479958,9191493426,100624790848,39907190966,15361615702,15361615702,13110453126,4793781456,27634475334,40606666434,38039661792,-3581325871,86359578,111237232804,-150065117964,6546222980,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r142,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r144,lp3a80333f76r151,lp3a80333f76r152,lp3a80333f76r145],[6,6939479958,9191493426,100624790848,39907190966,15361615702,15361615702,13110453126,4793781456,27634475334,40606666434,38039661792,-3581325871,86359578,111237232804,136972672004,19638668940,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r141,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r153,lp3a80333f76r154,lp3a80333f76r155,lp3a80333f76r156,lp3a80333f76r62,lp3a80333f76r145],[6,9191493426,211862023652,15361615702,15361615702,13110453126,4793781456,27634475334,40606666434,19638668940,5466917174,77946852758,71330041838,39907190966,3840404605,86359578,6939479958,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r142,lp3a80333f76r157,lp3a80333f76r158,lp3a80333f76r159,lp3a80333f76r160,lp3a80333f76r161,lp3a80333f76r162,lp3a80333f76r163,lp3a80333f76r164,lp3a80333f76r103],[2,6546222980,48000,120000000000,4370151042,1597927152,15979269517,59999994000,-15016178296,28500597868,2313159986,3063831142,28786526,653159850,47320154736,15361615702,6767777739]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r165,lp3a80333f76r89,lp3a80333f76r142,lp3a80333f76r157,lp3a80333f76r158,lp3a80333f76r159,lp3a80333f76r160,lp3a80333f76r161,lp3a80333f76r162,lp3a80333f76r163,lp3a80333f76r166],[2,6546222980,246234513043,52319216149,52319216149,4370151042,1597927152,13535555478,9211491778,96957642447,-51973778743,28500597868,2313159986,3063831142,28786526,653159850,84277755183,141596032745]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r142,lp3a80333f76r157,lp3a80333f76r158,lp3a80333f76r159,lp3a80333f76r160,lp3a80333f76r161,lp3a80333f76r162,lp3a80333f76r167,lp3a80333f76r168],[4,13092445960,94682959641,16892275629,16892275629,8740302084,3195854304,18422983556,27071110956,25359774528,64607952880,57001195736,4626319972,6127662284,57573052,1306319700,80809353697,60855758214]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r102,lp3a80333f76r169,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r91,lp3a80333f76r170,lp3a80333f76r158,lp3a80333f76r171,lp3a80333f76r172,lp3a80333f76r161,lp3a80333f76r173],[2,6546222980,12679887264,44638390298,2131260737,172718703,4370151042,1597927152,394874003,8816617775,14325303484,29999997000,28500597868,2313159986,3063831142,28786526,653159850]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r142,lp3a80333f76r158,lp3a80333f76r174,lp3a80333f76r63,lp3a80333f76r175,lp3a80333f76r176,lp3a80333f76r177,lp3a80333f76r76,lp3a80333f76r178],[4,13092445960,4626319972,99172835232,48453262176,48453262176,8740302084,3195854304,18422983556,25359774528,57001195736,-11940596841,6127662284,57573052,1306319700,112370340244,63917078068,114636555124]⟩]
private theorem lp3a80333f76k12:FQ.allOk 17 lp3a80333f76c12=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c13:List FQ.C:=[⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r130,lp3a80333f76r179,lp3a80333f76r180,lp3a80333f76r58,lp3a80333f76r129,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r131,lp3a80333f76r132,lp3a80333f76r66],[42,137470682580,48576359706,64340453982,1510041830640,331704165714,3523819112870,91773171882,111854872598,55927436299,55927436299,2335982057136,42063,-414399637974,604517046,4229674755,29326795437,13716356850]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r181,lp3a80333f76r182,lp3a80333f76r179,lp3a80333f76r58,lp3a80333f76r129,lp3a80333f76r116,lp3a80333f76r133,lp3a80333f76r134,lp3a80333f76r77,lp3a80333f76r132,lp3a80333f76r66],[4,13092445960,4626319972,6127662284,18967993920,37321959904,8740302084,7989633757,15979267514,7989633757,78660973952,15979271520,111854972652,-39466632188,57573052,5639566340,3195854304,1306319700]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r130,lp3a80333f76r179,lp3a80333f76r180,lp3a80333f76r58,lp3a80333f76r129,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r131,lp3a80333f76r132,lp3a80333f76r66],[42,137470682580,48576359706,64340453982,1510041830640,331704165714,3523819112870,91773171882,111854872598,55927436299,55927436299,2335982057136,42063,414399637974,604517046,4229674755,29326795437,13716356850]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r52,lp3a80333f76r181,lp3a80333f76r182,lp3a80333f76r179,lp3a80333f76r58,lp3a80333f76r129,lp3a80333f76r116,lp3a80333f76r135,lp3a80333f76r136,lp3a80333f76r77,lp3a80333f76r132,lp3a80333f76r66],[4,13092445960,4626319972,6127662284,18967993920,37321959904,8740302084,7989633757,15979267514,7989633757,78660973952,15979271520,111854972652,39466632188,57573052,5639566340,3195854304,1306319700]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r52,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r183,lp3a80333f76r70,lp3a80333f76r71,lp3a80333f76r72,lp3a80333f76r73,lp3a80333f76r75,lp3a80333f76r76,lp3a80333f76r100,lp3a80333f76r184,lp3a80333f76r82],[1,3273111490,1156579993,10000007000,10000001000,10000001000,2185075521,798963576,4605745889,19999986000,14393263,-1920198076,1531915571,326579925,23660061368,15979269517,19999986000,19999986000,42319181149]⟩,⟨[lp3a80333f76r50,lp3a80333f76r51,lp3a80333f76r67,lp3a80333f76r88,lp3a80333f76r36,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r183,lp3a80333f76r70,lp3a80333f76r71,lp3a80333f76r65,lp3a80333f76r66,lp3a80333f76r75,lp3a80333f76r76,lp3a80333f76r100,lp3a80333f76r184,lp3a80333f76r82],[1,3273111490,1156579993,1531915571,10000007000,10000001000,10000001000,798963576,4605745889,19999986000,14393263,-1920198076,2185075521,326579925,23660061368,15979269517,19999986000,19999986000,42319181149]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r78,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r185,lp3a80333f76r90,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r187,lp3a80333f76r144,lp3a80333f76r188],[4,4626319972,6127662284,81442595699,30723135857,30723236840,8740302084,3195853851,18422983556,453,63917076709,453,13092445960,83925402736,25359774981,57573052,63917076256,1306319700]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r190,lp3a80333f76r187,lp3a80333f76r191,lp3a80333f76r188],[10,11565799930,15319155710,175354155006,36685807202,88677973674,62681770438,62681770438,21850755210,7989635760,46057458890,22559259130,32731114900,112702591168,63399436320,12138864459,143932630,111237232804,3265799250]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r65,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r191,lp3a80333f76r63,lp3a80333f76r145],[30,34697399790,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,98193344700,338107773504,37711987047,431797890,333711698412,45957467130,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r191,lp3a80333f76r147,lp3a80333f76r148,lp3a80333f76r145],[30,34697399790,45957467130,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,37711987047,431797890,333711698412,338107773504,-98193344700,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r191,lp3a80333f76r149,lp3a80333f76r150,lp3a80333f76r145],[30,34697399790,45957467130,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,37711987047,431797890,333711698412,-305376658604,32731114900,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r97,lp3a80333f76r143,lp3a80333f76r191,lp3a80333f76r151,lp3a80333f76r152,lp3a80333f76r145],[30,34697399790,45957467130,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,37711987047,431797890,333711698412,239914428804,98193344700,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r61,lp3a80333f76r185,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r142,lp3a80333f76r153,lp3a80333f76r154,lp3a80333f76r192,lp3a80333f76r156,lp3a80333f76r135,lp3a80333f76r145],[1,1156579993,1531915571,30062278557,15885011436,2185075521,798963576,4605745889,4370887011,798963576,3273111490,8945134977,10977187444,1806227769,17268370763,14393263,3518129228,326579925]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r61,lp3a80333f76r185,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r142,lp3a80333f76r153,lp3a80333f76r154,lp3a80333f76r192,lp3a80333f76r193,lp3a80333f76r73,lp3a80333f76r145],[1,1156579993,1531915571,30062278557,15885011436,2185075521,798963576,4605745889,4370887011,798963576,3273111490,8945134977,10977187444,1806227769,17268370763,3474949439,14393263,326579925]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r61,lp3a80333f76r185,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r142,lp3a80333f76r153,lp3a80333f76r154,lp3a80333f76r192,lp3a80333f76r194,lp3a80333f76r143,lp3a80333f76r145],[1,1156579993,1531915571,30062278557,15885011436,2185075521,798963576,4605745889,4370887011,798963576,3273111490,8945134977,10977187444,1806227769,17268370763,3474949439,14393263,326579925]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r157,lp3a80333f76r62,lp3a80333f76r195,lp3a80333f76r196,lp3a80333f76r197,lp3a80333f76r198,lp3a80333f76r176],[3,9819334470,50312395424,19953595483,7680807851,7680807851,6555226563,2396890728,13817237667,20303333217,68486336002,19019830896,-7162651742,3469739979,4595746713,43179789,27809308201,27809308201,979739775]⟩]
private theorem lp3a80333f76k13:FQ.allOk 18 lp3a80333f76c13=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c14:List FQ.C:=[⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r15,lp3a80333f76r95,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r157,lp3a80333f76r159,lp3a80333f76r63,lp3a80333f76r199,lp3a80333f76r197,lp3a80333f76r200,lp3a80333f76r201],[3,9819334470,50312395424,19953595483,7680807851,7680807851,6555226563,2396890728,13817237667,20303333217,68486336002,19019830896,-7162651742,3469739979,4595746713,43179789,27809308201,27809308201,979739775]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r68,lp3a80333f76r95,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r165,lp3a80333f76r89,lp3a80333f76r157,lp3a80333f76r158,lp3a80333f76r159,lp3a80333f76r160,lp3a80333f76r161,lp3a80333f76r197,lp3a80333f76r202,lp3a80333f76r162,lp3a80333f76r203],[6,19638668940,103191795490,118553519192,15361615702,15361615702,13110453126,4793781456,40606666434,27634475334,-14325303484,85501793604,6939479958,9191493426,86359578,126234345043,126234345043,1959479550,141231457282]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r165,lp3a80333f76r186,lp3a80333f76r157,lp3a80333f76r158,lp3a80333f76r159,lp3a80333f76r160,lp3a80333f76r161,lp3a80333f76r162,lp3a80333f76r163,lp3a80333f76r164,lp3a80333f76r74,lp3a80333f76r204],[18,58916006820,747258943005,540000054000,39331359378,9775598479,172483204081,23028729445,-319375440224,256505380812,20818439874,27574480278,259078734,5878438650,610111228184,414599294658,516971216555,4605745889]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r146,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r205,lp3a80333f76r206,lp3a80333f76r133,lp3a80333f76r62,lp3a80333f76r207,lp3a80333f76r145],[6,19638668940,9191493426,180717791882,52319216149,72679893264,72679893264,13110453126,4793781456,27634475334,31958539034,83053716762,38039661792,87677077503,-84277755183,25077812910,6939479958,86359578,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r208,lp3a80333f76r206,lp3a80333f76r209,lp3a80333f76r66,lp3a80333f76r201,lp3a80333f76r210],[48,157109351520,55515839664,73531947408,624348241120,187822893092,812169982212,104883625008,38350251648,221075802672,255668312272,1015138044108,184339820424,406084991106,-849576196470,112945425777,690876624,15675836400,526062465018]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r186,lp3a80333f76r142,lp3a80333f76r206,lp3a80333f76r158,lp3a80333f76r209,lp3a80333f76r66,lp3a80333f76r201,lp3a80333f76r211],[1,3273111490,1156579993,1531915571,6624513176,34558361971,3312244588,3312244588,2185075521,798963576,4605745889,2255925913,14495092735,-2255925913,9738447108,-220899993,14393263,326579925,14779662279]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r208,lp3a80333f76r206,lp3a80333f76r212,lp3a80333f76r62,lp3a80333f76r195,lp3a80333f76r213,lp3a80333f76r162],[10,32731114900,125363780876,49990374130,125363540876,21850755210,7989635760,38994304854,7063154036,48555462366,79971476268,717425882,62681770438,-111237232804,12570662349,11565799930,15319155710,143932630,3265799250]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r208,lp3a80333f76r206,lp3a80333f76r174,lp3a80333f76r63,lp3a80333f76r175,lp3a80333f76r176,lp3a80333f76r214],[3,9819334470,3469739979,126698842573,33658200194,72679893264,6555226563,2396890728,13817237667,15979269517,129203935884,55359777528,36339946632,-85977416343,12538906455,4595746713,43179789,979739775,87677077503]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r206,lp3a80333f76r158,lp3a80333f76r174,lp3a80333f76r63,lp3a80333f76r175,lp3a80333f76r176,lp3a80333f76r177,lp3a80333f76r74,lp3a80333f76r76,lp3a80333f76r215],[1,3273111490,1156579993,6339943632,30000003000,2185075521,798963576,4605745889,7680807851,29611914636,-1877022287,1531915571,14393263,326579925,31340885219,29999997000,15979269517,7680807851]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r65,lp3a80333f76r206,lp3a80333f76r174,lp3a80333f76r63,lp3a80333f76r175,lp3a80333f76r176,lp3a80333f76r74,lp3a80333f76r76,lp3a80333f76r216,lp3a80333f76r217],[8,26184891920,9252639944,50719549056,240000024000,17480604168,6391708608,36845967112,13831764664,-63917078068,16324706923,12255324568,115146104,2612639400,239999976000,127834156136,63917078068,125363540876]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r165,lp3a80333f76r65,lp3a80333f76r206,lp3a80333f76r174,lp3a80333f76r63,lp3a80333f76r175,lp3a80333f76r176,lp3a80333f76r74,lp3a80333f76r77,lp3a80333f76r218],[10,32731114900,11565799930,63399436320,111954718686,62681770438,62681770438,21850755210,7989635760,159792695170,79971476268,-111237232804,12570662349,15319155710,143932630,3265799250,49272888248,46057458890,111237232804]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r65,lp3a80333f76r142,lp3a80333f76r206,lp3a80333f76r174,lp3a80333f76r63,lp3a80333f76r175,lp3a80333f76r176,lp3a80333f76r83,lp3a80333f76r219,lp3a80333f76r76],[10,32731114900,11565799930,175354155006,62681770438,62681770438,21850755210,7989635760,46057458890,79971476268,63399436320,-111237232804,12570662349,15319155710,143932630,3265799250,-14126548072,-111237232804,159792695170]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r186,lp3a80333f76r142,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r158,lp3a80333f76r222,lp3a80333f76r62,lp3a80333f76r73,lp3a80333f76r77,lp3a80333f76r223,lp3a80333f76r145],[3,9819334470,4595746713,32576266852,92241538809,6555226563,7989633757,50051822215,51623804531,158866233476,7989633757,153988145630,-29599974141,3469739979,43179789,4229674755,2396890728,979739775]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r146,lp3a80333f76r68,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r65,lp3a80333f76r220,lp3a80333f76r221,lp3a80333f76r222,lp3a80333f76r62,lp3a80333f76r73,lp3a80333f76r103,lp3a80333f76r145,lp3a80333f76r224,lp3a80333f76r225],[6,19638668940,9191493426,135361519702,4339406424,133915170894,13110453126,47937808551,93051767588,44638390298,46084847106,-11262133722,6939479958,86359578,20303333217,1959479550,218039571792,4793781456]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r146,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r142,lp3a80333f76r206,lp3a80333f76r158,lp3a80333f76r222,lp3a80333f76r62,lp3a80333f76r73,lp3a80333f76r103,lp3a80333f76r226,lp3a80333f76r227,lp3a80333f76r228,lp3a80333f76r145,lp3a80333f76r229],[4,13092445960,6127662284,125875800783,8740302084,31958539034,104329568389,55309794502,167620784740,-23487360668,4626319972,57573052,13535555478,23660103371,15670419611,1597927152,1306319700,71289058010]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r146,lp3a80333f76r68,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r230,lp3a80333f76r158,lp3a80333f76r222,lp3a80333f76r62,lp3a80333f76r73,lp3a80333f76r103,lp3a80333f76r231,lp3a80333f76r232,lp3a80333f76r74,lp3a80333f76r145],[6,19638668940,9191493426,44538339583,13110453126,47937808551,71289045992,189898230696,12018,180142119100,-35231041002,6939479958,86359578,20303333217,19330480761,2396890728,247268277321,1959479550]⟩]
private theorem lp3a80333f76k14:FQ.allOk 18 lp3a80333f76c14=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c15:List FQ.C:=[⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r142,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r158,lp3a80333f76r222,lp3a80333f76r62,lp3a80333f76r73,lp3a80333f76r103,lp3a80333f76r233,lp3a80333f76r234,lp3a80333f76r145],[6,19638668940,9191493426,86647041818,146287842846,13110453126,47937808551,326287824846,135206144090,381649537008,307976291260,-59199948282,6939479958,86359578,20303333217,47937802542,4793781456,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r186,lp3a80333f76r142,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r158,lp3a80333f76r194,lp3a80333f76r235,lp3a80333f76r77,lp3a80333f76r223,lp3a80333f76r145],[3,9819334470,3469739979,4595746713,32576266852,92241538809,6555226563,7989633757,50051822215,51623804531,158866233476,7989633757,153988145630,29599974141,43179789,4229674755,2396890728,979739775]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r158,lp3a80333f76r194,lp3a80333f76r235,lp3a80333f76r103,lp3a80333f76r226,lp3a80333f76r228,lp3a80333f76r145],[6,19638668940,6939479958,9191493426,14688406324,8041549414,105156250040,13110453126,47937808551,47320162748,71289058010,180142119100,35231041002,86359578,20303333217,23351255468,2396890728,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r68,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r230,lp3a80333f76r158,lp3a80333f76r194,lp3a80333f76r235,lp3a80333f76r103,lp3a80333f76r231,lp3a80333f76r232,lp3a80333f76r74,lp3a80333f76r145],[6,19638668940,6939479958,9191493426,44538339583,13110453126,47937808551,71289045992,189898230696,12018,180142119100,35231041002,86359578,20303333217,19330480761,2396890728,247268277321,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r142,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r158,lp3a80333f76r194,lp3a80333f76r235,lp3a80333f76r103,lp3a80333f76r233,lp3a80333f76r234,lp3a80333f76r145],[6,19638668940,6939479958,9191493426,86647041818,146287842846,13110453126,47937808551,326287824846,135206144090,381649537008,307976291260,59199948282,86359578,20303333217,47937802542,4793781456,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r61,lp3a80333f76r186,lp3a80333f76r142,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r158,lp3a80333f76r143,lp3a80333f76r236,lp3a80333f76r77,lp3a80333f76r223,lp3a80333f76r145],[3,9819334470,3469739979,4595746713,32576266852,92241538809,6555226563,7989633757,50051822215,51623804531,158866233476,7989633757,153988145630,43179789,29599974141,4229674755,2396890728,979739775]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r158,lp3a80333f76r143,lp3a80333f76r236,lp3a80333f76r103,lp3a80333f76r226,lp3a80333f76r228,lp3a80333f76r145],[6,19638668940,6939479958,9191493426,14688406324,8041549414,105156250040,13110453126,47937808551,47320162748,71289058010,180142119100,86359578,35231041002,20303333217,23351255468,2396890728,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r68,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r230,lp3a80333f76r158,lp3a80333f76r143,lp3a80333f76r236,lp3a80333f76r103,lp3a80333f76r231,lp3a80333f76r232,lp3a80333f76r74,lp3a80333f76r145],[6,19638668940,6939479958,9191493426,44538339583,13110453126,47937808551,71289045992,189898230696,12018,180142119100,86359578,35231041002,20303333217,19330480761,2396890728,247268277321,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r36,lp3a80333f76r61,lp3a80333f76r89,lp3a80333f76r142,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r158,lp3a80333f76r143,lp3a80333f76r236,lp3a80333f76r103,lp3a80333f76r233,lp3a80333f76r234,lp3a80333f76r145],[6,19638668940,6939479958,9191493426,86647041818,146287842846,13110453126,47937808551,326287824846,135206144090,381649537008,307976291260,86359578,59199948282,20303333217,47937802542,4793781456,1959479550]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r186,lp3a80333f76r220,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r237,lp3a80333f76r148,lp3a80333f76r213,lp3a80333f76r238],[7,8096059951,10723408997,53928216506,92284928383,26278312018,26278312018,15295528647,5592745032,32240221223,79993426361,63949437660,9548611082,-35303604414,10234323317,-31961341048,-22911780430,100752841,2286059475]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r186,lp3a80333f76r220,lp3a80333f76r208,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r149,lp3a80333f76r150,lp3a80333f76r213,lp3a80333f76r238],[42,48576359706,64340453982,458714903700,418563965634,315339744216,91773171882,33556470192,163130397093,30310930245,203502486408,34767399048,157669872108,-256870161372,106454474790,-145944485428,45823560860,604517046,13716356850]⟩,⟨[lp3a80333f76r140,lp3a80333f76r72,lp3a80333f76r146,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r186,lp3a80333f76r220,lp3a80333f76r208,lp3a80333f76r206,lp3a80333f76r221,lp3a80333f76r151,lp3a80333f76r152,lp3a80333f76r213,lp3a80333f76r238],[14,16192119902,21446817994,152904967900,139521321878,105113248072,30591057294,11185490064,54376799031,10103643415,67834162136,11589133016,52556624036,-85623387124,35484824930,18099121236,45823560860,201505682,4572118950]⟩]
private theorem lp3a80333f76k15:FQ.allOk 18 lp3a80333f76c15=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c16:List FQ.C:=[⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r157,lp3a80333f76r62,lp3a80333f76r195,lp3a80333f76r196,lp3a80333f76r239,lp3a80333f76r240,lp3a80333f76r176],[30,98193344700,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,239914428804,150847948188,34697399790,45957467130,431797890,83427924603,83427924603,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r157,lp3a80333f76r159,lp3a80333f76r63,lp3a80333f76r199,lp3a80333f76r239,lp3a80333f76r241,lp3a80333f76r201],[30,98193344700,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,239914428804,150847948188,34697399790,45957467130,431797890,83427924603,83427924603,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r157,lp3a80333f76r159,lp3a80333f76r160,lp3a80333f76r161,lp3a80333f76r239,lp3a80333f76r242,lp3a80333f76r162],[30,98193344700,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,239914428804,150847948188,34697399790,45957467130,431797890,83427924603,83427924603,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r51,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r189,lp3a80333f76r169,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r65,lp3a80333f76r157,lp3a80333f76r170,lp3a80333f76r243,lp3a80333f76r244,lp3a80333f76r161,lp3a80333f76r239,lp3a80333f76r173],[30,98193344700,190198308960,346956386790,162826772510,3415849189,177516202692,177516202692,65552265630,23968907280,138172376670,159792695170,217729967340,143453127700,15071202031,34697399790,45957467130,431797890,80654866920,9797397750]⟩,⟨[lp3a80333f76r140,lp3a80333f76r15,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r90,lp3a80333f76r141,lp3a80333f76r142,lp3a80333f76r157,lp3a80333f76r245,lp3a80333f76r246,lp3a80333f76r147,lp3a80333f76r247,lp3a80333f76r248,lp3a80333f76r197,lp3a80333f76r202,lp3a80333f76r249],[6,60717599882,15361615702,15361615702,13110453126,4793781456,19953595483,7680879851,80513857400,19638668940,38039661792,-14325303484,6939479958,9191493426,15372920208,1959479550,86359578,55359537668,35309605184,259078734]⟩,⟨[lp3a80333f76r140,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r102,lp3a80333f76r169,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r91,lp3a80333f76r170,lp3a80333f76r246,lp3a80333f76r147,lp3a80333f76r247,lp3a80333f76r248,lp3a80333f76r250,lp3a80333f76r251,lp3a80333f76r249,lp3a80333f76r148],[2,12679887264,44465671142,1958541581,172718703,4370151042,1597927152,394874003,8816617775,14325303484,29999997000,3063831142,5124306736,653159850,28786526,2313159986,4370150842,86359578,-6546222980]⟩,⟨[lp3a80333f76r140,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r102,lp3a80333f76r169,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r89,lp3a80333f76r91,lp3a80333f76r170,lp3a80333f76r246,lp3a80333f76r247,lp3a80333f76r248,lp3a80333f76r250,lp3a80333f76r251,lp3a80333f76r249,lp3a80333f76r149,lp3a80333f76r150],[6,38039661792,133397013426,5875624743,518156109,13110453126,4793781456,1184622009,26449853325,42975910452,89999991000,9191493426,1959479550,86359578,6939479958,13110452526,259078734,-8826697228,6546222980]⟩,⟨[lp3a80333f76r140,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r78,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r89,lp3a80333f76r182,lp3a80333f76r141,lp3a80333f76r157,lp3a80333f76r170,lp3a80333f76r246,lp3a80333f76r252,lp3a80333f76r253,lp3a80333f76r250,lp3a80333f76r254,lp3a80333f76r197,lp3a80333f76r152],[2,12679887264,31570231119,4251998557,3703205715,3703205715,4370151042,1597927152,9211491778,6767777739,1421916244,-3357768309,22593585570,3063831142,653159850,28786526,2313159986,1306319700,3150190720,5124306736]⟩]
private theorem lp3a80333f76k16:FQ.allOk 19 lp3a80333f76c16=true:=by decide +kernel
@[reducible] private noncomputable def lp3a80333f76c17:List FQ.C:=[⟨[lp3a80333f76r140,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r36,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r157,lp3a80333f76r195,lp3a80333f76r243,lp3a80333f76r244,lp3a80333f76r147,lp3a80333f76r252,lp3a80333f76r255,lp3a80333f76r239,lp3a80333f76r256],[30,190198308960,335864156058,11974030426,173919003242,188045311314,188045311314,65552265630,23968907280,138172376670,159792695170,98193344700,150847948188,18117131487,34697399790,27840335643,338107773504,9797397750,431797890,82132530933,1295393670]⟩,⟨[lp3a80333f76r140,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r157,lp3a80333f76r243,lp3a80333f76r244,lp3a80333f76r257,lp3a80333f76r147,lp3a80333f76r252,lp3a80333f76r255,lp3a80333f76r239,lp3a80333f76r258],[1,6339943632,10505295431,3780816924,5923088825,5923088825,2185075521,798963576,4605745889,2943655583,6307641700,3273111490,4338088502,1156579993,712374813,819540758,12650611992,326579925,14393263,2522114656,862720547]⟩,⟨[lp3a80333f76r140,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r54,lp3a80333f76r55,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r259,lp3a80333f76r244,lp3a80333f76r260,lp3a80333f76r257,lp3a80333f76r147,lp3a80333f76r252,lp3a80333f76r255,lp3a80333f76r249,lp3a80333f76r256],[1,6339943632,10505295431,3780816924,3754044574,3754044574,2185075521,798963576,4605745889,2943655583,6307641700,3273111490,2169044251,209560697,1156579993,1322354874,12650611992,326579925,14393263,862720547,2522114656]⟩,⟨[lp3a80333f76r140,lp3a80333f76r101,lp3a80333f76r15,lp3a80333f76r189,lp3a80333f76r21,lp3a80333f76r69,lp3a80333f76r61,lp3a80333f76r53,lp3a80333f76r55,lp3a80333f76r89,lp3a80333f76r186,lp3a80333f76r141,lp3a80333f76r259,lp3a80333f76r170,lp3a80333f76r243,lp3a80333f76r244,lp3a80333f76r147,lp3a80333f76r261,lp3a80333f76r248,lp3a80333f76r262,lp3a80333f76r239],[3,19019830896,34177481211,19180368972,11262133722,11262133722,6555226563,2396890728,20495872575,13817237667,13599735264,9819334470,7345375541,985109342,3469739979,4595746713,40466564340,979739775,43179789,1959479550,8195026059]⟩]
private theorem lp3a80333f76k17:FQ.allOk 20 lp3a80333f76c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x363:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 1 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases fee73 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lp3a80333f76k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x1 d2x0 d3x1
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x2 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.floor ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x1 d3x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x2 d3x3
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz re ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp3a80333f76k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d2x0 d3x3 d4x0 d4x1 d4x5 ve vr
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lp3a80333f76k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (FQ.f1 lp3a80333f76k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha ut erz az z0x0 z0x1 d0x0 d1x1 d1x2 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d0x2 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha av erz az z0x0 z0x1 d0x2 d1x1 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp3a80333f76k4 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz av yn ya erz az z0x0 z0x1 d0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.cz h.oddLimit ur yn erz az hz.hw z0x0 z0x1 d1x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 13 ζ h.q.hc h.q.hL h.q.hX h.cz h.limit re ut ue ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k10 15 ζ h.q.hc h.q.hL h.q.hX h.cz h.limit re ut ue ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp3a80333f76k4 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz av yn ya erz az z0x0 z0x1 d0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.cz h.oddLimit ur yn erz az hz.hw z0x0 z0x1 d1x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 5 ζ h.q.hc h.q.hL h.q.hX h.cz h.limit re ut ue ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 7 ζ h.q.hc h.q.hL h.q.hX h.cz h.limit re ut ue ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp3a80333f76k3 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 4 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 11 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 5 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d1x5 ve d2x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp3a80333f76k3 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d1x5 ve d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3a80333f76k6 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 6 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.q.hK h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av cm hg ie z0x1 d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 7 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 3 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3a80333f76k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 4 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 5 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 6 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3a80333f76k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp3a80333f76k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 7 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp3a80333f76k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp3a80333f76k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 12 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 13 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 14 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k13 15 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp3a80333f76k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 0 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp3a80333f76k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
      ·rcases step53 w (42) with d5x0|d5x0
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 8 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos ut ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos um av hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x1 d6x2
       ·rcases step53 k (21) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d3x3 d5x0 d6x0
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp3a80333f76k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk rv lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ut uk rv g0x0 wax0 wax1 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp3a80333f76k17 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp3a80333f76k17 1 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp3a80333f76k17 2 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs xmu2 lmu xmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 4 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp3a80333f76k17 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos un ut av cm hs rv lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp3a80333f76k0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 5 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ut uk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 6 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ut uk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp3a80333f76k16 7 ζ h.q.he.1 h.q.hi h.q.hK h.b0 h.so h.cz h.pay.pos ut ur cm hk rv xmu y2 y d1x0 d1x1 d2x0 d3x1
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
   ·exact False.elim (FQ.f8 lp3a80333f76k4 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp3a80333f76k4 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 d0x1 d1x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg ie la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 wax2 d0x2 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
        ·rcases step53 k (83) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3a80333f76k12 12 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 12 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·rcases step53 p (373) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp3a80333f76k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.cz ut hg lm high.w2 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 14 ζ h.q.hc h.q.hX h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k14 15 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x2
     ·exact False.elim (FQ.f6 lp3a80333f76k3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax0 y7 d0x0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp3a80333f76k3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp3a80333f76k0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp3a80333f76k3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp3a80333f76k15 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x363

section ProofsLocalPay72PriceProofG12863x158
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp27ac29d61dr0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp27ac29d61dr1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp27ac29d61dr2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp27ac29d61dr3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp27ac29d61dr4:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp27ac29d61dr5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp27ac29d61dr6:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def lp27ac29d61dr7:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def lp27ac29d61dr8:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def lp27ac29d61dr9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp27ac29d61dr10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp27ac29d61dr11:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp27ac29d61dr12:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def lp27ac29d61dr13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp27ac29d61dr14:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp27ac29d61dr15:FQ.R:=.le (.v 1) (.k 174)
private noncomputable def lp27ac29d61dr16:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp27ac29d61dr17:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 1)
private noncomputable def lp27ac29d61dr18:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 43))
private noncomputable def lp27ac29d61dr19:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp27ac29d61dr20:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp27ac29d61dr21:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp27ac29d61dr22:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def lp27ac29d61dr23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def lp27ac29d61dr24:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp27ac29d61dr25:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp27ac29d61dr26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp27ac29d61dr27:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp27ac29d61dr28:FQ.R:=.le (.neg (.v 2)) (.v 3)
private noncomputable def lp27ac29d61dr29:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 127))
private noncomputable def lp27ac29d61dr30:FQ.R:=.le (.add (.neg (.k 1286)) (.k 1)) (.v 5)
private noncomputable def lp27ac29d61dr31:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (128) (.neg (.k 49)))
private noncomputable def lp27ac29d61dr32:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def lp27ac29d61dr33:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp27ac29d61dr34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 3))
private noncomputable def lp27ac29d61dr35:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 3))
private noncomputable def lp27ac29d61dr36:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp27ac29d61dr37:FQ.R:=.le (.v 4) (.k 86)
private noncomputable def lp27ac29d61dr38:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp27ac29d61dr39:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp27ac29d61dr40:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp27ac29d61dr41:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp27ac29d61dr42:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp27ac29d61dr43:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp27ac29d61dr44:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp27ac29d61dr45:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp27ac29d61dr46:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp27ac29d61dr47:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp27ac29d61dr48:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp27ac29d61dr49:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lp27ac29d61dr50:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lp27ac29d61dr51:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp27ac29d61dr52:FQ.R:=.le (.v 6) (.k 5069)
private noncomputable def lp27ac29d61dr53:FQ.R:=.le (.v 4) (.neg (.k 1286))
private noncomputable def lp27ac29d61dr54:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp27ac29d61dr55:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp27ac29d61dr56:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp27ac29d61dr57:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp27ac29d61dr58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def lp27ac29d61dr59:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp27ac29d61dr60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 128))
private noncomputable def lp27ac29d61dr61:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp27ac29d61dr62:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp27ac29d61dr63:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp27ac29d61dr64:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp27ac29d61dr65:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp27ac29d61dr66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp27ac29d61dr67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp27ac29d61dr68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 128))
private noncomputable def lp27ac29d61dr69:FQ.R:=.le (.v 4) (.k 69)
private noncomputable def lp27ac29d61dr70:FQ.R:=.le (.v 4) (.add (.v 3) (.v 2))
private noncomputable def lp27ac29d61dr71:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 2)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 8))) (.mul (4) (.v 4))))
private noncomputable def lp27ac29d61dr72:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp27ac29d61dr73:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 127))
private noncomputable def lp27ac29d61dr74:FQ.R:=.le (.v 5) (.neg (.k 1286))
private noncomputable def lp27ac29d61dr75:FQ.R:=.le (.v 7) (.k 5073)
private noncomputable def lp27ac29d61dr76:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def lp27ac29d61dr77:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp27ac29d61dr78:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp27ac29d61dr79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 128))
private noncomputable def lp27ac29d61dr80:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 57))
private noncomputable def lp27ac29d61dr81:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp27ac29d61dr82:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 8)) (.v 7))
private noncomputable def lp27ac29d61dr83:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 7)) (.v 5)) (.k 1)) (.v 0)) (.v 8)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp27ac29d61dr84:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp27ac29d61dr85:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp27ac29d61dr86:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def lp27ac29d61dr87:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp27ac29d61dr88:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp27ac29d61dr89:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp27ac29d61dr90:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lp27ac29d61dr91:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (4) (.v 8))) (.mul (10) (.v 2))) (.mul (48) (.v 1))) (.k 28)) (.v 9)
private noncomputable def lp27ac29d61dr92:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 6) (.v 0))
private noncomputable def lp27ac29d61dr93:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 2))) (.mul (4) (.k 42))
private noncomputable def lp27ac29d61dr94:FQ.R:=.le (.v 9) (.k 146)
private noncomputable def lp27ac29d61dr95:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp27ac29d61dr96:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lp27ac29d61dr97:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp27ac29d61dr98:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp27ac29d61dr99:FQ.R:=.eq (.v 5) (.k 128)
private noncomputable def lp27ac29d61dr100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp27ac29d61dr101:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp27ac29d61dr102:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 42))
private noncomputable def lp27ac29d61dr103:FQ.R:=.le (.v 10) (.k 146)
private noncomputable def lp27ac29d61dr104:FQ.R:=.le (.v 8) (.k 106)
private noncomputable def lp27ac29d61dr105:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (24503415733) (.sub (.v 0) (.v 1))) (.mul (24503415733) (.v 1))) (.mul (-25898690696) (.v 2))) (.mul (4659179849) (.v 3))) (.mul (16470337116) (.sub (.v 4) (.v 5)))) (.mul (-21129500965) (.v 6))) (.mul (-3799717669) (.sub (.v 7) (.v 5)))) (.mul (652691346) (.v 8))) (.mul (470939377) (.v 9))) (.mul (698386948) (.v 10))) (.mul (100) (.v 11))) (.mul (857763321) (.v 12))) (.mul (414670233) (.v 13))) (.mul (281612355) (.v 14))) (.k 0)
private noncomputable def lp27ac29d61dr106:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp27ac29d61dr107:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp27ac29d61dr108:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp27ac29d61dr109:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp27ac29d61dr110:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp27ac29d61dr111:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp27ac29d61dr112:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp27ac29d61dr113:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp27ac29d61dr114:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp27ac29d61dr115:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp27ac29d61dr116:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp27ac29d61dr117:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp27ac29d61dr118:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp27ac29d61dr119:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp27ac29d61dr120:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr121:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp27ac29d61dr122:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp27ac29d61dr123:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp27ac29d61dr124:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp27ac29d61dr125:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp27ac29d61dr126:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp27ac29d61dr127:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp27ac29d61dr128:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp27ac29d61dr129:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr130:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def lp27ac29d61dr131:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp27ac29d61dr132:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp27ac29d61dr133:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp27ac29d61dr134:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def lp27ac29d61dr135:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr136:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp27ac29d61dr137:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr138:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp27ac29d61dr139:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp27ac29d61dr140:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp27ac29d61dr141:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp27ac29d61dr142:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp27ac29d61dr143:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp27ac29d61dr144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp27ac29d61dr145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp27ac29d61dr146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp27ac29d61dr147:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp27ac29d61dr148:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp27ac29d61dr149:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp27ac29d61dr150:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp27ac29d61dr151:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp27ac29d61dr152:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp27ac29d61dr153:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp27ac29d61dr154:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp27ac29d61dr155:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp27ac29d61dr156:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp27ac29d61dr157:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp27ac29d61dr158:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp27ac29d61dr159:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp27ac29d61dr160:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp27ac29d61dr161:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp27ac29d61dr162:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp27ac29d61dr163:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp27ac29d61dr164:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp27ac29d61dr165:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp27ac29d61dr166:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp27ac29d61dr167:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp27ac29d61dr168:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp27ac29d61dr169:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp27ac29d61dr170:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr171:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr172:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp27ac29d61dr173:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp27ac29d61dr174:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr175:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr176:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (24503415733) (.sub (.v 0) (.v 1))) (.mul (24503415733) (.v 1))) (.mul (-25898690696) (.v 2))) (.mul (4659179849) (.v 3))) (.mul (16470337116) (.sub (.v 4) (.v 5)))) (.mul (-21129500965) (.v 6))) (.mul (-3799717669) (.sub (.v 7) (.v 5)))) (.mul (652691346) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (470939377) (.v 9))) (.mul (698386948) (.v 10))) (.mul (-8852753512) (.v 11))) (.mul (100) (.v 12))) (.mul (857763321) (.v 13))) (.mul (414670233) (.v 14))) (.mul (281612355) (.v 15))) (.k 0)
private noncomputable def lp27ac29d61dr177:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr178:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp27ac29d61dr179:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp27ac29d61dr180:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp27ac29d61dr181:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp27ac29d61dr182:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp27ac29d61dr183:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp27ac29d61dr184:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 127))
private noncomputable def lp27ac29d61dr185:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 49)))
private noncomputable def lp27ac29d61dr186:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp27ac29d61dr187:FQ.R:=.le (.v 7) (.neg (.k 1286))
private noncomputable def lp27ac29d61dr188:FQ.R:=.le (.mul (128) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr189:FQ.R:=.le (.add (.k 5069) (.k 1)) (.v 9)
private noncomputable def lp27ac29d61dr190:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp27ac29d61dr191:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp27ac29d61dr192:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp27ac29d61dr193:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr194:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp27ac29d61dr195:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp27ac29d61dr196:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp27ac29d61dr197:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp27ac29d61dr198:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp27ac29d61dr199:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp27ac29d61dr200:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp27ac29d61dr201:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp27ac29d61dr202:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp27ac29d61dr203:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp27ac29d61dr204:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr205:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 14)
private noncomputable def lp27ac29d61dr206:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp27ac29d61dr207:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp27ac29d61dr208:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr209:FQ.R:=.le (.mul (9) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr210:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lp27ac29d61dr211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp27ac29d61dr212:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def lp27ac29d61dr213:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp27ac29d61dr214:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp27ac29d61dr215:FQ.R:=.le (.v 7) (.k 141)
private noncomputable def lp27ac29d61dr216:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 7)
private noncomputable def lp27ac29d61dr217:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp27ac29d61dr218:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp27ac29d61dr219:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp27ac29d61dr220:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp27ac29d61dr221:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp27ac29d61dr222:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp27ac29d61dr223:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp27ac29d61dr224:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp27ac29d61dr225:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp27ac29d61dr226:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr227:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr228:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr229:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr230:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp27ac29d61dr231:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp27ac29d61dr232:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr233:FQ.R:=.le (.mul (2) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr234:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp27ac29d61dr235:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp27ac29d61dr236:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp27ac29d61dr237:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp27ac29d61dr238:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp27ac29d61dr239:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp27ac29d61dr240:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr241:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def lp27ac29d61dr242:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp27ac29d61dr243:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp27ac29d61dr244:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp27ac29d61dr245:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp27ac29d61dr246:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp27ac29d61dr247:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp27ac29d61dr248:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lp27ac29d61dr249:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp27ac29d61dr250:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lp27ac29d61dr251:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lp27ac29d61dr252:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp27ac29d61dr253:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp27ac29d61dr254:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def lp27ac29d61dr255:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def lp27ac29d61dr256:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp27ac29d61dr257:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp27ac29d61dr258:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp27ac29d61dr259:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp27ac29d61dr260:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp27ac29d61dr261:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp27ac29d61dr262:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp27ac29d61dr263:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lp27ac29d61dr264:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 42))
private noncomputable def lp27ac29d61dr265:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def lp27ac29d61dr266:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp27ac29d61dr267:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp27ac29d61dr268:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def lp27ac29d61dr269:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 43))
private noncomputable def lp27ac29d61dr270:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp27ac29d61dr271:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def lp27ac29d61dr272:FQ.R:=.le (.v 10) (.k 180)
private noncomputable def lp27ac29d61dr273:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 10)
private noncomputable def lp27ac29d61dr274:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def lp27ac29d61dr275:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp27ac29d61dr276:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp27ac29d61dr277:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp27ac29d61dr278:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp27ac29d61dr279:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp27ac29d61dr280:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def lp27ac29d61dr281:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def lp27ac29d61dr282:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp27ac29d61dr283:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp27ac29d61dr284:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp27ac29d61dr285:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp27ac29d61dr286:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def lp27ac29d61dr287:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr288:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def lp27ac29d61dr289:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def lp27ac29d61dr290:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr291:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def lp27ac29d61dr292:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 128))
private noncomputable def lp27ac29d61dr293:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp27ac29d61dr294:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp27ac29d61dr295:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp27ac29d61dr296:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp27ac29d61dr297:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lp27ac29d61dr298:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr299:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp27ac29d61dr300:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp27ac29d61dr301:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lp27ac29d61dr302:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp27ac29d61dr303:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp27ac29d61dr304:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp27ac29d61dr305:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lp27ac29d61dr306:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp27ac29d61dr307:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp27ac29d61dr308:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lp27ac29d61dr309:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp27ac29d61dr310:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
@[reducible] private noncomputable def lp27ac29d61dc0:List FQ.C:=[⟨[lp27ac29d61dr0,lp27ac29d61dr1],[1,1]⟩,⟨[lp27ac29d61dr1,lp27ac29d61dr0],[1,1]⟩,⟨[lp27ac29d61dr2,lp27ac29d61dr3],[1,1]⟩]
private theorem lp27ac29d61dk0:FQ.allOk 1 lp27ac29d61dc0=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc1:List FQ.C:=[⟨[lp27ac29d61dr4,lp27ac29d61dr5,lp27ac29d61dr6],[4,1,1]⟩,⟨[lp27ac29d61dr4,lp27ac29d61dr5,lp27ac29d61dr7],[4,1,1]⟩,⟨[lp27ac29d61dr4,lp27ac29d61dr5,lp27ac29d61dr8],[4,1,1]⟩,⟨[lp27ac29d61dr0,lp27ac29d61dr9,lp27ac29d61dr10],[2,1,1]⟩,⟨[lp27ac29d61dr11,lp27ac29d61dr12,lp27ac29d61dr13],[1,1,1]⟩,⟨[lp27ac29d61dr14,lp27ac29d61dr15,lp27ac29d61dr16],[2,1,1]⟩,⟨[lp27ac29d61dr0,lp27ac29d61dr17,lp27ac29d61dr18],[2,1,1]⟩]
private theorem lp27ac29d61dk1:FQ.allOk 2 lp27ac29d61dc1=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc2:List FQ.C:=[⟨[lp27ac29d61dr19,lp27ac29d61dr20],[1,1]⟩,⟨[lp27ac29d61dr21,lp27ac29d61dr22],[1,1]⟩,⟨[lp27ac29d61dr23,lp27ac29d61dr24],[1,1]⟩,⟨[lp27ac29d61dr24,lp27ac29d61dr23],[1,1]⟩]
private theorem lp27ac29d61dk2:FQ.allOk 3 lp27ac29d61dc2=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc3:List FQ.C:=[⟨[lp27ac29d61dr25,lp27ac29d61dr26,lp27ac29d61dr27,lp27ac29d61dr28,lp27ac29d61dr29,lp27ac29d61dr30,lp27ac29d61dr31],[4,4,4,4,4,4,1]⟩,⟨[lp27ac29d61dr14,lp27ac29d61dr32,lp27ac29d61dr33,lp27ac29d61dr34,lp27ac29d61dr35,lp27ac29d61dr36,lp27ac29d61dr37],[3,4,3,1,2,3,8]⟩,⟨[lp27ac29d61dr25,lp27ac29d61dr26,lp27ac29d61dr38,lp27ac29d61dr39,lp27ac29d61dr40,lp27ac29d61dr41,lp27ac29d61dr42],[19,6,8,2,3,3,12]⟩,⟨[lp27ac29d61dr25,lp27ac29d61dr26,lp27ac29d61dr43,lp27ac29d61dr44,lp27ac29d61dr45,lp27ac29d61dr46],[2,1,1,1,-3,1]⟩]
private theorem lp27ac29d61dk3:FQ.allOk 6 lp27ac29d61dc3=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc4:List FQ.C:=[⟨[lp27ac29d61dr14,lp27ac29d61dr47,lp27ac29d61dr48,lp27ac29d61dr49,lp27ac29d61dr50,lp27ac29d61dr51,lp27ac29d61dr52,lp27ac29d61dr53],[39,38,1,8,1,1,1,4]⟩]
private theorem lp27ac29d61dk4:FQ.allOk 7 lp27ac29d61dc4=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc5:List FQ.C:=[⟨[lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr27,lp27ac29d61dr54,lp27ac29d61dr55,lp27ac29d61dr56,lp27ac29d61dr57,lp27ac29d61dr58,lp27ac29d61dr59],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr27,lp27ac29d61dr54,lp27ac29d61dr55,lp27ac29d61dr56,lp27ac29d61dr57,lp27ac29d61dr60,lp27ac29d61dr59],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr27,lp27ac29d61dr54,lp27ac29d61dr55,lp27ac29d61dr56,lp27ac29d61dr57,lp27ac29d61dr61,lp27ac29d61dr59],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp27ac29d61dr14,lp27ac29d61dr47,lp27ac29d61dr48,lp27ac29d61dr54,lp27ac29d61dr62,lp27ac29d61dr63,lp27ac29d61dr64,lp27ac29d61dr65,lp27ac29d61dr66],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp27ac29d61dr14,lp27ac29d61dr47,lp27ac29d61dr48,lp27ac29d61dr54,lp27ac29d61dr62,lp27ac29d61dr63,lp27ac29d61dr64,lp27ac29d61dr65,lp27ac29d61dr67],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp27ac29d61dr14,lp27ac29d61dr47,lp27ac29d61dr48,lp27ac29d61dr54,lp27ac29d61dr62,lp27ac29d61dr63,lp27ac29d61dr65,lp27ac29d61dr68,lp27ac29d61dr69],[56,24,4,8,8,8,-4,-1,20]⟩]
private theorem lp27ac29d61dk5:FQ.allOk 8 lp27ac29d61dc5=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc6:List FQ.C:=[⟨[lp27ac29d61dr25,lp27ac29d61dr26,lp27ac29d61dr27,lp27ac29d61dr28,lp27ac29d61dr70,lp27ac29d61dr71,lp27ac29d61dr72,lp27ac29d61dr73,lp27ac29d61dr74,lp27ac29d61dr75],[40,195,195,28,12,1,24,40,20,3]⟩,⟨[lp27ac29d61dr25,lp27ac29d61dr26,lp27ac29d61dr48,lp27ac29d61dr54,lp27ac29d61dr76,lp27ac29d61dr77,lp27ac29d61dr78,lp27ac29d61dr79,lp27ac29d61dr80,lp27ac29d61dr81],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp27ac29d61dr25,lp27ac29d61dr26,lp27ac29d61dr27,lp27ac29d61dr54,lp27ac29d61dr55,lp27ac29d61dr63,lp27ac29d61dr64,lp27ac29d61dr82,lp27ac29d61dr68,lp27ac29d61dr83],[4,8,2,2,2,4,2,-2,1,2]⟩,⟨[lp27ac29d61dr25,lp27ac29d61dr26,lp27ac29d61dr27,lp27ac29d61dr84,lp27ac29d61dr85,lp27ac29d61dr86,lp27ac29d61dr87,lp27ac29d61dr88,lp27ac29d61dr89,lp27ac29d61dr90],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp27ac29d61dk6:FQ.allOk 9 lp27ac29d61dc6=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc7:List FQ.C:=[⟨[lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr48,lp27ac29d61dr84,lp27ac29d61dr85,lp27ac29d61dr86,lp27ac29d61dr91,lp27ac29d61dr92,lp27ac29d61dr93,lp27ac29d61dr94,lp27ac29d61dr95],[105,48,2,60,120,-10,1,100,4,1,55]⟩]
private theorem lp27ac29d61dk7:FQ.allOk 10 lp27ac29d61dc7=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc8:List FQ.C:=[⟨[lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr33,lp27ac29d61dr96,lp27ac29d61dr97,lp27ac29d61dr98,lp27ac29d61dr99,lp27ac29d61dr100,lp27ac29d61dr101,lp27ac29d61dr102,lp27ac29d61dr103,lp27ac29d61dr104],[292,16,292,92,316,80,584,-139,8,32,8,236]⟩]
private theorem lp27ac29d61dk8:FQ.allOk 11 lp27ac29d61dc8=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc9:List FQ.C:=[⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr111,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr114,lp27ac29d61dr115,lp27ac29d61dr116,lp27ac29d61dr117,lp27ac29d61dr118],[1,652691346,7864346598,100,470939377,698386948,4490431830,8180155617,4490447830,8458897518,16000,-4659163849,857763321,414670233,281612355]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr14,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr111,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr114,lp27ac29d61dr115,lp27ac29d61dr116,lp27ac29d61dr117,lp27ac29d61dr119,lp27ac29d61dr120],[1,652691346,7864346598,470939377,698386948,4490431830,8180155617,4490447830,8458897518,16000,-4659163849,857763321,414670233,100,281612355]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr124,lp27ac29d61dr125,lp27ac29d61dr126,lp27ac29d61dr114,lp27ac29d61dr127,lp27ac29d61dr128,lp27ac29d61dr129],[3,1958074038,2573289963,73510199199,300,1412818131,2095160844,10399085797,23422450856,63388502895,1954241698,38011858341,8620720740,1244010699,844837065]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr124,lp27ac29d61dr125,lp27ac29d61dr126,lp27ac29d61dr114,lp27ac29d61dr127,lp27ac29d61dr128,lp27ac29d61dr119,lp27ac29d61dr120],[3,1958074038,2573289963,73510199199,1412818131,2095160844,10399085797,23422450856,63388502895,1954241698,38011858341,8620720740,1244010699,300,844837065]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr124,lp27ac29d61dr125,lp27ac29d61dr126,lp27ac29d61dr114,lp27ac29d61dr128,lp27ac29d61dr130,lp27ac29d61dr131],[3,1958074038,2573289963,73510199199,300,1412818131,2095160844,10399085797,23422450856,63388502895,1954241698,38011858341,1244010699,7775883675,844837065]⟩]
private theorem lp27ac29d61dk9:FQ.allOk 15 lp27ac29d61dc9=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc10:List FQ.C:=[⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr133,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr138],[12,7832296152,10293159852,2058383056,1200,214532220696,39200131902,18208293888,1883757508,214532028696,39021982884,-86448169801,4976042796,76029668718,3379348260,214532220696]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr141,lp27ac29d61dr142],[4,2610765384,3431053284,10539705222,5781590112,58264292760,31844902708,400,25341238894,90348315312,-14077967389,1658680932,22547691102,1126449420,941878754,9418787540]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr144],[4,2610765384,3431053284,52924249152,61901490188,3637197428,13007327628,400,9418787540,25341238894,90348315312,-14077967389,1658680932,22547691102,1126449420,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr145,lp27ac29d61dr146],[20,13053826920,17155266420,44642598480,123096145960,2000,65279924840,72391839750,54314354720,226993851480,-70389836945,8293404660,58424100790,5632247100,909299357,3800094413]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr147,lp27ac29d61dr148],[4,2610765384,3431053284,24667886532,24226340028,3637197428,17716721398,400,25341238894,62091952692,-14077967389,1658680932,22547691102,1126449420,14128181310,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr149,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr150],[12,7832296152,10293159852,16166294844,10911592284,94188067400,1200,18837575080,1346640724,76023716682,158019495456,-42233902167,4976042796,67643073306,3379348260,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr151],[24,15664592304,20586319704,34981868712,107682890008,21823184568,191069416248,2400,18837575080,152047433364,353714141072,-84467804334,9952085592,135286146612,6758696520,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr153,lp27ac29d61dr142],[4,2610765384,3431053284,23792102772,5781590112,31844902708,400,25341238894,61216168932,29132146380,-14077967389,1658680932,22547691102,1126449420,941878754,9418787540]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr144],[4,2610765384,3431053284,21973504058,3637197428,13007327628,400,9418787540,25341238894,59397570218,30950745094,-14077967389,1658680932,22547691102,1126449420,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr154,lp27ac29d61dr145,lp27ac29d61dr146],[20,13053826920,17155266420,145417445200,2000,65279924840,94713138990,31993055480,226993851480,-70389836945,8293404660,80745400030,5632247100,22321299240,909299357,3800094413]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr147,lp27ac29d61dr155,lp27ac29d61dr148],[20,13053826920,17155266420,64234974455,66573738720,134048574840,2000,126706194470,292273776320,-70389836945,8293404660,112738455510,5632247100,43361925840,909299357,3800094413]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr154,lp27ac29d61dr150],[12,7832296152,10293159852,16166294844,10911592284,95534708124,1200,18837575080,76023716682,158019495456,-42233902167,4976042796,67643073306,3379348260,1346640724,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr154,lp27ac29d61dr156,lp27ac29d61dr142],[4,2610765384,3431053284,5781590112,1751567520,50682477788,400,25341238894,52673165152,-14077967389,1658680932,22547691102,1126449420,3588476088,941878754,9418787540]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr154,lp27ac29d61dr145,lp27ac29d61dr146],[100,65269134600,85776332100,63986110960,823066392440,10000,262413513240,633530972350,1262941479320,-351949184725,41467023300,563692277550,28161235500,143599551680,1347191237,22199777613]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr155,lp27ac29d61dr154,lp27ac29d61dr157],[4,2610765384,3431053284,5781590112,1751567520,41263690248,400,25341238894,52673165152,-14077967389,1658680932,22547691102,1126449420,470939377,5943172973,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr154,lp27ac29d61dr158,lp27ac29d61dr142],[12,7832296152,10293159852,7925982796,5254702560,133209858284,1200,76023716682,158019495456,-42233902167,4976042796,67643073306,3379348260,1346640724,470939377,18837575080]⟩]
private theorem lp27ac29d61dk10:FQ.allOk 16 lp27ac29d61dc10=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc11:List FQ.C:=[⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr159],[24,15664592304,20586319704,34981868712,107682890008,21823184568,191069416248,2400,18837575080,152047433364,353714141072,-84467804334,9952085592,135286146612,6758696520,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr160,lp27ac29d61dr153],[4,2610765384,3431053284,52924249152,5781590112,58264292760,13007327628,400,25341238894,90348315312,-14077967389,1658680932,22547691102,1126449420,9418787540,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr111,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr160,lp27ac29d61dr156],[4,2610765384,3431053284,2193114024,1751567520,28256426620,400,23547000850,3588476088,52673165152,-14077967389,1658680932,20753453058,1126449420,9418787540,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr161,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr155,lp27ac29d61dr157],[500,326345673000,428881660500,247244926160,1169853615680,4325917064780,356590378380,50000,3167654861750,7059599481840,-1759745923625,207335116500,2818461387750,140806177500,52924249152,64810595098]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr111,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr160,lp27ac29d61dr158],[12,7832296152,10293159852,6579342072,5254702560,87608725328,1200,72060725284,7925982796,158019495456,-42233902167,4976042796,63680081908,3379348260,18837575080,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr147,lp27ac29d61dr160,lp27ac29d61dr159],[24,15664592304,20586319704,31996259224,79888486464,189576611504,2400,152047433364,350728531584,-84467804334,9952085592,135286146612,6758696520,1492804744,21823184568,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr149,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr147,lp27ac29d61dr162],[4,2610765384,3431053284,24226340028,3637261428,400,14079459970,25341238894,3637197428,62091952692,-14077967389,1658680932,22547691102,1126449420,14128181310,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr153,lp27ac29d61dr142],[4,2610765384,3431053284,52924249152,5781590112,58264292760,31844902708,400,25341238894,90348315312,-14077967389,1658680932,22547691102,1126449420,941878754,9418787540]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr137,lp27ac29d61dr146],[4,2610765384,3431053284,5291322268,400,9418787540,2793547792,13007327628,3637197428,31844902708,20779541104,31893624048,-14077967389,1658680932,1126449420,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr107,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr137,lp27ac29d61dr163,lp27ac29d61dr148],[44,28718419224,37741586124,36829240306,4400,30729025712,143080603908,11752809088,350293929788,213600860980,441154256012,-154857641279,18245490252,12390943620,2825636262,7535030032]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr137,lp27ac29d61dr150],[12,7832296152,10293159852,1481804138,1200,18837575080,8380643376,39021982884,10911592284,95534708124,54401639910,103617855546,-42233902167,4976042796,3379348260,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr137,lp27ac29d61dr151],[24,15664592304,20586319704,2963608276,2400,18837575080,16761286752,78043965768,21823184568,191069416248,108803279820,244910861252,-84467804334,9952085592,6758696520,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr111,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr156,lp27ac29d61dr142],[4,2610765384,3431053284,2193114024,1751567520,47094001700,400,23547000850,3588476088,52673165152,-14077967389,1658680932,20753453058,1126449420,941878754,9418787540]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr144],[4,2610765384,3431053284,25610701486,400,9418787540,12333911266,3637197428,13007327628,46390242590,43958072722,-14077967389,1658680932,9540363474,1126449420,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr145,lp27ac29d61dr146],[12,7832296152,10293159852,15922688144,95583429464,1200,28305083960,76023716682,10862870944,157922052776,-42233902167,4976042796,67643073306,3379348260,2436067,2823200195]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr163,lp27ac29d61dr148],[44,28718419224,37741586124,115936757442,181720652448,11752809088,350293929788,4400,278753627834,654755116992,-154857641279,18245490252,248024602122,12390943620,2825636262,7535030032]⟩]
private theorem lp27ac29d61dk11:FQ.allOk 16 lp27ac29d61dc11=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc12:List FQ.C:=[⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr150],[12,7832296152,10293159852,9564951560,16166294844,95534708124,1200,18837575080,76023716682,10911592284,158019495456,-42233902167,4976042796,67643073306,3379348260,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr151],[24,15664592304,20586319704,56805053280,107682890008,191069416248,2400,18837575080,152047433364,21823184568,353714141072,-84467804334,9952085592,135286146612,6758696520,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr163,lp27ac29d61dr157],[44,28718419224,37741586124,25076431218,11752809088,350293929788,4400,278753627834,563894790768,90860326224,-154857641279,18245490252,248024602122,12390943620,2825636262,7535030032]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr111,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr158,lp27ac29d61dr142],[12,7832296152,10293159852,6579342072,5254702560,131863217560,1200,75350396320,1346640724,158019495456,-42233902167,4976042796,66969752944,3379348260,470939377,18837575080]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr163,lp27ac29d61dr148],[44,28718419224,37741586124,25076431218,11752809088,350293929788,4400,278753627834,563894790768,90860326224,-154857641279,18245490252,248024602122,12390943620,2825636262,7535030032]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr150],[12,7832296152,10293159852,16166294844,9564951560,95534708124,1200,18837575080,76023716682,1346640724,158019495456,-42233902167,4976042796,67643073306,3379348260,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr159],[24,15664592304,20586319704,56805053280,107682890008,191069416248,2400,18837575080,152047433364,21823184568,353714141072,-84467804334,9952085592,135286146612,6758696520,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr107,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr137,lp27ac29d61dr164,lp27ac29d61dr148],[20,13053826920,17155266420,17382753835,2000,13967738960,65036638140,18185987140,159224513540,90669399850,219790363610,-70389836945,8293404660,5632247100,1412818131,3296575639]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr146],[4,2610765384,3431053284,5388764948,48721340,31844902708,400,9418787540,25341238894,3588476088,52673165152,-14077967389,1658680932,22547691102,1126449420,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr164,lp27ac29d61dr148],[20,13053826920,17155266420,59762616765,121131700140,18185987140,159224513540,2000,126706194470,310459763460,-70389836945,8293404660,112738455510,5632247100,1412818131,3296575639]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr164,lp27ac29d61dr157],[20,13053826920,17155266420,59762616765,121131700140,18185987140,159224513540,2000,126706194470,310459763460,-70389836945,8293404660,112738455510,5632247100,1412818131,3296575639]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr137,lp27ac29d61dr151],[24,15664592304,20586319704,37719152584,21823184568,191069416248,2400,18837575080,152047433364,318732272360,34981868712,-84467804334,9952085592,135286146612,6758696520,470939377]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr14,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr133,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr119,lp27ac29d61dr120,lp27ac29d61dr138],[12,7832296152,10293159852,2058383056,214532220696,39200131902,18208293888,1883757508,214532028696,39021982884,-86448169801,4976042796,76029668718,1200,3379348260,214532220696]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr119,lp27ac29d61dr120,lp27ac29d61dr141],[4,2610765384,3431053284,10539705222,61901490188,3637197428,13007327628,9418787540,25341238894,90348315312,-14077967389,1658680932,22547691102,400,1126449420,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr119,lp27ac29d61dr120,lp27ac29d61dr155],[4,2610765384,3431053284,14128117310,15200377652,27766222776,28256362620,2793547792,50682477788,50682477788,14998014992,-14077967389,1658680932,400,1126449420,941878754]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr149,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr119,lp27ac29d61dr120,lp27ac29d61dr147,lp27ac29d61dr162],[4,2610765384,3431053284,24226340028,3637261428,14079459970,25341238894,3637197428,62091952692,-14077967389,1658680932,22547691102,400,1126449420,14128181310,941878754]⟩]
private theorem lp27ac29d61dk12:FQ.allOk 16 lp27ac29d61dc12=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc13:List FQ.C:=[⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr132,lp27ac29d61dr110,lp27ac29d61dr133,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr136,lp27ac29d61dr119,lp27ac29d61dr120,lp27ac29d61dr163],[100,65269134600,85776332100,116429493470,907833290264,1430214804640,53057568684,3779522528,1224395285880,682736891860,-333051572085,41467023300,20869845872,10000,28161235500,17877685058]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr133,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr119,lp27ac29d61dr120,lp27ac29d61dr164],[120,78322961520,102931598520,220164974925,1042917967166,1877156931090,60769073232,321107747256,959890022,1254742122360,926550380580,-417539571560,49760427960,12000,33793482600,26816527587]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr161,lp27ac29d61dr107,lp27ac29d61dr166,lp27ac29d61dr149,lp27ac29d61dr111,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr167,lp27ac29d61dr137],[4,2610765384,3431053284,31012234064,4677305300,400,1185370560,7710704732,4826495404,19436056452,47867441972,42095811700,-14013790449,1658680932,698386948,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr161,lp27ac29d61dr166,lp27ac29d61dr149,lp27ac29d61dr111,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr152,lp27ac29d61dr134,lp27ac29d61dr135,lp27ac29d61dr167,lp27ac29d61dr119,lp27ac29d61dr120],[4,2610765384,3431053284,31012234064,4677305300,1185370560,7710704732,4826495404,19436056452,47867441972,42095811700,-14013790449,1658680932,698386948,400,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr161,lp27ac29d61dr107,lp27ac29d61dr166,lp27ac29d61dr168,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr167,lp27ac29d61dr171],[4,2610765384,3431053284,27145363862,110377362060,10123952434,4677305300,400,1185370560,4826495404,17022808750,89963253672,-14013790449,1658680932,698386948,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr172,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr173,lp27ac29d61dr167,lp27ac29d61dr171],[4,2610765384,3431053284,23407495706,105977600744,4656469076,9995598554,400,21849304154,80608643072,9418787540,-15594284529,1658680932,395123520,698386948,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr173,lp27ac29d61dr138,lp27ac29d61dr171],[12,7832296152,10293159852,28885643812,52290554580,1200,186275858076,8380643376,39021982884,119714872104,95534708124,-86448169801,4976042796,1883757508,214532220696,3379348260]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr136,lp27ac29d61dr141,lp27ac29d61dr171],[4,2610765384,3431053284,10539705222,61901490188,3637197428,13007327628,400,9418787540,25341238894,90348315312,-14077967389,1658680932,22547691102,941878754,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr155,lp27ac29d61dr171],[4,2610765384,3431053284,14128117310,15200377652,27766222776,400,28256362620,2793547792,50682477788,50682477788,14998014992,-14077967389,1658680932,941878754,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr149,lp27ac29d61dr122,lp27ac29d61dr125,lp27ac29d61dr113,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr136,lp27ac29d61dr147,lp27ac29d61dr162,lp27ac29d61dr171],[4,2610765384,3431053284,24226340028,3637261428,400,14079459970,25341238894,3637197428,62091952692,-14077967389,1658680932,22547691102,14128181310,941878754,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr173,lp27ac29d61dr163,lp27ac29d61dr171],[100,65269134600,85776332100,210917556670,972085173240,10000,1373521966720,69838694800,325183190700,997623934200,796122567700,-333051572085,41467023300,3779522528,17877685058,28161235500]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr169,lp27ac29d61dr170,lp27ac29d61dr173,lp27ac29d61dr164,lp27ac29d61dr171],[120,78322961520,102931598520,244162225475,1059236097540,12000,1862758580760,83806433760,390219828840,1197148721040,955347081240,-417539571560,49760427960,959890022,26816527587,33793482600]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr140,lp27ac29d61dr161,lp27ac29d61dr107,lp27ac29d61dr166,lp27ac29d61dr168,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr167,lp27ac29d61dr171],[4,2610765384,3431053284,27145363862,110377362060,10123952434,4677305300,400,1185370560,4826495404,17022808750,89963253672,14013790449,1658680932,698386948,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr172,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr173,lp27ac29d61dr167,lp27ac29d61dr171],[4,2610765384,3431053284,23407495706,105977600744,4656469076,9995598554,400,21849304154,80608643072,9418787540,15594284529,1658680932,395123520,698386948,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr173,lp27ac29d61dr138,lp27ac29d61dr171],[12,7832296152,10293159852,28885643812,52290554580,1200,186275858076,8380643376,39021982884,119714872104,95534708124,86448169801,4976042796,1883757508,214532220696,3379348260]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr136,lp27ac29d61dr141,lp27ac29d61dr171],[4,2610765384,3431053284,10539705222,61901490188,3637197428,13007327628,400,9418787540,25341238894,90348315312,14077967389,1658680932,22547691102,941878754,1126449420]⟩]
private theorem lp27ac29d61dk13:FQ.allOk 16 lp27ac29d61dc13=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc14:List FQ.C:=[⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr112,lp27ac29d61dr113,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr155,lp27ac29d61dr171],[4,2610765384,3431053284,14128117310,15200377652,27766222776,400,28256362620,2793547792,50682477788,50682477788,14998014992,14077967389,1658680932,941878754,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr140,lp27ac29d61dr107,lp27ac29d61dr149,lp27ac29d61dr122,lp27ac29d61dr113,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr136,lp27ac29d61dr147,lp27ac29d61dr162,lp27ac29d61dr171],[4,2610765384,3431053284,24226340028,3637197428,64000,400,17716657398,25341238894,62091952692,14077967389,1658680932,22547691102,14128181310,941878754,1126449420]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr173,lp27ac29d61dr163,lp27ac29d61dr171],[100,65269134600,85776332100,210917556670,972085173240,10000,1373521966720,69838694800,325183190700,997623934200,796122567700,333051572085,41467023300,3779522528,17877685058,28161235500]⟩,⟨[lp27ac29d61dr105,lp27ac29d61dr106,lp27ac29d61dr121,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr107,lp27ac29d61dr132,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr125,lp27ac29d61dr112,lp27ac29d61dr174,lp27ac29d61dr175,lp27ac29d61dr173,lp27ac29d61dr164,lp27ac29d61dr171],[120,78322961520,102931598520,244162225475,1059236097540,12000,1862758580760,83806433760,390219828840,1197148721040,955347081240,417539571560,49760427960,959890022,26816527587,33793482600]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr48,lp27ac29d61dr143,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr180,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr184,lp27ac29d61dr185],[12,10293159852,47157388592,357941676944,214532220696,1200,87326261730,7832296152,192535316616,1883757508,4976042796,145468031304,3379348260,124155798546,106446048420,2510463899]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr165,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr180,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr184,lp27ac29d61dr187,lp27ac29d61dr188],[12,10293159852,263626899760,1200,87326261730,7832296152,527284980824,310784288352,1883757508,4976042796,312842863408,3379348260,124155798546,59288659828,214532220696,51122591275]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr165,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr184,lp27ac29d61dr189,lp27ac29d61dr188],[4,3431053284,185203104500,33835590072,400,25341238894,2610765384,302745422624,103594762784,1658680932,167772835644,1126449420,22547691102,117090357856,1883757508,2302774547]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr143,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr186,lp27ac29d61dr180,lp27ac29d61dr181,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr190,lp27ac29d61dr191,lp27ac29d61dr185],[12,7832296152,10293159852,67005614336,214532220696,1200,38170940374,98310642712,145468031304,1883757508,4976042796,3379348260,75000477190,39021982884,106233042144,2510463899]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr95,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr182,lp27ac29d61dr194],[4,3431053284,37699081188,11278530024,11278530024,400,1883757508,22096755656,2793547792,22998626548,2610765384,91121766960,35482016140,980085163,1658680932,61961007812,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr95,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr186,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr182,lp27ac29d61dr195,lp27ac29d61dr196,lp27ac29d61dr194],[4,3431053284,37699081188,11278530024,11278530024,400,1883757508,22096755656,2793547792,22998626548,35482016140,980085163,1658680932,61961007812,91121766960,-2610765384,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr95,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr186,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr182,lp27ac29d61dr197,lp27ac29d61dr198,lp27ac29d61dr194],[4,3431053284,37699081188,11278530024,11278530024,400,1883757508,22096755656,2793547792,22998626548,35482016140,980085163,1658680932,61961007812,-90251511832,870255128,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr95,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr186,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr182,lp27ac29d61dr199,lp27ac29d61dr200,lp27ac29d61dr194],[4,3431053284,37699081188,11278530024,11278530024,400,1883757508,22096755656,2793547792,22998626548,35482016140,980085163,1658680932,61961007812,88511001576,2610765384,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr95,lp27ac29d61dr122,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr201,lp27ac29d61dr202,lp27ac29d61dr203,lp27ac29d61dr204,lp27ac29d61dr205,lp27ac29d61dr117,lp27ac29d61dr194],[2,66968622786,4229448759,200,941878754,22547691102,1396773896,1305382692,261433794,34879586356,4229448759,16661558126,12909129527,2702886943,829340466,1715526642,563224710]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr122,lp27ac29d61dr124,lp27ac29d61dr168,lp27ac29d61dr206,lp27ac29d61dr207,lp27ac29d61dr191,lp27ac29d61dr208,lp27ac29d61dr209,lp27ac29d61dr210],[3,1958074038,26611512105,37570579341,300,1412818131,640976751,1454184093,13977539547,10562975304,3799717669,31248600706,26558260536,2573289963,1244010699,844837065]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr186,lp27ac29d61dr191,lp27ac29d61dr211,lp27ac29d61dr171,lp27ac29d61dr212,lp27ac29d61dr213,lp27ac29d61dr41,lp27ac29d61dr214,lp27ac29d61dr215],[4,2610765384,3431053284,16405321216,201608425716,400,1883757508,103594762784,35411014048,-4659179849,1658680932,1126449420,84518067860,45095382204,2793547792,33835590072]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr186,lp27ac29d61dr191,lp27ac29d61dr211,lp27ac29d61dr171,lp27ac29d61dr212,lp27ac29d61dr41,lp27ac29d61dr214,lp27ac29d61dr216],[2,1305382692,1715526642,3359288641,47102405897,21129516965,21129516965,200,941878754,14381719429,17705507024,8235168558,829340466,563224710,22547691102,1396773896,46470755859]⟩]
private theorem lp27ac29d61dk14:FQ.allOk 16 lp27ac29d61dc14=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc15:List FQ.C:=[⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr165,lp27ac29d61dr143,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr184,lp27ac29d61dr188],[4,3431053284,4374283888,101711005276,56440680168,400,1883757508,22515602632,1883757508,2610765384,136974761920,1658680932,84887505292,1126449420,19722054840,41740057536,419017039]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr181,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr190,lp27ac29d61dr191,lp27ac29d61dr188],[4,2610765384,3431053284,63689721420,56440680168,400,1883757508,11916710696,21197783872,1883757508,80513221404,1658680932,1126449420,9123162904,43147447756,35411014048,419017039]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr143,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr180,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr219,lp27ac29d61dr196],[8,6862106568,62390046783,122937769272,800,2510463899,15023624820,68814518707,2510463899,73474496179,419017039,3317361864,66182077640,2252898840,19492938172,-66763657952,-5221530768]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr143,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr180,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr197,lp27ac29d61dr198],[8,6862106568,62390046783,122937769272,800,2510463899,15023624820,68814518707,2510463899,73474496179,419017039,3317361864,66182077640,2252898840,19492938172,-65023147696,1740510256]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr165,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr180,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr136,lp27ac29d61dr199,lp27ac29d61dr200],[8,6862106568,62390046783,122937769272,800,2510463899,15023624820,68814518707,2510463899,135864542962,419017039,3317361864,66182077640,2252898840,19492938172,61542127184,5221530768]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr143,lp27ac29d61dr220,lp27ac29d61dr178,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr217,lp27ac29d61dr124,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr181,lp27ac29d61dr182,lp27ac29d61dr183,lp27ac29d61dr221,lp27ac29d61dr222],[36,30879479556,130250440286,20724970923,111045400592,3600,1815942233,13741101443,442174561132,23496888456,451282594824,340063116183,14928128388,373242416400,10138044780,462039308587,1396773896]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr223,lp27ac29d61dr181,lp27ac29d61dr224,lp27ac29d61dr183],[60,51465799260,532230242100,405022022592,119734842364,304236681368,355060973796,355060973796,6000,28256362620,41903216880,253412388940,39161480760,623294410656,16105405923,24880213980,557649070308,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr119,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr224,lp27ac29d61dr194],[60,51465799260,532230242100,405022022592,119734842364,304236681368,355060973796,355060973796,6000,28256362620,41903216880,253412388940,39161480760,623294410656,107642789163,24880213980,557649070308,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr224,lp27ac29d61dr195,lp27ac29d61dr196,lp27ac29d61dr194],[60,51465799260,532230242100,405022022592,119734842364,304236681368,355060973796,355060973796,6000,28256362620,41903216880,253412388940,107642789163,24880213980,557649070308,623294410656,-39161480760,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr224,lp27ac29d61dr197,lp27ac29d61dr198,lp27ac29d61dr194],[60,51465799260,532230242100,405022022592,119734842364,304236681368,355060973796,355060973796,6000,28256362620,41903216880,253412388940,107642789163,24880213980,557649070308,-610240583736,13053826920,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr134,lp27ac29d61dr193,lp27ac29d61dr224,lp27ac29d61dr199,lp27ac29d61dr200,lp27ac29d61dr194],[60,51465799260,532230242100,405022022592,119734842364,304236681368,355060973796,355060973796,6000,28256362620,41903216880,253412388940,107642789163,24880213980,557649070308,584132929896,39161480760,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr186,lp27ac29d61dr202,lp27ac29d61dr203,lp27ac29d61dr225,lp27ac29d61dr205,lp27ac29d61dr174,lp27ac29d61dr194],[4,3431053284,14553922856,101884075780,400,1883757508,2793547792,39444109680,1883757508,2610765384,62266895596,32800248664,10347199092,56440680168,1658680932,13402737661,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr186,lp27ac29d61dr202,lp27ac29d61dr203,lp27ac29d61dr225,lp27ac29d61dr226,lp27ac29d61dr227,lp27ac29d61dr194],[4,3431053284,14553922856,101884075780,400,1883757508,2793547792,39444109680,1883757508,2610765384,62266895596,32800248664,10347199092,56440680168,8426694865,1658680932,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr165,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr186,lp27ac29d61dr202,lp27ac29d61dr203,lp27ac29d61dr225,lp27ac29d61dr228,lp27ac29d61dr193,lp27ac29d61dr194],[4,3431053284,14553922856,101884075780,400,1883757508,2793547792,39444109680,1883757508,2610765384,62266895596,32800248664,10347199092,56440680168,8426694865,1658680932,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr206,lp27ac29d61dr117,lp27ac29d61dr229,lp27ac29d61dr230,lp27ac29d61dr231,lp27ac29d61dr212],[2,1305382692,11048377828,7801162766,4659179849,4659179849,200,941878754,1396773896,22547691102,44255500788,6692630242,980085163,1715526642,829340466,15490251953,15490251953,563224710]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr206,lp27ac29d61dr232,lp27ac29d61dr233,lp27ac29d61dr230,lp27ac29d61dr234,lp27ac29d61dr235],[2,1305382692,11048377828,7801162766,4659179849,4659179849,200,941878754,1396773896,22547691102,44255500788,6692630242,980085163,1715526642,829340466,15490251953,15490251953,563224710]⟩]
private theorem lp27ac29d61dk15:FQ.allOk 17 lp27ac29d61dc15=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc16:List FQ.C:=[⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr186,lp27ac29d61dr206,lp27ac29d61dr191,lp27ac29d61dr232,lp27ac29d61dr209,lp27ac29d61dr230,lp27ac29d61dr236,lp27ac29d61dr235],[2,1305382692,11048377828,7801162766,4659179849,4659179849,200,941878754,1396773896,22547691102,6692630242,980085163,17705507024,1715526642,829340466,15490251953,15490251953,563224710]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr237,lp27ac29d61dr238,lp27ac29d61dr239,lp27ac29d61dr169,lp27ac29d61dr117,lp27ac29d61dr240,lp27ac29d61dr194],[12,7832296152,472416032574,231171853086,35819505058,1200,5651272524,8380643376,45095382204,179310070292,204122222434,97676174014,156208710782,-142771556218,52770299989,10293159852,4976042796,3379348260]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr143,lp27ac29d61dr220,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr211,lp27ac29d61dr171,lp27ac29d61dr212,lp27ac29d61dr241,lp27ac29d61dr242],[8,5221530768,6862106568,106161905152,20618889652,800,3767515016,5587095584,30063588136,30542927480,70964032280,-50682477788,20270054785,3317361864,2252898840,118353657932,373153263296]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr211,lp27ac29d61dr171,lp27ac29d61dr212,lp27ac29d61dr213,lp27ac29d61dr41,lp27ac29d61dr243],[4,2610765384,3431053284,50240911288,201608425716,400,1883757508,2793547792,103594762784,33835590072,103082194192,-4659179849,1658680932,1126449420,118353657932,50682477788,33835590072]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr211,lp27ac29d61dr171,lp27ac29d61dr212,lp27ac29d61dr41,lp27ac29d61dr244],[20,13053826920,17155266420,132850898508,179566523056,118353657932,118353657932,2000,9418787540,13967738960,194710976632,44559182192,-185883023436,35880929721,8293404660,5632247100,253412388940,185883023436]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr95,lp27ac29d61dr123,lp27ac29d61dr119,lp27ac29d61dr239,lp27ac29d61dr211,lp27ac29d61dr171,lp27ac29d61dr212,lp27ac29d61dr245,lp27ac29d61dr246],[20,13053826920,17155266420,177410080700,135007340864,118353657932,118353657932,2000,9418787540,208853206748,44559182192,194710976632,-185883023436,35880929721,8293404660,5632247100,13967738960,185883023436]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr119,lp27ac29d61dr237,lp27ac29d61dr239,lp27ac29d61dr247,lp27ac29d61dr117,lp27ac29d61dr137,lp27ac29d61dr248],[20,13053826920,288134133796,24283287768,30599788148,229077711028,7629604836,2000,9418787540,13967738960,75158970340,194710976632,110724053096,-185883023436,35880929721,17155266420,8293404660,5632247100]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr218,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr249,lp27ac29d61dr120,lp27ac29d61dr235,lp27ac29d61dr250],[12,7832296152,10293159852,628624743356,133495679072,133495679072,1200,5651272524,8380643376,744893367636,298980267000,491727491856,106446048420,-298980267000,52770299989,4976042796,3379348260,312417421564]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr249,lp27ac29d61dr120,lp27ac29d61dr235,lp27ac29d61dr251,lp27ac29d61dr41,lp27ac29d61dr221,lp27ac29d61dr252],[4,2610765384,3431053284,35482016140,98013662932,400,1883757508,2793547792,33835590072,103082194192,-4659179849,1658680932,1126449420,118353657932,50682477788,103594762784,33835590072]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr120,lp27ac29d61dr235,lp27ac29d61dr251,lp27ac29d61dr41,lp27ac29d61dr253,lp27ac29d61dr254],[3,1958074038,2573289963,82411119089,33373919768,33373919768,300,1412818131,2095160844,17391272986,26611512105,-21974766761,1244010699,844837065,27436244587,38011858341,21974766761,52770299989]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr119,lp27ac29d61dr239,lp27ac29d61dr249,lp27ac29d61dr120,lp27ac29d61dr235,lp27ac29d61dr41,lp27ac29d61dr221,lp27ac29d61dr253,lp27ac29d61dr255],[8,5221530768,6862106568,70964032280,196027325864,800,3767515016,5587095584,30542927480,-50682477788,20270054785,3317361864,2252898840,101364955576,207189525568,50682477788,118353657932]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr119,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr249,lp27ac29d61dr120,lp27ac29d61dr235,lp27ac29d61dr41,lp27ac29d61dr256,lp27ac29d61dr257],[20,13053826920,17155266420,312417421564,118353657932,118353657932,2000,9418787540,13967738960,194710976632,177410080700,-185883023436,35880929721,8293404660,5632247100,253412388940,-132850898508,-185883023436]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr95,lp27ac29d61dr123,lp27ac29d61dr119,lp27ac29d61dr239,lp27ac29d61dr249,lp27ac29d61dr120,lp27ac29d61dr235,lp27ac29d61dr245,lp27ac29d61dr246],[20,13053826920,17155266420,177410080700,135007340864,118353657932,118353657932,2000,9418787540,208853206748,44559182192,194710976632,-185883023436,35880929721,8293404660,5632247100,13967738960,185883023436]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr220,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr263],[84,54826073064,473289408792,8400,24892781760,305890258156,579599852164,749228201908,1566728350076,322499977036,880175187528,-294289599429,72052118964,34832299572,14666125908,23655437820,1012974099984]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr221,lp27ac29d61dr41,lp27ac29d61dr264,lp27ac29d61dr94,lp27ac29d61dr265],[40,26107653840,608232550340,3412895563144,4000,253412388940,860934918360,228056468395,34310532840,16586809320,50682477788,11264494200,1035947627840,349588866464,174794433232,31844902708,3125892179060]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr266,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr41,lp27ac29d61dr264,lp27ac29d61dr268],[4,2610765384,370920538160,400,474515300944,9418787540,132589864852,584608048536,-154873522741,3431053284,1658680932,1883757508,1126449420,164434767560,41327867188,4741482240,525507071248]⟩]
private theorem lp27ac29d61dk16:FQ.allOk 17 lp27ac29d61dc16=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc17:List FQ.C:=[⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr221,lp27ac29d61dr41,lp27ac29d61dr264,lp27ac29d61dr265],[1,652691346,19186426597,47108505829,100,2354696885,13562147282,2715952081,857763321,414670233,470939377,281612355,7961225677,25898690696,10331966797,1185370560,34360563253]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr266,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr41,lp27ac29d61dr268],[4,2610765384,242307832400,400,1185370560,345902595184,4677305300,88138468852,397319500056,-102865389421,3431053284,1658680932,698386948,1126449420,129466336040,43698608308,355406395888]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr221,lp27ac29d61dr41,lp27ac29d61dr265,lp27ac29d61dr269],[1,652691346,19186426597,47108505829,100,2354696885,13562147282,2715952081,857763321,414670233,470939377,281612355,7961225677,25898690696,10331966797,34360563253,1185370560]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr221,lp27ac29d61dr41,lp27ac29d61dr265,lp27ac29d61dr270],[1,652691346,21070184105,9904295046,100,470939377,470939377,9794632266,1303133950,857763321,414670233,281612355,11728740693,25898690696,11273845551,13639230665,698386948]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr116,lp27ac29d61dr95,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr221,lp27ac29d61dr246,lp27ac29d61dr271,lp27ac29d61dr272],[4,2610765384,400,31844902708,14090065082,67508029466,146861040552,59100977288,-23496754929,3431053284,1658680932,1883757508,1126449420,89504697702,65081835386,98318768064,4741482240]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr95,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr221,lp27ac29d61dr271,lp27ac29d61dr273,lp27ac29d61dr274],[420,274130365320,42000,152975310912,4873467893460,2566840962044,8077594334184,9605981295232,-1243356780249,360260594820,174161497860,44819227428,118277189100,10877450092320,6669524104796,114045608448,11237041376432]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr95,lp27ac29d61dr239,lp27ac29d61dr266,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr261,lp27ac29d61dr262,lp27ac29d61dr221,lp27ac29d61dr275],[20,13053826920,663293788256,47519003520,2000,5926852800,218493041540,23386526500,85285948372,564971916728,-70068952245,17155266420,8293404660,3491934740,5632247100,517973813920,291925284312]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr220,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr119,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr136,lp27ac29d61dr276,lp27ac29d61dr262,lp27ac29d61dr263,lp27ac29d61dr277],[32,20886123072,513424582880,3200,202729911152,248817822094,115215560413,-35621846413,174150511761,-37273438792,27448426272,13269447456,180381528816,132156055228,9011595360,663383799989,15070060064]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr136,lp27ac29d61dr278,lp27ac29d61dr279,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr221,lp27ac29d61dr280],[124,80933726904,12400,785578405714,829317743168,2826678606866,6751098649220,-1065325359619,106362651804,51419108892,698978424162,1905787822566,92089078430,34919932020,1635163065394,2382119903136,125781674112]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr136,lp27ac29d61dr278,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr221,lp27ac29d61dr281],[4,2610765384,86164493928,98013662932,400,25341238894,16917795036,69246604120,-4659179849,3431053284,1658680932,22547691102,16917795036,1126449420,67600272824,103594762784,1883757508]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr109,lp27ac29d61dr186,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr279,lp27ac29d61dr262,lp27ac29d61dr267,lp27ac29d61dr256,lp27ac29d61dr257,lp27ac29d61dr41],[4,2610765384,249965579496,400,2793547792,191510824232,71510740232,178432494512,-14077967389,3431053284,1658680932,941878754,1126449420,156028808092,-87916061448,62091952692,50682477788]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr136,lp27ac29d61dr282,lp27ac29d61dr283,lp27ac29d61dr262,lp27ac29d61dr221,lp27ac29d61dr267],[36,23496888456,231684590500,3600,228071150046,299301308556,813134837808,747763567824,-126701706501,30879479556,14928128388,202929219918,132209683676,8476908786,10138044780,1234100724452,117065948652]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr260,lp27ac29d61dr117,lp27ac29d61dr227,lp27ac29d61dr136,lp27ac29d61dr284,lp27ac29d61dr285,lp27ac29d61dr262],[4,2610765384,67043935480,39082540380,400,25341238894,142677303164,67044019476,178705943260,124646822664,-23496754929,3431053284,1658680932,22547691102,31844902708,1883757508,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr191,lp27ac29d61dr228,lp27ac29d61dr286,lp27ac29d61dr261,lp27ac29d61dr194],[12,7832296152,10293159852,87394513560,105552934056,1200,3556111680,43698608308,120740140252,87656689492,233303376068,36586384948,222213036312,42041371347,4976042796,2095160844,3379348260]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr191,lp27ac29d61dr228,lp27ac29d61dr286,lp27ac29d61dr136,lp27ac29d61dr278,lp27ac29d61dr279,lp27ac29d61dr194],[12,7832296152,10293159852,76198998436,49582507684,192342744080,1200,76023716682,58503412604,125781758108,223239867352,42233902167,4976042796,67643073306,30247049984,2825636262,3379348260]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr259,lp27ac29d61dr266,lp27ac29d61dr191,lp27ac29d61dr228,lp27ac29d61dr286,lp27ac29d61dr136,lp27ac29d61dr282,lp27ac29d61dr283,lp27ac29d61dr194],[12,7832296152,10293159852,63355464261,1200,76023716682,62440423307,9418787540,77692476726,38670493842,223239867352,42233902167,4976042796,67643073306,5913316619,2825636262,3379348260]⟩]
private theorem lp27ac29d61dk17:FQ.allOk 17 lp27ac29d61dc17=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc18:List FQ.C:=[⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr228,lp27ac29d61dr286,lp27ac29d61dr136,lp27ac29d61dr284,lp27ac29d61dr285,lp27ac29d61dr194],[4,2610765384,3431053284,67043935480,39082540380,400,25341238894,142677303164,67044019476,178705943260,124646822664,23496754929,1658680932,22547691102,31844902708,1883757508,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr191,lp27ac29d61dr193,lp27ac29d61dr287,lp27ac29d61dr261,lp27ac29d61dr194],[12,7832296152,10293159852,87394513560,105552934056,1200,3556111680,43698608308,120740140252,87656689492,233303376068,36586384948,222213036312,4976042796,42041371347,2095160844,3379348260]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr191,lp27ac29d61dr193,lp27ac29d61dr287,lp27ac29d61dr136,lp27ac29d61dr278,lp27ac29d61dr279,lp27ac29d61dr194],[12,7832296152,10293159852,76198998436,49582507684,192342744080,1200,76023716682,58503412604,125781758108,223239867352,4976042796,42233902167,67643073306,30247049984,2825636262,3379348260]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr259,lp27ac29d61dr266,lp27ac29d61dr191,lp27ac29d61dr193,lp27ac29d61dr287,lp27ac29d61dr136,lp27ac29d61dr282,lp27ac29d61dr283,lp27ac29d61dr194],[12,7832296152,10293159852,63355464261,1200,76023716682,62440423307,9418787540,77692476726,38670493842,223239867352,4976042796,42233902167,67643073306,5913316619,2825636262,3379348260]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr191,lp27ac29d61dr193,lp27ac29d61dr287,lp27ac29d61dr136,lp27ac29d61dr284,lp27ac29d61dr285,lp27ac29d61dr194],[4,2610765384,3431053284,67043935480,39082540380,400,25341238894,142677303164,67044019476,178705943260,124646822664,1658680932,23496754929,22547691102,31844902708,1883757508,1126449420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr237,lp27ac29d61dr239,lp27ac29d61dr219,lp27ac29d61dr196,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr288],[20,17155266420,288134133796,24283287768,30599788148,229077711028,7629604836,2000,9418787540,13967738960,75158970340,110724053096,-185883023436,-207764803552,-13053826920,8293404660,5632247100,35880929721]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr237,lp27ac29d61dr239,lp27ac29d61dr219,lp27ac29d61dr196,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr289,lp27ac29d61dr117],[20,288134133796,24283287768,30599788148,229077711028,7629604836,2000,9418787540,13967738960,75158970340,110724053096,-185883023436,-207764803552,-13053826920,8293404660,5632247100,35880929721,17155266420]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr217,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr219,lp27ac29d61dr196,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr290,lp27ac29d61dr261],[12,10293159852,87394513560,105552934056,1200,3556111680,43698608308,120740140252,87656689492,233303376068,36586384948,214380740160,-7832296152,4976042796,3379348260,42041371347,2095160844]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr219,lp27ac29d61dr196,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr290,lp27ac29d61dr136,lp27ac29d61dr278,lp27ac29d61dr279],[12,10293159852,76198998436,49582507684,192342744080,1200,76023716682,58503412604,125781758108,215407571200,-7832296152,4976042796,3379348260,42233902167,67643073306,30247049984,2825636262]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr259,lp27ac29d61dr266,lp27ac29d61dr219,lp27ac29d61dr196,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr290,lp27ac29d61dr136,lp27ac29d61dr282,lp27ac29d61dr283],[12,10293159852,63355464261,1200,76023716682,62440423307,9418787540,77692476726,38670493842,215407571200,-7832296152,4976042796,3379348260,42233902167,67643073306,5913316619,2825636262]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr48,lp27ac29d61dr116,lp27ac29d61dr122,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr219,lp27ac29d61dr196,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr290,lp27ac29d61dr136,lp27ac29d61dr284,lp27ac29d61dr285],[4,3431053284,67043935480,39082540380,400,25341238894,142677303164,67044019476,178705943260,122036057280,-2610765384,1658680932,1126449420,23496754929,22547691102,31844902708,1883757508]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr237,lp27ac29d61dr239,lp27ac29d61dr197,lp27ac29d61dr198,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr291],[20,17155266420,288134133796,24283287768,30599788148,229077711028,7629604836,2000,9418787540,13967738960,75158970340,110724053096,-185883023436,-203413527912,4351275640,8293404660,5632247100,35880929721]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr197,lp27ac29d61dr198,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr292,lp27ac29d61dr117],[16,175534450472,196585115168,3043705054,3043705054,1600,7535030032,11174191168,60127176272,33606385912,40691981464,85519263662,81640434448,3481020512,6634723728,4505797680,-17114866869,13724213136]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr116,lp27ac29d61dr109,lp27ac29d61dr217,lp27ac29d61dr122,lp27ac29d61dr218,lp27ac29d61dr186,lp27ac29d61dr258,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr197,lp27ac29d61dr198,lp27ac29d61dr137,lp27ac29d61dr248,lp27ac29d61dr293],[12,10293159852,74920053404,1200,6610549779,5651272524,1770093597,49502415390,94321642818,57144375278,127581982968,41740057536,127597976200,2610765384,4976042796,3379348260,25280084595]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr177,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr239,lp27ac29d61dr259,lp27ac29d61dr199,lp27ac29d61dr200,lp27ac29d61dr137,lp27ac29d61dr248],[6,5146579926,53223024210,69206946036,69382971790,1718924360,13977539547,13977539547,600,2825636262,4190321688,25341238894,-27060163254,35880929721,1003805436,3916148076,2488021398,1689674130]⟩]
private theorem lp27ac29d61dk18:FQ.allOk 17 lp27ac29d61dc18=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc19:List FQ.C:=[⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr119,lp27ac29d61dr206,lp27ac29d61dr117,lp27ac29d61dr229,lp27ac29d61dr294,lp27ac29d61dr295,lp27ac29d61dr212],[60,39161480760,532230242100,405022022592,119734842364,304236681368,139775395470,139775395470,6000,28256362620,41903216880,253412388940,584132929896,215285578326,51465799260,24880213980,139412267577,139412267577,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr119,lp27ac29d61dr206,lp27ac29d61dr232,lp27ac29d61dr233,lp27ac29d61dr294,lp27ac29d61dr296,lp27ac29d61dr235],[60,39161480760,532230242100,405022022592,119734842364,304236681368,139775395470,139775395470,6000,28256362620,41903216880,253412388940,584132929896,215285578326,51465799260,24880213980,139412267577,139412267577,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr119,lp27ac29d61dr206,lp27ac29d61dr232,lp27ac29d61dr209,lp27ac29d61dr294,lp27ac29d61dr297,lp27ac29d61dr235],[60,39161480760,532230242100,405022022592,119734842364,304236681368,139775395470,139775395470,6000,28256362620,41903216880,253412388940,584132929896,215285578326,51465799260,24880213980,139412267577,139412267577,16896741300]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr106,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr140,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr110,lp27ac29d61dr218,lp27ac29d61dr124,lp27ac29d61dr206,lp27ac29d61dr207,lp27ac29d61dr298,lp27ac29d61dr191,lp27ac29d61dr209,lp27ac29d61dr294,lp27ac29d61dr210],[3,1958074038,26611512105,37840394793,5416395378,300,1412818131,2095160844,6845160762,10293159852,13977539547,7230770953,19239914212,2573289963,5971940832,1244010699,2573289963,844837065]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr122,lp27ac29d61dr123,lp27ac29d61dr179,lp27ac29d61dr186,lp27ac29d61dr206,lp27ac29d61dr299,lp27ac29d61dr195,lp27ac29d61dr300,lp27ac29d61dr301,lp27ac29d61dr230,lp27ac29d61dr236,lp27ac29d61dr302],[2,11048377828,7801162766,4659179849,4659179849,200,941878754,1396773896,22547691102,1305382692,6692630242,980085163,1715526642,4919865508,563224710,829340466,13002230555,10160254493,2488021398]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr124,lp27ac29d61dr168,lp27ac29d61dr179,lp27ac29d61dr186,lp27ac29d61dr206,lp27ac29d61dr207,lp27ac29d61dr195,lp27ac29d61dr300,lp27ac29d61dr301,lp27ac29d61dr230,lp27ac29d61dr303,lp27ac29d61dr302],[3,2016319011,49868175888,300,1412818131,2095160844,13977539547,12017159397,1958074038,24595193094,3799717669,18951004159,7379798262,844837065,1244010699,1689674130,2573289963,3732032097]⟩]
private theorem lp27ac29d61dk19:FQ.allOk 18 lp27ac29d61dc19=true:=by decide +kernel
@[reducible] private noncomputable def lp27ac29d61dc20:List FQ.C:=[⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr206,lp27ac29d61dr117,lp27ac29d61dr298,lp27ac29d61dr195,lp27ac29d61dr304,lp27ac29d61dr305,lp27ac29d61dr294,lp27ac29d61dr306],[60,532230242100,405022022592,119734842364,304236681368,139775395470,139775395470,6000,28256362620,41903216880,253412388940,39161480760,215285578326,20487656223,30978143037,623294410656,16896741300,24880213980,64771625637,74640641940]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr168,lp27ac29d61dr179,lp27ac29d61dr186,lp27ac29d61dr206,lp27ac29d61dr298,lp27ac29d61dr195,lp27ac29d61dr304,lp27ac29d61dr305,lp27ac29d61dr294,lp27ac29d61dr307],[6,22199008004,57085422274,22878381910,13977539547,13977539547,600,2825636262,4190321688,11225330834,21173862090,3916148076,31024016206,14308159737,5146579926,48863309268,1689674130,2488021398,8525928186,7464064194]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr48,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr179,lp27ac29d61dr206,lp27ac29d61dr298,lp27ac29d61dr195,lp27ac29d61dr308,lp27ac29d61dr301,lp27ac29d61dr307,lp27ac29d61dr309,lp27ac29d61dr294],[6,53223024210,36953981892,4877043502,25101337586,13977539547,13977539547,600,2825636262,4190321688,25341238894,3916148076,19754447649,5146579926,65202173004,1689674130,2488021398,4435275459,1055927199,12610644120]⟩,⟨[lp27ac29d61dr176,lp27ac29d61dr139,lp27ac29d61dr14,lp27ac29d61dr220,lp27ac29d61dr26,lp27ac29d61dr192,lp27ac29d61dr116,lp27ac29d61dr108,lp27ac29d61dr109,lp27ac29d61dr218,lp27ac29d61dr168,lp27ac29d61dr179,lp27ac29d61dr186,lp27ac29d61dr206,lp27ac29d61dr298,lp27ac29d61dr195,lp27ac29d61dr308,lp27ac29d61dr301,lp27ac29d61dr310,lp27ac29d61dr294],[2,17395455700,12663546334,10338346066,4659179849,4659179849,200,941878754,1396773896,6475846094,2956850306,1305382692,345552370,6584815883,1715526642,21734057668,563224710,829340466,1126449420,4203548040]⟩]
private theorem lp27ac29d61dk20:FQ.allOk 19 lp27ac29d61dc20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x158:MixRules62 .psi 128 ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp27ac29d61dk9 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp27ac29d61dk9 1 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases fee73 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 0 ζ h.q.hc h.q.hL h.q.hi h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit re ut erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 9 ζ h.q.hc h.q.hL h.q.hr h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 13 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 15 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 13 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz re ut ez erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (FQ.f8 lp27ac29d61dk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0)
      ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 8 ζ h.q.hc h.q.hL h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 9 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 10 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 13 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 13 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (FQ.f8 lp27ac29d61dk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0)
      ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 8 ζ h.q.hc h.q.hL h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 7 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 10 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 z0x1 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 13 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp27ac29d61dk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 13 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 12 ζ h.q.hc h.q.hL h.q.hi h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d1x2 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut erz z0x0 z0x1 d0x0 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr re ut ez erz z0x0 z0x1 d0x0 d1x1 d1x2 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit un rb ez ezr z0x0 z0x1 d0x0 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d1x1 d1x2 d2x3
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz h.pay.floor re ue ezr erz hz.hw z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.pay.floor re ue ezr erz hz.hw z0x0 z0x1 d1x1 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp27ac29d61dk5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp27ac29d61dk5 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp27ac29d61dk9 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp27ac29d61dk9 3 ζ h.q.hc h.q.hL h.q.hi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp27ac29d61dk9 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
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
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·rcases step53 p (5069) with d4x0|d4x0
       ·rcases step53 w (-1286) with d5x0|d5x0
        ·exact False.elim (FQ.f7 lp27ac29d61dk4 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d4x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp27ac29d61dk3 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.cz h.pay.floor ut av cm hg z0x1 d0x0 d1x1 d2x0 d3x0 d6x0
       ·rcases step53 w (-1286) with d5x0|d5x0
        ·rcases step53 p (5073) with d6x0|d6x0
         ·exact False.elim (FQ.f9 lp27ac29d61dk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK uk lf d2x0 d3x0 d5x0 d6x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 4 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.hK h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 5 ζ h.q.hL h.q.he.2 h.cz ut cm hg ie lf z0x1 d0x0 d1x1 d2x0 d3x0 d5x0 d7x0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp27ac29d61dk3 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 6 ζ h.q.hL h.q.he.2 h.q.hK h.cz ut cm hg ie z0x1 d0x0 d1x1 d2x0 d3x0 d4x0 d6x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 7 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hK h.cz ut uv ie lf z0x1 d1x1 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.floor ut uv av ie z0x1 d1x1 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 2 ζ h.q.hL h.q.hv.2 h.q.hK h.cz h.pay.floor ut uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 3 ζ h.q.hL h.q.hv.2 h.q.hK h.cz h.pay.floor ut uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 4 ζ h.q.hL h.q.he.2 h.q.hK h.cz h.pay.floor ut uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 5 ζ h.q.hL h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.pos h.pay.floor uk cm hg ie z0x1 d0x0 d1x1 d2x1 d2x2
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 8 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 9 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 10 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 11 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp27ac29d61dk2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 12 ζ h.q.hi h.b0 h.cz h.pay.pos um ut cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp27ac29d61dk2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp27ac29d61dk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 11 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 12 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 13 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp27ac29d61dk19 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp27ac29d61dk1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp27ac29d61dk19 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk15 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp27ac29d61dk1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp27ac29d61dk19 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp27ac29d61dk1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp27ac29d61dk19 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 13 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uk ur hs rv g0x0 wax0 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp27ac29d61dk20 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp27ac29d61dk20 1 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp27ac29d61dk20 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp27ac29d61dk19 4 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp27ac29d61dk20 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp27ac29d61dk19 5 ζ h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv g0x0 y2 y d0x0 d1x0 d2x0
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
   ·exact False.elim (FQ.f8 lp27ac29d61dk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp27ac29d61dk5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
     ·rcases step53 k (69) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp27ac29d61dk5 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp27ac29d61dk6 1 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 2 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lp27ac29d61dk1 3 d2x0 d3x0 d4x0)
        ·rcases step53 w (141) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp27ac29d61dk14 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x1
       ·exact False.elim (FQ.f9 lp27ac29d61dk6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d3x2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 7 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 d0x2 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
        ·rcases step53 k (83) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 9 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax2 d0x2 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 13 ζ h.q.hc h.q.ha h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases splitGap53 h.modT (by decide) (42) with d6x0|d6x0
          ·rcases step53 p (146) with d7x0|d7x0
           ·rcases step53 a (1) with d8x0|d8x0
            ·exact False.elim (FQ.f10 lp27ac29d61dk7 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d3x0 d6x0 d7x0 d8x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
             ·exact False.elim (FQ.f2 lp27ac29d61dk1 4 ay d8x0 d9x0)
             ·rcases step53 k (106) with d10x0|d10x0
              ·exact False.elim (FQ.f11 lp27ac29d61dk8 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 14 ζ h.q.hc h.q.he.1 h.q.hi h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0 d10x0
           ·rcases step53 k (106) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk16 15 ζ h.q.hc h.q.hv.1 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (106) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 1 ζ h.q.hc h.q.hv.1 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d7x0
           ·rcases step53 T (174) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (43) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
             ·exact False.elim (FQ.f2 lp27ac29d61dk1 5 un d8x0 d9x0)
            ·rcases splitGap53 h.modT (by decide) (43) with d9x0|d9x0
             ·exact False.elim (FQ.f2 lp27ac29d61dk1 6 d5x0 d8x0 d9x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 3 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
         ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
          ·rcases step53 T (180) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 4 ζ h.q.hc h.cz um ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x2 d6x0 d7x0
           ·rcases step53 r (86) with d8x0|d8x0
            ·exact False.elim (FQ.f6 lp27ac29d61dk3 1 h.q.hv.1 hg ie lm d3x0 d5x2 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 5 ζ h.q.hc h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 6 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0
        ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d0x0 d4x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·rcases step53 p (373) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp27ac29d61dk6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 7 ζ h.q.hc h.q.ha h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (399) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 8 ζ h.q.hc h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 9 ζ h.q.hc h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 10 ζ h.q.hc h.q.hi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp27ac29d61dk3 2 h.q.he.2 h.q.ha hg lm d0x1 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 11 ζ h.q.hc h.q.hi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
      ·exact False.elim (FQ.f6 lp27ac29d61dk3 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk17 15 ζ h.q.hc h.q.hL h.q.hi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 3 ζ h.q.hc h.q.hL h.q.hi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp27ac29d61dk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 7 ζ h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 9 ζ h.q.hL h.q.hi h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 10 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 10 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 11 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 12 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 13 ζ h.q.hL h.q.he.1 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp27ac29d61dk18 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x158

section ProofsLocalPay71PriceProofG12863x149
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp729c5eb6cdr0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp729c5eb6cdr1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp729c5eb6cdr2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp729c5eb6cdr3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp729c5eb6cdr4:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp729c5eb6cdr5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp729c5eb6cdr6:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def lp729c5eb6cdr7:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr8:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def lp729c5eb6cdr9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp729c5eb6cdr10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp729c5eb6cdr11:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp729c5eb6cdr12:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def lp729c5eb6cdr13:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr14:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp729c5eb6cdr15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp729c5eb6cdr16:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def lp729c5eb6cdr17:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp729c5eb6cdr18:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp729c5eb6cdr19:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp729c5eb6cdr20:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 42))
private noncomputable def lp729c5eb6cdr21:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 3))
private noncomputable def lp729c5eb6cdr22:FQ.R:=.eq (.v 2) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr23:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 1)) (.v 4)) (.v 0))
private noncomputable def lp729c5eb6cdr24:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp729c5eb6cdr25:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp729c5eb6cdr26:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp729c5eb6cdr27:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp729c5eb6cdr28:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp729c5eb6cdr29:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp729c5eb6cdr30:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp729c5eb6cdr31:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp729c5eb6cdr32:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp729c5eb6cdr33:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp729c5eb6cdr34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp729c5eb6cdr35:FQ.R:=.eq (.v 5) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr36:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp729c5eb6cdr37:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp729c5eb6cdr38:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp729c5eb6cdr39:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lp729c5eb6cdr40:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lp729c5eb6cdr41:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp729c5eb6cdr42:FQ.R:=.le (.v 6) (.k 5069)
private noncomputable def lp729c5eb6cdr43:FQ.R:=.le (.v 4) (.neg (.k 1286))
private noncomputable def lp729c5eb6cdr44:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp729c5eb6cdr45:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp729c5eb6cdr46:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp729c5eb6cdr47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def lp729c5eb6cdr48:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp729c5eb6cdr49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr50:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp729c5eb6cdr51:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 2)) (.mul (4) (.v 3))) (.k 34)) (.mul (31) (.v 1)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 5) (.mul (8) (.v 6))) (.mul (4) (.v 7))))
private noncomputable def lp729c5eb6cdr52:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp729c5eb6cdr53:FQ.R:=.le (.v 3) (.neg (.k 1286))
private noncomputable def lp729c5eb6cdr54:FQ.R:=.le (.v 5) (.k 5073)
private noncomputable def lp729c5eb6cdr55:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp729c5eb6cdr56:FQ.R:=.le (.mul (128) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 2) (.v 4)) (.v 3)))
private noncomputable def lp729c5eb6cdr57:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp729c5eb6cdr58:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp729c5eb6cdr59:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp729c5eb6cdr60:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp729c5eb6cdr61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp729c5eb6cdr62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp729c5eb6cdr63:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 128))
private noncomputable def lp729c5eb6cdr64:FQ.R:=.le (.v 4) (.k 69)
private noncomputable def lp729c5eb6cdr65:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def lp729c5eb6cdr66:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp729c5eb6cdr67:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp729c5eb6cdr68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 128))
private noncomputable def lp729c5eb6cdr69:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 57))
private noncomputable def lp729c5eb6cdr70:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 8)) (.v 7))
private noncomputable def lp729c5eb6cdr71:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 7)) (.v 5)) (.k 1)) (.v 0)) (.v 8)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp729c5eb6cdr72:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-256604532) (.v 3))) (.mul (23057878263) (.sub (.v 4) (.v 5)))) (.mul (-22801257731) (.v 6))) (.mul (-1749606118) (.sub (.v 7) (.v 5)))) (.mul (764114086) (.v 8))) (.mul (1065413707) (.v 9))) (.mul (9523362100) (.v 10))) (.mul (100) (.v 11))) (.mul (1239604908) (.v 12))) (.mul (316964135) (.v 13))) (.mul (787406811) (.v 14))) (.k 0)
private noncomputable def lp729c5eb6cdr73:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp729c5eb6cdr74:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp729c5eb6cdr75:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp729c5eb6cdr76:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp729c5eb6cdr77:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp729c5eb6cdr78:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp729c5eb6cdr79:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp729c5eb6cdr80:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp729c5eb6cdr81:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp729c5eb6cdr82:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp729c5eb6cdr83:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp729c5eb6cdr84:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp729c5eb6cdr85:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp729c5eb6cdr86:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp729c5eb6cdr87:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr88:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp729c5eb6cdr89:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp729c5eb6cdr90:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp729c5eb6cdr91:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp729c5eb6cdr92:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp729c5eb6cdr93:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp729c5eb6cdr94:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp729c5eb6cdr95:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp729c5eb6cdr96:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr97:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def lp729c5eb6cdr98:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp729c5eb6cdr99:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp729c5eb6cdr100:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp729c5eb6cdr101:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp729c5eb6cdr102:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp729c5eb6cdr103:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def lp729c5eb6cdr104:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr105:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr106:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp729c5eb6cdr107:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp729c5eb6cdr108:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp729c5eb6cdr109:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp729c5eb6cdr110:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp729c5eb6cdr111:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp729c5eb6cdr112:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp729c5eb6cdr113:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp729c5eb6cdr114:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp729c5eb6cdr115:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp729c5eb6cdr116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp729c5eb6cdr117:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp729c5eb6cdr118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp729c5eb6cdr119:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp729c5eb6cdr120:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp729c5eb6cdr121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp729c5eb6cdr122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp729c5eb6cdr123:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp729c5eb6cdr124:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp729c5eb6cdr125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp729c5eb6cdr126:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp729c5eb6cdr127:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp729c5eb6cdr128:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp729c5eb6cdr129:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp729c5eb6cdr130:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp729c5eb6cdr131:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp729c5eb6cdr132:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp729c5eb6cdr133:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr134:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr135:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp729c5eb6cdr136:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp729c5eb6cdr137:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr138:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr139:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr140:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-256604532) (.v 3))) (.mul (23057878263) (.sub (.v 4) (.v 5)))) (.mul (-22801257731) (.v 6))) (.mul (-1749606118) (.sub (.v 7) (.v 5)))) (.mul (764114086) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1065413707) (.v 9))) (.mul (9523362100) (.v 10))) (.mul (-12535531712) (.v 11))) (.mul (100) (.v 12))) (.mul (1239604908) (.v 13))) (.mul (316964135) (.v 14))) (.mul (787406811) (.v 15))) (.k 0)
private noncomputable def lp729c5eb6cdr141:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr142:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp729c5eb6cdr143:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp729c5eb6cdr144:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp729c5eb6cdr145:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp729c5eb6cdr146:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp729c5eb6cdr147:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp729c5eb6cdr148:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp729c5eb6cdr149:FQ.R:=.le (.v 7) (.neg (.k 1286))
private noncomputable def lp729c5eb6cdr150:FQ.R:=.le (.mul (128) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr151:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp729c5eb6cdr152:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp729c5eb6cdr153:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr154:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp729c5eb6cdr155:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp729c5eb6cdr156:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp729c5eb6cdr157:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp729c5eb6cdr158:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp729c5eb6cdr159:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp729c5eb6cdr160:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp729c5eb6cdr161:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp729c5eb6cdr162:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp729c5eb6cdr163:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr164:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 14)
private noncomputable def lp729c5eb6cdr165:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp729c5eb6cdr166:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp729c5eb6cdr167:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp729c5eb6cdr168:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp729c5eb6cdr169:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp729c5eb6cdr170:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr171:FQ.R:=.le (.mul (9) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr172:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lp729c5eb6cdr173:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp729c5eb6cdr174:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def lp729c5eb6cdr175:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp729c5eb6cdr176:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp729c5eb6cdr177:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp729c5eb6cdr178:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp729c5eb6cdr179:FQ.R:=.le (.add (.neg (.k 1286)) (.k 1)) (.v 7)
private noncomputable def lp729c5eb6cdr180:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 49)))
private noncomputable def lp729c5eb6cdr181:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp729c5eb6cdr182:FQ.R:=.le (.v 9) (.k 5073)
private noncomputable def lp729c5eb6cdr183:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp729c5eb6cdr184:FQ.R:=.le (.add (.k 5069) (.k 1)) (.v 9)
private noncomputable def lp729c5eb6cdr185:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp729c5eb6cdr186:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp729c5eb6cdr187:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp729c5eb6cdr188:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr189:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp729c5eb6cdr190:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp729c5eb6cdr191:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp729c5eb6cdr192:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp729c5eb6cdr193:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp729c5eb6cdr194:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp729c5eb6cdr195:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr196:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr197:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr198:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr199:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp729c5eb6cdr200:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp729c5eb6cdr201:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr202:FQ.R:=.le (.mul (2) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr203:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr204:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp729c5eb6cdr205:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp729c5eb6cdr206:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp729c5eb6cdr207:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp729c5eb6cdr208:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr209:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def lp729c5eb6cdr210:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp729c5eb6cdr211:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp729c5eb6cdr212:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp729c5eb6cdr213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp729c5eb6cdr214:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lp729c5eb6cdr215:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp729c5eb6cdr216:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lp729c5eb6cdr217:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lp729c5eb6cdr218:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp729c5eb6cdr219:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp729c5eb6cdr220:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp729c5eb6cdr221:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp729c5eb6cdr222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp729c5eb6cdr223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp729c5eb6cdr224:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp729c5eb6cdr225:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp729c5eb6cdr226:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp729c5eb6cdr227:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp729c5eb6cdr228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp729c5eb6cdr229:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp729c5eb6cdr230:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp729c5eb6cdr231:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp729c5eb6cdr232:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def lp729c5eb6cdr233:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def lp729c5eb6cdr234:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp729c5eb6cdr235:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp729c5eb6cdr236:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp729c5eb6cdr237:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp729c5eb6cdr238:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp729c5eb6cdr239:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def lp729c5eb6cdr240:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr241:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def lp729c5eb6cdr242:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def lp729c5eb6cdr243:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr244:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp729c5eb6cdr245:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def lp729c5eb6cdr246:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 128))
private noncomputable def lp729c5eb6cdr247:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp729c5eb6cdr248:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp729c5eb6cdr249:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp729c5eb6cdr250:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp729c5eb6cdr251:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lp729c5eb6cdr252:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr253:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp729c5eb6cdr254:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp729c5eb6cdr255:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lp729c5eb6cdr256:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp729c5eb6cdr257:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp729c5eb6cdr258:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp729c5eb6cdr259:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lp729c5eb6cdr260:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp729c5eb6cdr261:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp729c5eb6cdr262:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lp729c5eb6cdr263:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 128))
@[reducible] private noncomputable def lp729c5eb6cdc0:List FQ.C:=[⟨[lp729c5eb6cdr0,lp729c5eb6cdr1],[1,1]⟩,⟨[lp729c5eb6cdr1,lp729c5eb6cdr0],[1,1]⟩,⟨[lp729c5eb6cdr2,lp729c5eb6cdr3],[1,1]⟩]
private theorem lp729c5eb6cdk0:FQ.allOk 1 lp729c5eb6cdc0=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc1:List FQ.C:=[⟨[lp729c5eb6cdr4,lp729c5eb6cdr5,lp729c5eb6cdr6],[4,1,1]⟩,⟨[lp729c5eb6cdr4,lp729c5eb6cdr5,lp729c5eb6cdr7],[4,1,1]⟩,⟨[lp729c5eb6cdr4,lp729c5eb6cdr5,lp729c5eb6cdr8],[4,1,1]⟩]
private theorem lp729c5eb6cdk1:FQ.allOk 2 lp729c5eb6cdc1=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc2:List FQ.C:=[⟨[lp729c5eb6cdr9,lp729c5eb6cdr10],[1,1]⟩,⟨[lp729c5eb6cdr11,lp729c5eb6cdr12],[1,1]⟩,⟨[lp729c5eb6cdr13,lp729c5eb6cdr14],[1,1]⟩,⟨[lp729c5eb6cdr14,lp729c5eb6cdr13],[1,1]⟩]
private theorem lp729c5eb6cdk2:FQ.allOk 3 lp729c5eb6cdc2=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc3:List FQ.C:=[⟨[lp729c5eb6cdr15,lp729c5eb6cdr16,lp729c5eb6cdr17,lp729c5eb6cdr18,lp729c5eb6cdr19,lp729c5eb6cdr20],[2,2,-1,1,4,3]⟩,⟨[lp729c5eb6cdr15,lp729c5eb6cdr21,lp729c5eb6cdr22,lp729c5eb6cdr23,lp729c5eb6cdr24,lp729c5eb6cdr25],[2,-1,-2,1,1,4]⟩]
private theorem lp729c5eb6cdk3:FQ.allOk 5 lp729c5eb6cdc3=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc4:List FQ.C:=[⟨[lp729c5eb6cdr26,lp729c5eb6cdr27,lp729c5eb6cdr28,lp729c5eb6cdr29,lp729c5eb6cdr30,lp729c5eb6cdr31],[2,1,1,1,-3,1]⟩,⟨[lp729c5eb6cdr26,lp729c5eb6cdr27,lp729c5eb6cdr32,lp729c5eb6cdr33,lp729c5eb6cdr34,lp729c5eb6cdr35,lp729c5eb6cdr36],[5,3,3,3,1,-4,6]⟩]
private theorem lp729c5eb6cdk4:FQ.allOk 6 lp729c5eb6cdc4=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc5:List FQ.C:=[⟨[lp729c5eb6cdr15,lp729c5eb6cdr37,lp729c5eb6cdr38,lp729c5eb6cdr39,lp729c5eb6cdr40,lp729c5eb6cdr41,lp729c5eb6cdr42,lp729c5eb6cdr43],[39,38,1,8,1,1,1,4]⟩]
private theorem lp729c5eb6cdk5:FQ.allOk 7 lp729c5eb6cdc5=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc6:List FQ.C:=[⟨[lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr32,lp729c5eb6cdr33,lp729c5eb6cdr44,lp729c5eb6cdr45,lp729c5eb6cdr46,lp729c5eb6cdr47,lp729c5eb6cdr48],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr32,lp729c5eb6cdr33,lp729c5eb6cdr44,lp729c5eb6cdr45,lp729c5eb6cdr46,lp729c5eb6cdr49,lp729c5eb6cdr48],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr32,lp729c5eb6cdr33,lp729c5eb6cdr44,lp729c5eb6cdr45,lp729c5eb6cdr46,lp729c5eb6cdr50,lp729c5eb6cdr48],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp729c5eb6cdr15,lp729c5eb6cdr37,lp729c5eb6cdr51,lp729c5eb6cdr52,lp729c5eb6cdr53,lp729c5eb6cdr54,lp729c5eb6cdr55,lp729c5eb6cdr56],[155,155,1,12,60,3,24,10]⟩,⟨[lp729c5eb6cdr15,lp729c5eb6cdr37,lp729c5eb6cdr38,lp729c5eb6cdr33,lp729c5eb6cdr57,lp729c5eb6cdr58,lp729c5eb6cdr59,lp729c5eb6cdr60,lp729c5eb6cdr61],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp729c5eb6cdr15,lp729c5eb6cdr37,lp729c5eb6cdr38,lp729c5eb6cdr33,lp729c5eb6cdr57,lp729c5eb6cdr58,lp729c5eb6cdr59,lp729c5eb6cdr60,lp729c5eb6cdr62],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp729c5eb6cdr15,lp729c5eb6cdr37,lp729c5eb6cdr38,lp729c5eb6cdr33,lp729c5eb6cdr57,lp729c5eb6cdr58,lp729c5eb6cdr60,lp729c5eb6cdr63,lp729c5eb6cdr64],[56,24,4,8,8,8,-4,-1,20]⟩]
private theorem lp729c5eb6cdk6:FQ.allOk 8 lp729c5eb6cdc6=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc7:List FQ.C:=[⟨[lp729c5eb6cdr26,lp729c5eb6cdr27,lp729c5eb6cdr38,lp729c5eb6cdr33,lp729c5eb6cdr65,lp729c5eb6cdr66,lp729c5eb6cdr67,lp729c5eb6cdr68,lp729c5eb6cdr69,lp729c5eb6cdr52],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp729c5eb6cdr26,lp729c5eb6cdr27,lp729c5eb6cdr32,lp729c5eb6cdr33,lp729c5eb6cdr44,lp729c5eb6cdr58,lp729c5eb6cdr59,lp729c5eb6cdr70,lp729c5eb6cdr63,lp729c5eb6cdr71],[4,8,2,2,2,4,2,-2,1,2]⟩]
private theorem lp729c5eb6cdk7:FQ.allOk 9 lp729c5eb6cdc7=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc8:List FQ.C:=[⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr15,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr79,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr82,lp729c5eb6cdr83,lp729c5eb6cdr84,lp729c5eb6cdr85],[1,764114086,20705742183,16000,100,1065413707,9523362100,13506980914,7801259231,13506996914,1493001586,256604532,1239604908,316964135,787406811]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr15,lp729c5eb6cdr74,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr79,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr82,lp729c5eb6cdr83,lp729c5eb6cdr84,lp729c5eb6cdr86,lp729c5eb6cdr87],[1,764114086,20705742183,16000,1065413707,9523362100,13506980914,7801259231,13506996914,1493001586,256604532,1239604908,316964135,100,787406811]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr15,lp729c5eb6cdr75,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr91,lp729c5eb6cdr92,lp729c5eb6cdr93,lp729c5eb6cdr94,lp729c5eb6cdr95,lp729c5eb6cdr96],[4,3056456344,4958419632,119999948000,400,4261654828,3902376304,34191072096,16850944388,91205030924,5972006344,85233088580,19254308643,1267856540,3149627244]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr15,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr91,lp729c5eb6cdr92,lp729c5eb6cdr93,lp729c5eb6cdr94,lp729c5eb6cdr95,lp729c5eb6cdr86,lp729c5eb6cdr87],[4,3056456344,4958419632,119999948000,4261654828,3902376304,34191072096,16850944388,91205030924,5972006344,85233088580,19254308643,1267856540,400,3149627244]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr15,lp729c5eb6cdr75,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr91,lp729c5eb6cdr92,lp729c5eb6cdr93,lp729c5eb6cdr95,lp729c5eb6cdr97,lp729c5eb6cdr98],[4,3056456344,4958419632,119999948000,400,4261654828,3902376304,34191072096,16850944388,91205030924,5972006344,85233088580,1267856540,16104681399,3149627244]⟩]
private theorem lp729c5eb6cdk8:FQ.allOk 15 lp729c5eb6cdc8=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc9:List FQ.C:=[⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr101,lp729c5eb6cdr102,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr106],[9,6877026774,11156444172,209612161072,767712210472,236700669733,48107010995,900,4827042313,28635447563,29125648058,357062385030,-56693534929,2852677215,7086661299,4761681050]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr102,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr107,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr108,lp729c5eb6cdr106],[27,20631080322,33469332516,666962585315,2532873716820,825951024711,2700,142850377635,1960891755,1185075224982,980472810,-189388774039,8558031645,21259983897,4827042313,14285043150]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr108,lp729c5eb6cdr110],[6,4584684516,7437629448,70861813548,60783575782,600,104845243146,57140166615,5985,62228598866,63924810450,-55125280931,1901784810,4724440866,2130827414,136807654356]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr112,lp729c5eb6cdr113,lp729c5eb6cdr114],[2,1528228172,2479209816,17593731659,34430089032,34870740659,200,21308272145,57869178586,-10525834804,633928270,1574813622,2261547945,4520823503,1065413707,19695784076]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr101,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr115],[12,9169369032,14875258896,447473917020,433254976120,118174712436,1200,63924814440,1330,127849632870,401464929612,-63155004834,3803569620,9448881732,13569287670,6392481577]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr116,lp729c5eb6cdr117],[10,7641140860,12396049080,100671077290,36148672580,1000,114006378630,95233621000,49174021450,37743227100,131128371450,-52629174020,3169641350,7874068110,3036784664,2290283871]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr112,lp729c5eb6cdr118],[2,1528228172,2479209816,62312368346,29592618840,5327064545,200,21308272145,19695784076,34948414382,-10525834804,633928270,1574813622,2261547945,15981205605,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr119],[12,9169369032,14875258896,203408016956,49706068200,127849620900,1200,42616548280,127849632870,118174704456,145765663872,-63155008824,3803569620,9448881732,13569287670,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr120],[24,18338738064,29750517792,255699721560,269878329520,236349408912,255699241800,2400,42616548280,255699265740,376764424304,-126310017648,7607139240,18897763464,27138575340,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr121,lp729c5eb6cdr122,lp729c5eb6cdr114],[40,30564563440,49584196320,926476971725,417352370460,787831283240,4000,426165442900,976550631600,-210516696080,12678565400,31496272440,45230958900,4520823503,16787450637,303499211460]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr121,lp729c5eb6cdr115],[8,6112912688,9916839264,377099060369,288836604640,800,42616556260,85233088580,78783128324,267643270448,-42103339216,2535713080,6299254488,9046191780,399,4261654429]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr116,lp729c5eb6cdr117],[2,1528228172,2479209816,25379350316,22965139090,200,12311006010,21308272145,18038915136,20980539432,-10525834804,633928270,1574813622,2261547945,82843447,982570260]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr121,lp729c5eb6cdr118],[4,3056456344,4958419632,36434363967,61555022070,400,40246751920,18083294012,2369792370,48588554624,-21051669608,1267856540,3149627244,2153303520,1065413707,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr120],[24,18338738064,29750517792,492049130472,269878329520,255699241800,2400,42616548280,255699265740,236349408912,376764424304,-126310017648,7607139240,18897763464,27138575340,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr121,lp729c5eb6cdr124,lp729c5eb6cdr114],[40,30564563440,49584196320,214177267385,523580355980,4000,380934484000,347668994200,599999940000,305052606120,-210516696080,12678565400,31496272440,4520823503,16787450637,303499211460]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr116,lp729c5eb6cdr117],[10,7641140860,12396049080,62927850190,37743227100,36148672580,1000,114006378630,95233621000,49174021450,131128371450,-52629174020,3169641350,7874068110,3036784664,2290283871]⟩]
private theorem lp729c5eb6cdk9:FQ.allOk 16 lp729c5eb6cdc9=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc10:List FQ.C:=[⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr121,lp729c5eb6cdr118],[4,3056456344,4958419632,18351069955,18083294012,12966467446,400,38093448400,16683605408,50958346994,48588554624,-21051669608,1267856540,3149627244,1065413707,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr119],[12,9169369032,14875258896,60380278400,118174704456,6936991128,1200,42616548280,107343342102,6937003098,120912629772,145765663872,-63155008824,3803569620,9448881732,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr121,lp729c5eb6cdr125],[4,3056456344,4958419632,18351069955,18083294012,12966467446,400,38093448400,16683605408,50958346994,48588554624,-21051669608,1267856540,3149627244,1065413707,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr121,lp729c5eb6cdr126,lp729c5eb6cdr114],[260,198669662360,322297276080,1518058117780,3235397807500,26000,2476074146000,2259848462300,3899999610000,1647092927040,-1368358524520,82410675100,204725770860,37779078088,16787450637,1804870368120]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr121,lp729c5eb6cdr127,lp729c5eb6cdr114],[560,427903888160,694178748480,2830607237020,10929363443920,56000,3496029249720,1837053526280,4129262674320,4270736485680,-2947233745120,177499915600,440947814160,96866430316,16787450637,3577490934960]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr127,lp729c5eb6cdr115],[16,12225825376,19833678528,754198156648,577673262480,1600,85233085920,170466177160,157566272608,535286551536,-84206678432,5071426160,12598508976,18092383560,133,8523308060]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr117],[2,1528228172,2479209816,10654173060,8284344700,19695784076,21308270150,200,10654137070,21308272145,24294277312,-10525834804,633928270,1574813622,2261547945,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr121,lp729c5eb6cdr118],[4,3056456344,4958419632,18351069955,18083294012,61555022070,400,40246751920,2369792370,48588554624,-21051669608,1267856540,3149627244,2153303520,1065413707,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr119],[12,9169369032,14875258896,85233312500,49706068200,118174704456,127849620900,1200,42616548280,127849632870,145765663872,-63155008824,3803569620,9448881732,13569287670,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr112,lp729c5eb6cdr128],[2,1528228172,2479209816,40246683930,19695784076,200,3065516600,15981207600,5327064545,34948382382,32000,-10525834804,633928270,1574813622,15981205605,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr129,lp729c5eb6cdr122,lp729c5eb6cdr114],[80,61129126880,99168392640,2237223941205,1105954151100,1575662566480,8000,852330885800,2133934203320,-421033392160,25357130800,62992544880,90461917800,4520823503,38095724777,742623128010]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr129,lp729c5eb6cdr115],[4,3056456344,4958419632,149157925125,144418242470,39391564162,400,21308302070,42616544290,133821603304,-21051669608,1267856540,3149627244,4523095890,399,2130827015]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr117],[2,1528228172,2479209816,30349957136,8284344700,21308270150,200,10654137070,21308272145,19695784076,24294277312,-10525834804,633928270,1574813622,2261547945,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr129,lp729c5eb6cdr118],[22,16810509892,27271307976,292989165315,229631573610,184691213626,234390971650,2200,234390993595,352470146992,-115784182844,6973210970,17322949842,24877027395,3196241121,8523309656]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr129,lp729c5eb6cdr124,lp729c5eb6cdr114],[80,61129126880,99168392640,541375122345,1137577182020,8000,761868968000,695337988400,1199999880000,610105212240,-421033392160,25357130800,62992544880,4520823503,38095724777,742623128010]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr130,lp729c5eb6cdr115],[8,6112912688,9916839264,377099070344,288836604640,800,42616556260,85233088580,78783128324,267643270448,-42103339216,2535713080,6299254488,9046191780,399,4261654429]⟩]
private theorem lp729c5eb6cdk10:FQ.allOk 16 lp729c5eb6cdc10=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc11:List FQ.C:=[⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr117],[2,1528228172,2479209816,31962443210,50900885000,19695784076,200,10654137070,19046722205,1995,21308270150,24294277312,-10525834804,633928270,1574813622,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr129,lp729c5eb6cdr118],[22,16810509892,27271307976,527380136965,698413516910,184691213626,2200,209513944255,21945,234390971650,352470146992,-115784182844,6973210970,17322949842,3196241121,8523309656]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr119],[12,9169369032,14875258896,213082933400,305405310000,118174704456,1200,42616548280,114280333230,11970,127849620900,145765663872,-63155008824,3803569620,9448881732,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr120],[24,18338738064,29750517792,511398963360,781276813120,236349408912,2400,42616548280,228560666460,23940,255699241800,376764424304,-126310017648,7607139240,18897763464,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr129,lp729c5eb6cdr125],[22,16810509892,27271307976,527380136965,698413516910,184691213626,2200,209513944255,21945,234390971650,352470146992,-115784182844,6973210970,17322949842,3196241121,8523309656]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr129,lp729c5eb6cdr126,lp729c5eb6cdr114],[500,382057043000,619802454000,3907410730340,6919378763740,50000,4761681050000,4345862427500,7499999250000,3051243080960,-2631458701000,158482067500,393703405500,37779078088,38095724777,4546155238120]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr126,lp729c5eb6cdr115],[8,6112912688,9916839264,298315936700,288836620600,78783136304,800,42616545620,85233088580,267643270448,-42103339216,2535713080,6299254488,9046191780,133,4261654030]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr116,lp729c5eb6cdr117],[10,7641140860,12396049080,99076522770,72297345160,37743227100,1000,114006378630,95233621000,121471366610,167277044030,-52629174020,3169641350,7874068110,3036784664,2290283871]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr129,lp729c5eb6cdr127,lp729c5eb6cdr114],[1040,794678649440,1289189104320,7609312462140,21957956629840,104000,6492625749480,3411670834520,7668630680880,7931367759120,-5473434098080,329642700400,818903083440,96866430316,38095724777,9273143416360]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr127,lp729c5eb6cdr115],[16,12225825376,19833678528,596631884040,577673262480,157566272608,1600,85233085920,170466177160,535286551536,-84206678432,5071426160,12598508976,18092383560,133,8523308060]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr131,lp729c5eb6cdr122,lp729c5eb6cdr114],[60,45846845160,74376294480,1581850456465,761653260780,1272163394920,6000,639248164350,1555242417460,-315775044120,19017848100,47244408660,67846438350,4520823503,27441587707,590873522280]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr131,lp729c5eb6cdr115],[4,3056456344,4958419632,188549501257,144418262420,400,21308298080,42616544290,39391568152,133821611284,-21051669608,1267856540,3149627244,4523095890,399,2130827015]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr131,lp729c5eb6cdr118],[20,15282281720,24792098160,282334992255,295926188400,196957840760,213082701500,2000,213082721450,349484143820,-105258348040,6339282700,15748136220,22615479450,3196241121,7457895949]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr131,lp729c5eb6cdr124,lp729c5eb6cdr114],[60,45846845160,74376294480,377776194865,920995239060,6000,571401726000,521503491300,899999910000,457578909180,-315775044120,19017848100,47244408660,4520823503,27441587707,590873522280]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr130,lp729c5eb6cdr115],[8,6112912688,9916839264,298315942020,288836604640,78783128324,800,42616556260,85233088580,267643270448,-42103339216,2535713080,6299254488,9046191780,399,4261654429]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr131,lp729c5eb6cdr118],[20,15282281720,24792098160,495417693755,722091591400,196957840760,2000,190467222050,19950,213082701500,349484143820,-105258348040,6339282700,15748136220,3196241121,7457895949]⟩]
private theorem lp729c5eb6cdk11:FQ.allOk 16 lp729c5eb6cdc11=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc12:List FQ.C:=[⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr131,lp729c5eb6cdr125],[20,15282281720,24792098160,495417693755,722091591400,196957840760,2000,190467222050,19950,213082701500,349484143820,-105258348040,6339282700,15748136220,3196241121,7457895949]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr131,lp729c5eb6cdr126,lp729c5eb6cdr114],[380,290363352680,471049865040,2712734424060,5832969847380,38000,3618877598000,3302855444900,5699999430000,2349168004000,-1999908612760,120446371300,299214588180,37779078088,27441587707,3742198974440]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr111,lp729c5eb6cdr126,lp729c5eb6cdr115],[8,6112912688,9916839264,377099073004,288836620600,800,42616545620,85233088580,78783136304,267643270448,-42103339216,2535713080,6299254488,9046191780,133,4261654030]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr123,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr105,lp729c5eb6cdr131,lp729c5eb6cdr127,lp729c5eb6cdr114],[800,611291268800,991683926400,5219959849580,12279936520800,80000,7618689680000,6953379884000,11999998800000,6101052122400,-4210333921600,253571308000,629925448800,96866430316,27441587707,7878313630400]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr101,lp729c5eb6cdr102,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr86,lp729c5eb6cdr87,lp729c5eb6cdr106],[9,6877026774,11156444172,209612161072,767712210472,236700669733,48107010995,4827042313,28635447563,29125648058,357062385030,-56693534929,2852677215,900,7086661299,4761681050]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr102,lp729c5eb6cdr81,lp729c5eb6cdr107,lp729c5eb6cdr103,lp729c5eb6cdr104,lp729c5eb6cdr86,lp729c5eb6cdr87,lp729c5eb6cdr108],[12,9169369032,14875258896,21308466140,561104587710,309949171716,82317928005,31962417195,63924810450,273615284772,11970,-41846734684,3803569620,1200,9448881732,4261654828]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr132,lp729c5eb6cdr75,lp729c5eb6cdr102,lp729c5eb6cdr81,lp729c5eb6cdr107,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr135,lp729c5eb6cdr106,lp729c5eb6cdr136,lp729c5eb6cdr137],[24,18338738064,29750517792,1150647187560,2505288609128,42616540300,2400,85233080600,1570027728264,23940,-254159662488,7607139240,16226716018,7861018465,17708910503,18897763464]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr108,lp729c5eb6cdr110,lp729c5eb6cdr137],[6,4584684516,7437629448,70861813548,60783575782,600,104845243146,57140166615,5985,62228598866,63924810450,-55125280931,1901784810,2130827414,136807654356,4724440866]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr108,lp729c5eb6cdr111,lp729c5eb6cdr113,lp729c5eb6cdr137],[4,3056456344,4958419632,53270748685,144418334240,39391576132,400,21308266160,42616544290,133821643204,-21051668278,1267856540,266,4523095890,2130827015,3149627244]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr108,lp729c5eb6cdr121,lp729c5eb6cdr137],[30,22923422580,37188147240,354309067740,94906184755,3000,296213458470,285700863000,456025454670,64129173965,547636809510,-142618962920,9508924050,3053711828,11400637863,23622204330]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr123,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr112,lp729c5eb6cdr128,lp729c5eb6cdr137],[2,1528228172,2479209816,40246683930,19695784076,200,3065516600,15981207600,5327064545,34948382382,32000,-10525834804,633928270,15981205605,1065413707,1574813622]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr111,lp729c5eb6cdr129,lp729c5eb6cdr137,lp729c5eb6cdr122],[4,3056456344,4958419632,149157925125,144418242470,39391564162,400,21308302070,42616544290,133821603304,-21051669608,1267856540,4523095890,399,3149627244,2130827015]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr137,lp729c5eb6cdr124],[2,1528228172,2479209816,31962443210,50900885000,19695784076,200,10654137070,19046722205,1995,21308270150,24294277312,-10525834804,633928270,1574813622,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr129,lp729c5eb6cdr137,lp729c5eb6cdr125],[22,16810509892,27271307976,527380136965,698413516910,184691213626,2200,209513944255,21945,234390971650,352470146992,-115784182844,6973210970,3196241121,17322949842,8523309656]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr137,lp729c5eb6cdr126],[12,9169369032,14875258896,213082933400,305405310000,118174704456,1200,42616548280,114280333230,11970,127849620900,145765663872,-63155008824,3803569620,9448881732,1065413707]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr137,lp729c5eb6cdr127],[24,18338738064,29750517792,511398963360,781276813120,236349408912,2400,42616548280,228560666460,23940,255699241800,376764424304,-126310017648,7607139240,18897763464,1065413707]⟩]
private theorem lp729c5eb6cdk12:FQ.allOk 16 lp729c5eb6cdc12=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc13:List FQ.C:=[⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr111,lp729c5eb6cdr131,lp729c5eb6cdr137,lp729c5eb6cdr122],[4,3056456344,4958419632,149157933105,144418262420,39391568152,400,21308298080,42616544290,133821611284,-21051669608,1267856540,4523095890,399,3149627244,2130827015]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr100,lp729c5eb6cdr74,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr80,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr137,lp729c5eb6cdr130,lp729c5eb6cdr124],[10,7641140860,12396049080,62927850190,37743227100,36148672580,1000,114006378630,95233621000,49174021450,131128371450,-52629174020,3169641350,7874068110,3036784664,2290283871]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr133,lp729c5eb6cdr134,lp729c5eb6cdr131,lp729c5eb6cdr137,lp729c5eb6cdr125],[20,15282281720,24792098160,495417693755,722091591400,196957840760,2000,190467222050,19950,213082701500,349484143820,-105258348040,6339282700,3196241121,15748136220,7457895949]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr132,lp729c5eb6cdr75,lp729c5eb6cdr102,lp729c5eb6cdr81,lp729c5eb6cdr107,lp729c5eb6cdr138,lp729c5eb6cdr139,lp729c5eb6cdr135,lp729c5eb6cdr106,lp729c5eb6cdr136,lp729c5eb6cdr137],[24,18338738064,29750517792,1150647187560,2505288609128,42616540300,2400,85233080600,1570027728264,23940,254159662488,7607139240,16226716018,7861018465,17708910503,18897763464]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr138,lp729c5eb6cdr139,lp729c5eb6cdr108,lp729c5eb6cdr110,lp729c5eb6cdr137],[6,4584684516,7437629448,70861813548,60783575782,600,104845243146,57140166615,5985,62228598866,63924810450,55125280931,1901784810,2130827414,136807654356,4724440866]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr81,lp729c5eb6cdr138,lp729c5eb6cdr139,lp729c5eb6cdr108,lp729c5eb6cdr111,lp729c5eb6cdr113,lp729c5eb6cdr137],[4,3056456344,4958419632,92662324817,144418334240,400,21308266160,42616544290,39391576132,133821643204,21051668278,1267856540,266,4523095890,2130827015,3149627244]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr138,lp729c5eb6cdr139,lp729c5eb6cdr108,lp729c5eb6cdr121,lp729c5eb6cdr137],[30,22923422580,37188147240,354309067740,94906184755,3000,296213458470,285700863000,456025454670,64129173965,547636809510,142618962920,9508924050,3053711828,11400637863,23622204330]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr80,lp729c5eb6cdr81,lp729c5eb6cdr123,lp729c5eb6cdr138,lp729c5eb6cdr139,lp729c5eb6cdr112,lp729c5eb6cdr128,lp729c5eb6cdr137],[2,1528228172,2479209816,40246683930,19695784076,200,3065516600,15981207600,5327064545,34948382382,32000,10525834804,633928270,15981205605,1065413707,1574813622]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr138,lp729c5eb6cdr139,lp729c5eb6cdr108,lp729c5eb6cdr129,lp729c5eb6cdr137],[150,114617112900,185940736200,745487931030,550535176195,15000,2279111942760,1428504165375,149625,1498711782335,1598120261250,637090562180,47544620250,30469409624,34201913589,118111021650]⟩,⟨[lp729c5eb6cdr72,lp729c5eb6cdr73,lp729c5eb6cdr88,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr75,lp729c5eb6cdr109,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr91,lp729c5eb6cdr80,lp729c5eb6cdr138,lp729c5eb6cdr139,lp729c5eb6cdr108,lp729c5eb6cdr131,lp729c5eb6cdr137],[120,91693690320,148752588960,733197999180,588636433175,12000,2096904862920,1142803332300,119700,1187568788005,1278496209000,532473725470,38035696200,19815272554,34201913589,94488817320]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr144,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr149,lp729c5eb6cdr150],[3,2292342258,3718814724,121946694971,53542945778,300,3000157332,99201047250,143542936778,1065413707,950892405,68403821193,2362220433,76709780919,68403827178,15676581319]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr152,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr146,lp729c5eb6cdr154],[3,3718814724,97346527042,55647099014,1493001586,1493001586,300,3196241121,28570086300,6784643835,2292342258,95521383164,21596241807,938954192,950892405,65417818021,2362220433]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr143,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr146,lp729c5eb6cdr155,lp729c5eb6cdr156,lp729c5eb6cdr154],[3,3718814724,97346527042,55647099014,1493001586,1493001586,300,3196241121,28570086300,6784643835,21596241807,938954192,950892405,65417818021,95521383164,-2292342258,2362220433]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr143,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr146,lp729c5eb6cdr157,lp729c5eb6cdr158,lp729c5eb6cdr154],[3,3718814724,97346527042,55647099014,1493001586,1493001586,300,3196241121,28570086300,6784643835,21596241807,938954192,950892405,65417818021,-94757269078,764114086,2362220433]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr143,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr146,lp729c5eb6cdr159,lp729c5eb6cdr160,lp729c5eb6cdr154],[3,3718814724,97346527042,55647099014,1493001586,1493001586,300,3196241121,28570086300,6784643835,21596241807,938954192,950892405,65417818021,93229040906,2292342258,2362220433]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr152,lp729c5eb6cdr143,lp729c5eb6cdr161,lp729c5eb6cdr162,lp729c5eb6cdr163,lp729c5eb6cdr164,lp729c5eb6cdr84,lp729c5eb6cdr154],[3,162764345063,25543533871,1493001586,1493001586,300,3196241121,28570086300,6784643835,2292342258,51699806950,35314252878,30103565143,1913723023,950892405,3718814724,2362220433]⟩]
private theorem lp729c5eb6cdk13:FQ.allOk 16 lp729c5eb6cdc13=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc14:List FQ.C:=[⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr165,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr168,lp729c5eb6cdr169,lp729c5eb6cdr170,lp729c5eb6cdr171,lp729c5eb6cdr172],[6,4584684516,43192483614,124234357098,600,6392482242,40023007551,17117165049,46807651386,1539627192,2986003172,84027984656,75213190272,7437629448,1901784810,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr143,lp729c5eb6cdr169,lp729c5eb6cdr173,lp729c5eb6cdr137,lp729c5eb6cdr174,lp729c5eb6cdr175,lp729c5eb6cdr148,lp729c5eb6cdr135],[3,2292342258,3718814724,2986075172,169548988898,1493001586,1493001586,300,3196241121,84027984656,37606595136,938954192,950892405,2362220433,65417818021,63924816435,28570086300]⟩]
private theorem lp729c5eb6cdk14:FQ.allOk 16 lp729c5eb6cdc14=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc15:List FQ.C:=[⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr38,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr78,lp729c5eb6cdr178,lp729c5eb6cdr152,lp729c5eb6cdr143,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr179,lp729c5eb6cdr180],[2,2479209816,52176488656,8704816608,2130827414,200,19046724200,2130827414,8261204858,50877749148,1528228172,68704810608,633928270,11771417626,1574813622,22321817008,5109486293]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr38,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr89,lp729c5eb6cdr178,lp729c5eb6cdr152,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr150],[2,2479209816,52176488656,8704816608,2130827414,200,12016418125,2130827414,7030306075,28555932140,1528228172,44643634016,68704810608,633928270,34093234634,1574813622,470967959]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr38,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr143,lp729c5eb6cdr145,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr169,lp729c5eb6cdr182,lp729c5eb6cdr180],[4,3056456344,4958419632,752124435358,682227708579,21308272145,261671272084,400,38093448400,21308272145,802227696579,1267856540,3149627244,85233088580,50142126848,17046617317,16104681399]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr177,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr149,lp729c5eb6cdr183],[9,6877026774,11156444172,43933355786,220509155802,28635447563,289352911492,900,4827042313,177064479774,93424172984,2852677215,144942132591,7086661299,144157638805,67709473538,4761681050]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr38,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr143,lp729c5eb6cdr144,lp729c5eb6cdr145,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr169,lp729c5eb6cdr180],[48,36677476128,59501035584,1951147037741,856687056638,5985,1094461186968,4800,48002565192,5985,2296686912638,17046617317,15214278480,37795526928,1227356470764,601705522176,22790003618]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr143,lp729c5eb6cdr145,lp729c5eb6cdr147,lp729c5eb6cdr184,lp729c5eb6cdr148,lp729c5eb6cdr169,lp729c5eb6cdr179,lp729c5eb6cdr185,lp729c5eb6cdr180],[76,58072670536,94209973008,28794953076,1963256428164,7600,723775519600,28794953076,575899745520,24089274260,59842917636,52176488656,1619428683020,952700410112,1504248870716,1704100026480,305988946581]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr184,lp729c5eb6cdr148,lp729c5eb6cdr185,lp729c5eb6cdr150],[38,29036335268,47104986504,14397476538,229503778724,3800,361887759800,14397476538,1027898665660,287949872760,12044637130,752124435358,29921458818,26088244328,809714341510,852050013240,35036635549]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr178,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr144,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr186,lp729c5eb6cdr187],[4,3056456344,4958419632,123662663631,400,26790217384,2848750951,68415095296,41017887624,31643740027,470967959,1267856540,45580007236,3149627244,22469608792,-35306415658,-2848750951]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr143,lp729c5eb6cdr144,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr188,lp729c5eb6cdr156],[4,4958419632,35306415658,123662663631,2848750951,68415095296,400,26790217384,2848750951,31643740027,470967959,1267856540,45580007236,3149627244,90884704088,-44074343968,-3056456344]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr143,lp729c5eb6cdr144,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr157,lp729c5eb6cdr158],[12,14875258896,105919246974,370987990893,8546252853,205245285888,1200,80370652152,8546252853,94931220081,1412903877,3803569620,136740021708,9448881732,272654112264,-129166575560,3056456344]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr38,lp729c5eb6cdr176,lp729c5eb6cdr181,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr143,lp729c5eb6cdr144,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr148,lp729c5eb6cdr159,lp729c5eb6cdr160],[4,4958419632,123662663631,35306415658,2848750951,68415095296,400,26790217384,2848750951,155306403658,470967959,1267856540,45580007236,3149627244,90884704088,41017887624,3056456344]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr177,lp729c5eb6cdr189,lp729c5eb6cdr178,lp729c5eb6cdr152,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr144,lp729c5eb6cdr145,lp729c5eb6cdr146,lp729c5eb6cdr147,lp729c5eb6cdr135,lp729c5eb6cdr190],[4,4958419632,35306415658,123662663631,400,2848750951,22469608792,68415095296,3056456344,44074343968,31643740027,470967959,1267856540,45580007236,3149627244,26790217384,2848750951]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr192,lp729c5eb6cdr145,lp729c5eb6cdr193,lp729c5eb6cdr147],[30,37188147240,112107837128,566557715236,179424186676,145765651902,145765651902,3000,31962411210,285700863000,213082721450,22923422580,431871287472,103854580942,22658383461,9508924050,392506908126,23622204330]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr86,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr193,lp729c5eb6cdr154],[10,12396049080,71987472690,154234378098,25189868578,48588550634,48588550634,1000,10654137070,95233621000,103854580942,105645767464,7641140860,143957095824,24935786647,3169641350,130835636042,7874068110]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr193,lp729c5eb6cdr155,lp729c5eb6cdr156,lp729c5eb6cdr154],[10,12396049080,71987472690,154234378098,25189868578,48588550634,48588550634,1000,10654137070,95233621000,103854580942,105645767464,24935786647,3169641350,130835636042,143957095824,-7641140860,7874068110]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr193,lp729c5eb6cdr157,lp729c5eb6cdr158,lp729c5eb6cdr154],[30,37188147240,215962418070,462703134294,75569605734,145765651902,145765651902,3000,31962411210,285700863000,311563742826,316937302392,74807359941,9508924050,392506908126,-424230146612,7641140860,23622204330]⟩]
private theorem lp729c5eb6cdk15:FQ.allOk 17 lp729c5eb6cdc15=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc16:List FQ.C:=[⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr103,lp729c5eb6cdr153,lp729c5eb6cdr193,lp729c5eb6cdr159,lp729c5eb6cdr160,lp729c5eb6cdr154],[10,12396049080,71987472690,154234378098,25189868578,48588550634,48588550634,1000,10654137070,95233621000,103854580942,105645767464,24935786647,3169641350,130835636042,136315954964,7641140860,7874068110]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr89,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr143,lp729c5eb6cdr161,lp729c5eb6cdr162,lp729c5eb6cdr194,lp729c5eb6cdr164,lp729c5eb6cdr138,lp729c5eb6cdr154],[1,1239604908,25906761376,15395222626,100,467346588,1065413707,9056015512,1065413707,764114086,13539360667,11771417626,5275199691,14277966070,316964135,3017568686,787406811]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr89,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr143,lp729c5eb6cdr161,lp729c5eb6cdr162,lp729c5eb6cdr194,lp729c5eb6cdr195,lp729c5eb6cdr196,lp729c5eb6cdr154],[1,1239604908,25906761376,15395222626,100,467346588,1065413707,9056015512,1065413707,764114086,13539360667,11771417626,5275199691,14277966070,2066676281,316964135,787406811]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr89,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr143,lp729c5eb6cdr161,lp729c5eb6cdr162,lp729c5eb6cdr194,lp729c5eb6cdr197,lp729c5eb6cdr153,lp729c5eb6cdr154],[1,1239604908,25906761376,15395222626,100,467346588,1065413707,9056015512,1065413707,764114086,13539360667,11771417626,5275199691,14277966070,2066676281,316964135,787406811]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr84,lp729c5eb6cdr198,lp729c5eb6cdr199,lp729c5eb6cdr200,lp729c5eb6cdr174],[6,4584684516,194693054084,111294198028,600,6392482242,57140172600,13569287670,186458081812,43192483614,1539627192,2986003172,7437629448,1901784810,65417818021,65417818021,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr201,lp729c5eb6cdr202,lp729c5eb6cdr199,lp729c5eb6cdr203,lp729c5eb6cdr204],[6,4584684516,194693054084,111294198028,600,6392482242,57140172600,13569287670,186458081812,43192483614,1539627192,2986003172,7437629448,1901784810,65417818021,65417818021,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr15,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr143,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr169,lp729c5eb6cdr201,lp729c5eb6cdr171,lp729c5eb6cdr199,lp729c5eb6cdr205,lp729c5eb6cdr204],[6,4584684516,194693054084,111294198028,600,6392482242,57140172600,13569287670,43192483614,1539627192,2986003172,75213190272,7437629448,1901784810,65417818021,65417818021,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr38,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr191,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr206,lp729c5eb6cdr207,lp729c5eb6cdr133,lp729c5eb6cdr84,lp729c5eb6cdr208,lp729c5eb6cdr154],[6,4584684516,203399048056,58507022414,74397500538,74397500538,600,6392482242,57140172600,42616544290,127033943136,43192483614,113110925394,-101123566704,37583657067,7437629448,1901784810,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr100,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr191,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr173,lp729c5eb6cdr137,lp729c5eb6cdr174,lp729c5eb6cdr209,lp729c5eb6cdr210],[8,6112912688,9916839264,176379203328,79202294060,800,8523309656,76186896800,6030794520,70181923464,57589978152,-85233088580,24807484381,2535713080,6299254488,97177101268,473969205480]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr173,lp729c5eb6cdr137,lp729c5eb6cdr174,lp729c5eb6cdr175,lp729c5eb6cdr148,lp729c5eb6cdr211],[1,764114086,1239604908,1493025586,60000000000,100,1065413707,9523362100,29999997000,1493001586,15521534884,64151133,316964135,787406811,24294275317,21308272145,1493001586]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr173,lp729c5eb6cdr137,lp729c5eb6cdr174,lp729c5eb6cdr148,lp729c5eb6cdr212],[10,7641140860,12396049080,33658294774,259880145562,48588550634,48588550634,1000,10654137070,95233621000,136315954964,105645767464,-130835636042,24935786647,3169641350,7874068110,213082721450,130835636042]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr189,lp729c5eb6cdr90,lp729c5eb6cdr86,lp729c5eb6cdr207,lp729c5eb6cdr173,lp729c5eb6cdr137,lp729c5eb6cdr174,lp729c5eb6cdr135,lp729c5eb6cdr190],[10,7641140860,12396049080,71987472690,154234378098,48588550634,48588550634,1000,10654137070,107436953986,105645767464,136315954964,-130835636042,24935786647,3169641350,7874068110,95233621000,130835636042]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr86,lp729c5eb6cdr207,lp729c5eb6cdr213,lp729c5eb6cdr84,lp729c5eb6cdr105,lp729c5eb6cdr214],[10,7641140860,71987472690,154234378098,25189868578,48588550634,48588550634,1000,10654137070,95233621000,103854580942,105645767464,136315954964,-130835636042,24935786647,12396049080,3169641350,7874068110]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr215,lp729c5eb6cdr87,lp729c5eb6cdr204,lp729c5eb6cdr216],[2,1528228172,2479209816,125005665288,24799166846,24799166846,200,2130827414,19046724200,171617947808,71411497366,117751931308,14397494538,-71411497366,12527885689,633928270,1574813622,75407283596]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr215,lp729c5eb6cdr87,lp729c5eb6cdr204,lp729c5eb6cdr217,lp729c5eb6cdr185,lp729c5eb6cdr148,lp729c5eb6cdr218],[1,764114086,1239604908,7198747269,30000003000,100,1065413707,9523362100,1493001586,15521534884,64151133,316964135,787406811,24294275317,29999997000,21308272145,1493001586]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr86,lp729c5eb6cdr207,lp729c5eb6cdr215,lp729c5eb6cdr87,lp729c5eb6cdr204,lp729c5eb6cdr185,lp729c5eb6cdr148,lp729c5eb6cdr219],[10,7641140860,12396049080,71987472690,154234378098,48588550634,48588550634,1000,10654137070,95233621000,136315954964,-130835636042,24935786647,3169641350,7874068110,105645767464,213082721450,130835636042]⟩]
private theorem lp729c5eb6cdk16:FQ.allOk 17 lp729c5eb6cdc16=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc17:List FQ.C:=[⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr189,lp729c5eb6cdr86,lp729c5eb6cdr207,lp729c5eb6cdr215,lp729c5eb6cdr87,lp729c5eb6cdr204,lp729c5eb6cdr185,lp729c5eb6cdr135,lp729c5eb6cdr190],[10,7641140860,12396049080,71987472690,154234378098,48588550634,48588550634,1000,10654137070,213082721450,136315954964,-130835636042,24935786647,3169641350,7874068110,105645767464,95233621000,130835636042]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr86,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr215,lp729c5eb6cdr87,lp729c5eb6cdr204,lp729c5eb6cdr186,lp729c5eb6cdr187,lp729c5eb6cdr148],[10,7641140860,12396049080,226221850788,48588550634,48588550634,1000,10654137070,95233621000,136315954964,71987472690,-130835636042,24935786647,3169641350,7874068110,33658294774,-130835636042,213082721450]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr191,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr135,lp729c5eb6cdr223,lp729c5eb6cdr224],[3,2292342258,60938887258,89222496945,300,10654135075,36729315625,60090755471,185599336943,10654135075,168442247138,-31769957811,3718814724,950892405,15785121816,3196241121,2362220433]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr111,lp729c5eb6cdr225,lp729c5eb6cdr226,lp729c5eb6cdr224,lp729c5eb6cdr227],[10,7641140860,3259925515002,1480613424102,1000,106541360725,1410203864830,1110203654830,2345762626780,-440453947430,12396049080,3169641350,11307739725,669108196070,44109545876,7874068110,77564954682]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr111,lp729c5eb6cdr228,lp729c5eb6cdr226,lp729c5eb6cdr224,lp729c5eb6cdr55,lp729c5eb6cdr229],[2,1528228172,75252624306,200,21308272145,59999994000,28128344261,81327751946,-10525834804,2479209816,633928270,2261547945,17474207191,1065413707,1574813622,24294229312,38782477341]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr111,lp729c5eb6cdr224,lp729c5eb6cdr230,lp729c5eb6cdr231,lp729c5eb6cdr185,lp729c5eb6cdr232],[8,6112912688,85233088580,800,85233088580,80000008000,154766935420,89818092536,-35192521619,9916839264,2535713080,9046191780,6299254488,8523309656,137589986152,239999976000,142822922732]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr111,lp729c5eb6cdr225,lp729c5eb6cdr226,lp729c5eb6cdr224,lp729c5eb6cdr231,lp729c5eb6cdr185,lp729c5eb6cdr233],[16,12225825376,115738341212,1600,170466177160,30505276572,261579060536,-15880524977,19833678528,5071426160,18092383560,61010521224,8523309656,12598508976,237200998752,418989430776,273304613820]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr142,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr226,lp729c5eb6cdr224,lp729c5eb6cdr186,lp729c5eb6cdr187,lp729c5eb6cdr148],[2,1528228172,751574794,200,19046724200,15149069332,15200851814,30401699638,55472767052,-10525834804,2479209816,633928270,1065413707,1574813622,-76755873884,4546714744,42616544290]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr142,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr234,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr111,lp729c5eb6cdr235,lp729c5eb6cdr236,lp729c5eb6cdr185,lp729c5eb6cdr224],[2,1528228172,31907740972,200,21308272145,25854980904,66910805642,3990,55472767052,-10525834804,2479209816,633928270,2261547945,9847892038,1065413707,91156160178,1574813622]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr222,lp729c5eb6cdr84,lp729c5eb6cdr196,lp729c5eb6cdr111,lp729c5eb6cdr237,lp729c5eb6cdr238,lp729c5eb6cdr224],[6,4584684516,82978372178,262636280808,600,63924816435,442636262808,162798051242,456431754486,336884494276,-63539915622,7437629448,1901784810,6784643835,63924810450,6392482242,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr191,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr169,lp729c5eb6cdr197,lp729c5eb6cdr239,lp729c5eb6cdr135,lp729c5eb6cdr223,lp729c5eb6cdr154],[3,2292342258,3718814724,60938887258,89222496945,300,10654135075,36729315625,60090755471,185599336943,10654135075,168442247138,31769957811,950892405,15785121816,3196241121,2362220433]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr169,lp729c5eb6cdr197,lp729c5eb6cdr239,lp729c5eb6cdr111,lp729c5eb6cdr228,lp729c5eb6cdr225,lp729c5eb6cdr226,lp729c5eb6cdr154],[2,1528228172,2479209816,56277024546,200,21308272145,12105504176,15200851814,25854984894,55472767052,10525834804,633928270,2261547945,3795139950,751574794,1065413707,1574813622]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr234,lp729c5eb6cdr169,lp729c5eb6cdr197,lp729c5eb6cdr239,lp729c5eb6cdr111,lp729c5eb6cdr235,lp729c5eb6cdr236,lp729c5eb6cdr185,lp729c5eb6cdr154],[2,1528228172,2479209816,31907740972,200,21308272145,25854980904,66910805642,3990,55472767052,10525834804,633928270,2261547945,9847892038,1065413707,91156160178,1574813622]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr197,lp729c5eb6cdr239,lp729c5eb6cdr111,lp729c5eb6cdr237,lp729c5eb6cdr238,lp729c5eb6cdr154],[6,4584684516,7437629448,82978372178,262636280808,600,63924816435,442636262808,162798051242,456431754486,336884494276,63539915622,1901784810,6784643835,63924810450,6392482242,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr191,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr169,lp729c5eb6cdr153,lp729c5eb6cdr240,lp729c5eb6cdr135,lp729c5eb6cdr223,lp729c5eb6cdr154],[3,2292342258,3718814724,60938887258,89222496945,300,10654135075,36729315625,60090755471,185599336943,10654135075,168442247138,950892405,31769957811,15785121816,3196241121,2362220433]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr169,lp729c5eb6cdr153,lp729c5eb6cdr240,lp729c5eb6cdr111,lp729c5eb6cdr228,lp729c5eb6cdr225,lp729c5eb6cdr226,lp729c5eb6cdr154],[2,1528228172,2479209816,56277024546,200,21308272145,12105504176,15200851814,25854984894,55472767052,633928270,10525834804,2261547945,3795139950,751574794,1065413707,1574813622]⟩]
private theorem lp729c5eb6cdk17:FQ.allOk 17 lp729c5eb6cdc17=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc18:List FQ.C:=[⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr234,lp729c5eb6cdr169,lp729c5eb6cdr153,lp729c5eb6cdr240,lp729c5eb6cdr111,lp729c5eb6cdr235,lp729c5eb6cdr236,lp729c5eb6cdr185,lp729c5eb6cdr154],[2,1528228172,2479209816,31907740972,200,21308272145,25854980904,66910805642,3990,55472767052,633928270,10525834804,2261547945,9847892038,1065413707,91156160178,1574813622]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr169,lp729c5eb6cdr153,lp729c5eb6cdr240,lp729c5eb6cdr111,lp729c5eb6cdr237,lp729c5eb6cdr238,lp729c5eb6cdr154],[6,4584684516,7437629448,82978372178,262636280808,600,63924816435,442636262808,162798051242,456431754486,336884494276,1901784810,63539915622,6784643835,63924810450,6392482242,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr207,lp729c5eb6cdr188,lp729c5eb6cdr156,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr241],[10,12396049080,71987472690,154234378098,25189868578,48588550634,48588550634,1000,10654137070,95233621000,103854580942,105645767464,-130835636042,-143957095824,-7641140860,3169641350,7874068110,24935786647]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr207,lp729c5eb6cdr188,lp729c5eb6cdr156,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr242,lp729c5eb6cdr84],[10,71987472690,154234378098,25189868578,48588550634,48588550634,1000,10654137070,95233621000,103854580942,105645767464,-130835636042,-143957095824,-7641140860,3169641350,7874068110,24935786647,12396049080]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr177,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr188,lp729c5eb6cdr156,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr243,lp729c5eb6cdr183],[54,66938665032,299999528540,435412820094,5400,28962253878,345586154781,403510662537,1651901995557,791357429113,2142374310180,1754975455712,-41262160644,17116063290,42519967794,340161209574,28570086300]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr188,lp729c5eb6cdr156,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr243,lp729c5eb6cdr111,lp729c5eb6cdr228,lp729c5eb6cdr226,lp729c5eb6cdr244,lp729c5eb6cdr185],[10,12396049080,57802875612,1000,106541360725,6153425306,149871859264,392844193564,-7641140860,3169641350,7874068110,52629174020,11307739725,78140897996,5327068535,184682248746,299999970000]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr143,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr188,lp729c5eb6cdr156,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr243,lp729c5eb6cdr226,lp729c5eb6cdr186,lp729c5eb6cdr187,lp729c5eb6cdr148],[2,2479209816,751574794,200,19046724200,14397494538,15200851814,30401699638,53944538880,-1528228172,633928270,1574813622,10525834804,1065413707,-76755873884,4546714744,42616544290]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr142,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr234,lp729c5eb6cdr188,lp729c5eb6cdr156,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr243,lp729c5eb6cdr111,lp729c5eb6cdr235,lp729c5eb6cdr236,lp729c5eb6cdr185],[2,2479209816,31907740972,200,21308272145,25854980904,66910805642,3990,53944538880,-1528228172,633928270,1574813622,10525834804,2261547945,9847892038,1065413707,91156160178]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr89,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr188,lp729c5eb6cdr156,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr243,lp729c5eb6cdr111,lp729c5eb6cdr237,lp729c5eb6cdr238],[6,7437629448,82978372178,262636280808,600,63924816435,442636262808,162798051242,456431754486,332299809760,-4584684516,1901784810,4724440866,63539915622,6784643835,63924810450,6392482242]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr27,lp729c5eb6cdr151,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr207,lp729c5eb6cdr157,lp729c5eb6cdr158,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr245],[30,37188147240,215962418070,462703134294,75569605734,145765651902,145765651902,3000,31962411210,285700863000,311563742826,316937302392,-392506908126,-424230146612,7641140860,9508924050,23622204330,74807359941]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr220,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr157,lp729c5eb6cdr158,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr246,lp729c5eb6cdr84],[21,178166073476,432947754954,2100,22373687847,199990604100,49624109175,165699274740,26992380827,-84722132259,116075165565,-24865219078,5348798602,6656246835,16535543031,1347173793,26031703068]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr38,lp729c5eb6cdr100,lp729c5eb6cdr83,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr89,lp729c5eb6cdr191,lp729c5eb6cdr143,lp729c5eb6cdr220,lp729c5eb6cdr221,lp729c5eb6cdr157,lp729c5eb6cdr158,lp729c5eb6cdr105,lp729c5eb6cdr214,lp729c5eb6cdr247],[12,14875258896,579020642652,119574129120,1200,30526020279,12784964484,83754324921,29396871966,104707234206,5537302494,171335592840,122164257880,3056456344,3803569620,9448881732,24800115372]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr141,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr38,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr177,lp729c5eb6cdr89,lp729c5eb6cdr191,lp729c5eb6cdr207,lp729c5eb6cdr221,lp729c5eb6cdr159,lp729c5eb6cdr160,lp729c5eb6cdr105,lp729c5eb6cdr214],[12,14875258896,86769874026,248324778674,116565775130,1200,12400057686,102820441497,384906798,11459903703,77593152778,-77208245980,99743146588,3990111416,9169369032,3803569620,9448881732]⟩]
private theorem lp729c5eb6cdk18:FQ.allOk 17 lp729c5eb6cdc18=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc19:List FQ.C:=[⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr86,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr84,lp729c5eb6cdr198,lp729c5eb6cdr248,lp729c5eb6cdr249,lp729c5eb6cdr174],[20,15282281720,143974945380,308468756196,50379737156,2000,21308274140,190467242000,207709161884,211291534928,272631909928,5132090640,97177101268,24792098160,6339282700,65417818021,65417818021,15748136220]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr86,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr201,lp729c5eb6cdr202,lp729c5eb6cdr248,lp729c5eb6cdr250,lp729c5eb6cdr204],[20,15282281720,143974945380,308468756196,50379737156,2000,21308274140,190467242000,207709161884,211291534928,272631909928,5132090640,97177101268,24792098160,6339282700,65417818021,65417818021,15748136220]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr86,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr201,lp729c5eb6cdr171,lp729c5eb6cdr248,lp729c5eb6cdr251,lp729c5eb6cdr204],[20,15282281720,143974945380,308468756196,50379737156,2000,21308274140,190467242000,207709161884,211291534928,272631909928,5132090640,97177101268,24792098160,6339282700,65417818021,65417818021,15748136220]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr73,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr74,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr191,lp729c5eb6cdr165,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr168,lp729c5eb6cdr252,lp729c5eb6cdr169,lp729c5eb6cdr171,lp729c5eb6cdr248,lp729c5eb6cdr172],[6,4584684516,43192483614,121992450945,12633352743,600,6392482242,57140172600,29750517792,19299039747,1539627192,12902842436,49319047232,7437629448,15712154688,1901784810,7437629448,4724440866]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr89,lp729c5eb6cdr90,lp729c5eb6cdr152,lp729c5eb6cdr143,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr253,lp729c5eb6cdr155,lp729c5eb6cdr254,lp729c5eb6cdr255,lp729c5eb6cdr199,lp729c5eb6cdr205,lp729c5eb6cdr256],[6,83398856056,600,6392482242,55647099014,1493073586,124863485698,4584684516,43192483614,1539627192,2986003172,7437629448,19738956684,4724440866,1901784810,59712463591,42825952411,5705354430]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr74,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr89,lp729c5eb6cdr165,lp729c5eb6cdr152,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr168,lp729c5eb6cdr155,lp729c5eb6cdr254,lp729c5eb6cdr255,lp729c5eb6cdr199,lp729c5eb6cdr257,lp729c5eb6cdr256],[6,43192483614,133948892325,9714535227,600,6392482242,57140172600,6784643835,4584684516,1539627192,2986003172,84027984656,19738956684,4724440866,1901784810,9448881732,7437629448,5705354430]⟩]
private theorem lp729c5eb6cdk19:FQ.allOk 18 lp729c5eb6cdc19=true:=by decide +kernel
@[reducible] private noncomputable def lp729c5eb6cdc20:List FQ.C:=[⟨[lp729c5eb6cdr140,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr84,lp729c5eb6cdr252,lp729c5eb6cdr155,lp729c5eb6cdr258,lp729c5eb6cdr259,lp729c5eb6cdr248,lp729c5eb6cdr260],[20,143974945380,308468756196,50379737156,2000,21308274140,190467242000,207709161884,211291534928,15282281720,5132090640,97177101268,9888400679,14903697481,287914191648,15748136220,6339282700,46399969921,19017848100]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr74,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr168,lp729c5eb6cdr252,lp729c5eb6cdr155,lp729c5eb6cdr258,lp729c5eb6cdr259,lp729c5eb6cdr248,lp729c5eb6cdr261],[3,21596241807,46042627452,811960083,300,3196241121,28570086300,37394250645,33773022360,2292342258,769813596,12750675706,2612132908,3718814724,43642500702,2362220433,950892405,8443255590,2852677215]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr142,lp729c5eb6cdr15,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr143,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr252,lp729c5eb6cdr155,lp729c5eb6cdr262,lp729c5eb6cdr255,lp729c5eb6cdr261,lp729c5eb6cdr263,lp729c5eb6cdr248],[6,2195636170,120642449234,600,6392482242,57140172600,29866173666,52571935512,4584684516,45388119784,1539627192,20509981676,7437629448,72310892196,4724440866,1901784810,21607871761,12158990029,13142983878]⟩,⟨[lp729c5eb6cdr140,lp729c5eb6cdr99,lp729c5eb6cdr15,lp729c5eb6cdr176,lp729c5eb6cdr83,lp729c5eb6cdr76,lp729c5eb6cdr77,lp729c5eb6cdr78,lp729c5eb6cdr191,lp729c5eb6cdr152,lp729c5eb6cdr166,lp729c5eb6cdr167,lp729c5eb6cdr168,lp729c5eb6cdr252,lp729c5eb6cdr155,lp729c5eb6cdr262,lp729c5eb6cdr255,lp729c5eb6cdr261,lp729c5eb6cdr248],[3,21596241807,49786154754,1623920166,300,3196241121,28570086300,10061326335,24662047590,2292342258,769813596,10254990838,12158990029,3718814724,36155446098,2362220433,950892405,4724440866,6571491939]⟩]
private theorem lp729c5eb6cdk20:FQ.allOk 19 lp729c5eb6cdc20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG12863x149:MixRules62 .psi 128 ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp729c5eb6cdk8 0 ζ h.q.hc h.q.hi h.q.hr h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp729c5eb6cdk8 1 ζ h.q.hc h.q.hi h.q.hr h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 lp729c5eb6cdk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d3x0)
      ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.floor ut erz z0x0 z0x1 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x1 d2x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d3x0)
      ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ez ezr erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr hz.hw z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr hz.hw z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x1 d2x2 d2x3
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d3x0)
      ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d3x0)
      ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d2x0 d4x0)
       ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d4x0
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 lp729c5eb6cdk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.pay.floor av ezr erz z0x0 z0x1 d0x1 d0x2 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut av erz az z0x0 z0x1 d0x1 d0x2 d1x0
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp729c5eb6cdk6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp729c5eb6cdk0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d0x0 d0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp729c5eb6cdk0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d1x0 d1x1 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d3x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp729c5eb6cdk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1 d3x0
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp729c5eb6cdk6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp729c5eb6cdk0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d0x0 d0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp729c5eb6cdk0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d1x0 d1x1 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp729c5eb6cdk8 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp729c5eb6cdk8 3 ζ h.q.hc h.q.hL h.q.hi h.pay.pos h.pay.pole.1 ut uv ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp729c5eb6cdk8 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv ez kz kwz z0x1 d0x0 d0x1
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
    ·rcases step53 p (5069) with d2x0|d2x0
     ·rcases step53 w (-1286) with d3x0|d3x0
      ·exact False.elim (FQ.f7 lp729c5eb6cdk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d2x0 d3x0)
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz h.pay.pole.1 h.pay.floor un uk cm ie z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 1 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz h.pay.pole.1 h.pay.floor ut uk cm hg ie z0x1 d0x0 d1x1 d4x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 w (-1286) with d5x0|d5x0
        ·rcases step53 p (5073) with d6x0|d6x0
         ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
          ·rcases splitMultiple53 hb0 (by decide) (-49) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor ie z0x1 d1x1 d3x0 d4x0 d6x0 d8x0
           ·exact False.elim (FQ.f8 lp729c5eb6cdk6 3 h.q.hv.1 h.q.hv.2 lf d3x0 d5x0 d6x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor hg ie z0x1 d0x0 d1x1 d3x0 d5x0 d7x2
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor ie lf z0x1 d1x1 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz h.pay.pole.1 hg ie lf z0x1 d0x0 d1x1 d3x0 d5x0 d7x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 5 ζ h.q.hc h.q.hL h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor ie z0x1 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 6 ζ h.q.hc h.q.hL h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor hg ie z0x1 d0x0 d1x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 7 ζ h.q.hc h.q.hL h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uk hg ie lf z0x1 d0x0 d1x1 d3x0 d6x0 d6x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 8 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor ie lf z0x1 d0x0 d1x1 d3x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 9 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor ie lf z0x1 d0x0 d1x1 d3x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 10 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.cz h.pay.pole.1 h.pay.floor ie lf z0x1 d0x0 d1x1 d3x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 11 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um uk cm hg ie lf z0x1 d0x0 d1x1 d3x1 d3x2
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 11 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp729c5eb6cdk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 12 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 13 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 14 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 13 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp729c5eb6cdk0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk15 15 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp729c5eb6cdk2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk13 15 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm ie gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp729c5eb6cdk2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp729c5eb6cdk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 1 ζ h.q.hL h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 2 ζ h.q.hL h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 3 ζ h.q.hL h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp729c5eb6cdk19 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 4 ζ h.q.hc h.q.hi h.q.hv.2 h.cz h.pay.pos ut uv hg ie hk hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp729c5eb6cdk1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp729c5eb6cdk19 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 5 ζ h.q.hc h.q.hi h.q.hv.2 h.cz h.pay.pos ut uv hg ie hk hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp729c5eb6cdk1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp729c5eb6cdk19 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 6 ζ h.q.hc h.q.hi h.q.hv.2 h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp729c5eb6cdk1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp729c5eb6cdk19 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.cz h.pay.pos h.pay.pole.1 av ur hk hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk14 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut ur hk hs rv g0x0 wax0 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp729c5eb6cdk20 0 ζ h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av cm hk hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp729c5eb6cdk20 1 ζ h.q.he.1 h.q.hi h.q.hr h.cz h.pay.pos h.pay.pole.1 un av cm hk hs rv lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp729c5eb6cdk20 2 ζ h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 un av cm ie hk hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp729c5eb6cdk19 4 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hk hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp729c5eb6cdk20 3 ζ h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av cm hk hs rv lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp729c5eb6cdk19 5 ζ h.q.he.1 h.q.hi h.q.hr h.cz h.pay.pos ut ur cm hk hs rv g0x0 y2 y d0x0 d1x0 d2x0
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
   ·exact False.elim (FQ.f8 lp729c5eb6cdk6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp729c5eb6cdk6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 7 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
     ·rcases step53 k (69) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp729c5eb6cdk6 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp729c5eb6cdk7 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp729c5eb6cdk14 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x1
       ·exact False.elim (FQ.f9 lp729c5eb6cdk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d3x2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 d0x2 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk16 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp729c5eb6cdk0 1 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (373) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
        ·exact False.elim (FQ.f5 lp729c5eb6cdk3 0 h.q.ha hg high.eq d0x1 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 4 ζ h.q.hc h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d3x0 d4x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 k (106) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 5 ζ h.q.hc h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 6 ζ h.q.hc h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 7 ζ h.q.hc h.q.he.2 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d4x0 d4x1 d4x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 8 ζ h.q.hc h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x2
     ·exact False.elim (FQ.f6 lp729c5eb6cdk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax0 y7 d0x0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 11 ζ h.q.hc h.q.hL h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 12 ζ h.q.hc h.q.hL h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp729c5eb6cdk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp729c5eb6cdk0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk17 15 ζ h.q.hc h.q.hL h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 0 ζ h.q.hc h.q.hL h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp729c5eb6cdk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 4 ζ h.q.hL h.q.he.2 h.q.hv.1 h.cz h.pay.floor un av ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp729c5eb6cdk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0)
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact False.elim (FQ.f5 lp729c5eb6cdk3 1 h.q.ha high.eq g0x0 d1x1 d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 5 ζ h.q.hL h.q.hi h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 6 ζ h.q.hL h.q.hv.2 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x3 d4x0 d4x1 d4x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 7 ζ h.q.hL h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lp729c5eb6cdk4 0 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 8 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 8 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 10 ζ h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 11 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp729c5eb6cdk18 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x149

section ProofsLocalPay72PriceProofG12863x355
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpf655a5296ar0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpf655a5296ar1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpf655a5296ar2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lpf655a5296ar3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lpf655a5296ar4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpf655a5296ar5:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lpf655a5296ar6:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lpf655a5296ar7:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lpf655a5296ar8:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpf655a5296ar9:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def lpf655a5296ar10:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar11:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def lpf655a5296ar12:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpf655a5296ar13:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpf655a5296ar14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpf655a5296ar15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpf655a5296ar16:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpf655a5296ar17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def lpf655a5296ar18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar19:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpf655a5296ar20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpf655a5296ar21:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 128))
private noncomputable def lpf655a5296ar22:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lpf655a5296ar23:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 15))
private noncomputable def lpf655a5296ar24:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def lpf655a5296ar25:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lpf655a5296ar26:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpf655a5296ar27:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lpf655a5296ar28:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 16))
private noncomputable def lpf655a5296ar29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar30:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def lpf655a5296ar31:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpf655a5296ar32:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def lpf655a5296ar33:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def lpf655a5296ar34:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpf655a5296ar35:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpf655a5296ar36:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpf655a5296ar37:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lpf655a5296ar38:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lpf655a5296ar39:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpf655a5296ar40:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpf655a5296ar41:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpf655a5296ar42:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpf655a5296ar43:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpf655a5296ar44:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lpf655a5296ar45:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lpf655a5296ar46:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lpf655a5296ar47:FQ.R:=.le (.v 6) (.k 5069)
private noncomputable def lpf655a5296ar48:FQ.R:=.le (.v 4) (.neg (.k 1286))
private noncomputable def lpf655a5296ar49:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpf655a5296ar50:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpf655a5296ar51:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf655a5296ar52:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpf655a5296ar53:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpf655a5296ar54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def lpf655a5296ar55:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpf655a5296ar56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar57:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpf655a5296ar58:FQ.R:=.le (.mul (2) (.v 2)) (.v 3)
private noncomputable def lpf655a5296ar59:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 1)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 3))) (.mul (4) (.v 2))))
private noncomputable def lpf655a5296ar60:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpf655a5296ar61:FQ.R:=.le (.v 5) (.neg (.k 1286))
private noncomputable def lpf655a5296ar62:FQ.R:=.le (.v 7) (.k 5073)
private noncomputable def lpf655a5296ar63:FQ.R:=.le (.mul (128) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 4) (.v 6)) (.v 5)))
private noncomputable def lpf655a5296ar64:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf655a5296ar65:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lpf655a5296ar66:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpf655a5296ar67:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpf655a5296ar68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lpf655a5296ar69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lpf655a5296ar70:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (3190796784) (.v 3))) (.mul (19386661036) (.sub (.v 4) (.v 5)))) (.mul (-22577441820) (.v 6))) (.mul (3190788784) (.sub (.v 7) (.v 5)))) (.mul (5398527700) (.v 8))) (.mul (1128872591) (.v 9))) (.mul (2031975764) (.v 10))) (.mul (3085961213) (.v 11))) (.mul (1258625361) (.v 12))) (.mul (1000345077) (.v 13))) (.mul (176795138) (.v 14))) (.mul (514326852) (.v 15))) (.k 0)
private noncomputable def lpf655a5296ar71:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpf655a5296ar72:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf655a5296ar73:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpf655a5296ar74:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpf655a5296ar75:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpf655a5296ar76:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpf655a5296ar77:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpf655a5296ar78:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpf655a5296ar79:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpf655a5296ar80:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpf655a5296ar81:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpf655a5296ar82:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpf655a5296ar83:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpf655a5296ar84:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpf655a5296ar85:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lpf655a5296ar86:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar87:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lpf655a5296ar88:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpf655a5296ar89:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpf655a5296ar90:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lpf655a5296ar91:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lpf655a5296ar92:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar93:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpf655a5296ar94:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf655a5296ar95:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpf655a5296ar96:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lpf655a5296ar97:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpf655a5296ar98:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpf655a5296ar99:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf655a5296ar100:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpf655a5296ar101:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpf655a5296ar102:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpf655a5296ar103:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpf655a5296ar104:FQ.R:=.le (.mul (2) (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf655a5296ar105:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpf655a5296ar106:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpf655a5296ar107:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpf655a5296ar108:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpf655a5296ar109:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpf655a5296ar110:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lpf655a5296ar111:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpf655a5296ar112:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpf655a5296ar113:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def lpf655a5296ar114:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpf655a5296ar115:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpf655a5296ar116:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpf655a5296ar117:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def lpf655a5296ar118:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def lpf655a5296ar119:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpf655a5296ar120:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lpf655a5296ar121:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpf655a5296ar122:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpf655a5296ar123:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lpf655a5296ar124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpf655a5296ar125:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpf655a5296ar126:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpf655a5296ar127:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpf655a5296ar128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpf655a5296ar129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpf655a5296ar130:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpf655a5296ar131:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpf655a5296ar132:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpf655a5296ar133:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpf655a5296ar134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpf655a5296ar135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpf655a5296ar136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpf655a5296ar137:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpf655a5296ar138:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpf655a5296ar139:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpf655a5296ar140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpf655a5296ar141:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpf655a5296ar142:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpf655a5296ar143:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpf655a5296ar144:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpf655a5296ar145:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lpf655a5296ar146:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpf655a5296ar147:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpf655a5296ar148:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar149:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def lpf655a5296ar150:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf655a5296ar151:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def lpf655a5296ar152:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpf655a5296ar153:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpf655a5296ar154:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpf655a5296ar155:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (3190796784) (.v 3))) (.mul (19386661036) (.sub (.v 4) (.v 5)))) (.mul (-22577441820) (.v 6))) (.mul (3190788784) (.sub (.v 7) (.v 5)))) (.mul (5398527700) (.v 8))) (.mul (5000) (.v 6))) (.mul (1128872591) (.v 9))) (.mul (2031975764) (.v 10))) (.mul (-17341589694) (.v 11))) (.mul (3085961213) (.v 12))) (.mul (1258625361) (.v 13))) (.mul (1000345077) (.v 14))) (.mul (176795138) (.v 15))) (.mul (514326852) (.v 16))) (.k 0)
private noncomputable def lpf655a5296ar156:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lpf655a5296ar157:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpf655a5296ar158:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpf655a5296ar159:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpf655a5296ar160:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lpf655a5296ar161:FQ.R:=.le (.v 7) (.neg (.k 1286))
private noncomputable def lpf655a5296ar162:FQ.R:=.le (.mul (128) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf655a5296ar163:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lpf655a5296ar164:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar165:FQ.R:=.le (.mul (-6) (.k 128)) (.v 16)
private noncomputable def lpf655a5296ar166:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lpf655a5296ar167:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpf655a5296ar168:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lpf655a5296ar169:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpf655a5296ar170:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lpf655a5296ar171:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lpf655a5296ar172:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf655a5296ar173:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lpf655a5296ar174:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpf655a5296ar175:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpf655a5296ar176:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpf655a5296ar177:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lpf655a5296ar178:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lpf655a5296ar179:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lpf655a5296ar180:FQ.R:=.le (.mul (9) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar181:FQ.R:=.le (.mul (15) (.k 128)) (.v 16)
private noncomputable def lpf655a5296ar182:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpf655a5296ar183:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf655a5296ar184:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lpf655a5296ar185:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lpf655a5296ar186:FQ.R:=.le (.add (.neg (.k 1286)) (.k 1)) (.v 7)
private noncomputable def lpf655a5296ar187:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 49)))
private noncomputable def lpf655a5296ar188:FQ.R:=.le (.v 9) (.k 5073)
private noncomputable def lpf655a5296ar189:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar190:FQ.R:=.le (.add (.k 5069) (.k 1)) (.v 9)
private noncomputable def lpf655a5296ar191:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lpf655a5296ar192:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lpf655a5296ar193:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpf655a5296ar194:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lpf655a5296ar195:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpf655a5296ar196:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpf655a5296ar197:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lpf655a5296ar198:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def lpf655a5296ar199:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpf655a5296ar200:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpf655a5296ar201:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf655a5296ar202:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf655a5296ar203:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lpf655a5296ar204:FQ.R:=.le (.mul (-5) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar205:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lpf655a5296ar206:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lpf655a5296ar207:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def lpf655a5296ar208:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lpf655a5296ar209:FQ.R:=.le (.mul (2) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar210:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar211:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def lpf655a5296ar212:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lpf655a5296ar213:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lpf655a5296ar214:FQ.R:=.le (.mul (3) (.k 128)) (.v 16)
private noncomputable def lpf655a5296ar215:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lpf655a5296ar216:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpf655a5296ar217:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lpf655a5296ar218:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar219:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lpf655a5296ar220:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lpf655a5296ar221:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lpf655a5296ar223:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar224:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lpf655a5296ar225:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpf655a5296ar226:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lpf655a5296ar227:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpf655a5296ar228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lpf655a5296ar229:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lpf655a5296ar230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lpf655a5296ar231:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lpf655a5296ar232:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lpf655a5296ar233:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def lpf655a5296ar234:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def lpf655a5296ar235:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpf655a5296ar236:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpf655a5296ar237:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpf655a5296ar238:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lpf655a5296ar239:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpf655a5296ar240:FQ.R:=.le (.mul (-8) (.k 128)) (.v 15)
private noncomputable def lpf655a5296ar241:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf655a5296ar242:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def lpf655a5296ar243:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lpf655a5296ar244:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def lpf655a5296ar245:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def lpf655a5296ar246:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def lpf655a5296ar247:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpf655a5296ar248:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def lpf655a5296ar249:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lpf655a5296ar250:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lpf655a5296ar251:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lpf655a5296ar252:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lpf655a5296ar253:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lpf655a5296ar254:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lpf655a5296ar255:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpf655a5296ar256:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lpf655a5296ar257:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lpf655a5296ar258:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lpf655a5296ar259:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def lpf655a5296ar260:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
private noncomputable def lpf655a5296ar261:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpf655a5296ar262:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lpf655a5296ar263:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lpf655a5296ar264:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lpf655a5296ar265:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lpf655a5296ar266:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lpf655a5296ar267:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lpf655a5296ar268:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def lpf655a5296ac0:List FQ.C:=[⟨[lpf655a5296ar0,lpf655a5296ar1],[1,1]⟩,⟨[lpf655a5296ar1,lpf655a5296ar0],[1,1]⟩,⟨[lpf655a5296ar2,lpf655a5296ar3],[1,1]⟩]
private theorem lpf655a5296ak0:FQ.allOk 1 lpf655a5296ac0=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac1:List FQ.C:=[⟨[lpf655a5296ar4,lpf655a5296ar5,lpf655a5296ar6],[2,1,1]⟩,⟨[lpf655a5296ar7,lpf655a5296ar8,lpf655a5296ar9],[4,1,1]⟩,⟨[lpf655a5296ar7,lpf655a5296ar8,lpf655a5296ar10],[4,1,1]⟩,⟨[lpf655a5296ar7,lpf655a5296ar8,lpf655a5296ar11],[4,1,1]⟩,⟨[lpf655a5296ar4,lpf655a5296ar12,lpf655a5296ar13],[1,1,1]⟩]
private theorem lpf655a5296ak1:FQ.allOk 2 lpf655a5296ac1=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac2:List FQ.C:=[⟨[lpf655a5296ar14,lpf655a5296ar15],[1,1]⟩,⟨[lpf655a5296ar16,lpf655a5296ar17],[1,1]⟩,⟨[lpf655a5296ar18,lpf655a5296ar19],[1,1]⟩,⟨[lpf655a5296ar19,lpf655a5296ar18],[1,1]⟩]
private theorem lpf655a5296ak2:FQ.allOk 3 lpf655a5296ac2=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac3:List FQ.C:=[⟨[lpf655a5296ar4,lpf655a5296ar20,lpf655a5296ar21,lpf655a5296ar22,lpf655a5296ar23],[4,4,1,4,4]⟩,⟨[lpf655a5296ar24,lpf655a5296ar25,lpf655a5296ar26,lpf655a5296ar27,lpf655a5296ar28],[1,4,-4,4,4]⟩,⟨[lpf655a5296ar7,lpf655a5296ar29,lpf655a5296ar30,lpf655a5296ar31,lpf655a5296ar32,lpf655a5296ar33],[12,1,6,-6,2,10]⟩]
private theorem lpf655a5296ak3:FQ.allOk 5 lpf655a5296ac3=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac4:List FQ.C:=[⟨[lpf655a5296ar34,lpf655a5296ar35,lpf655a5296ar36,lpf655a5296ar37,lpf655a5296ar38],[4,4,4,1,4]⟩,⟨[lpf655a5296ar4,lpf655a5296ar20,lpf655a5296ar39,lpf655a5296ar40,lpf655a5296ar31,lpf655a5296ar41],[2,1,1,1,-3,1]⟩]
private theorem lpf655a5296ak4:FQ.allOk 6 lpf655a5296ac4=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac5:List FQ.C:=[⟨[lpf655a5296ar34,lpf655a5296ar42,lpf655a5296ar43,lpf655a5296ar44,lpf655a5296ar45,lpf655a5296ar46,lpf655a5296ar47,lpf655a5296ar48],[39,38,1,8,1,1,1,4]⟩]
private theorem lpf655a5296ak5:FQ.allOk 7 lpf655a5296ac5=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac6:List FQ.C:=[⟨[lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar49,lpf655a5296ar50,lpf655a5296ar51,lpf655a5296ar52,lpf655a5296ar53,lpf655a5296ar54,lpf655a5296ar55],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar49,lpf655a5296ar50,lpf655a5296ar51,lpf655a5296ar52,lpf655a5296ar53,lpf655a5296ar56,lpf655a5296ar55],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar49,lpf655a5296ar50,lpf655a5296ar51,lpf655a5296ar52,lpf655a5296ar53,lpf655a5296ar57,lpf655a5296ar55],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpf655a5296ar34,lpf655a5296ar42,lpf655a5296ar58,lpf655a5296ar59,lpf655a5296ar60,lpf655a5296ar61,lpf655a5296ar62,lpf655a5296ar63],[155,155,6,1,30,60,3,10]⟩,⟨[lpf655a5296ar34,lpf655a5296ar42,lpf655a5296ar43,lpf655a5296ar50,lpf655a5296ar64,lpf655a5296ar65,lpf655a5296ar66,lpf655a5296ar67,lpf655a5296ar68],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpf655a5296ar34,lpf655a5296ar42,lpf655a5296ar43,lpf655a5296ar50,lpf655a5296ar64,lpf655a5296ar65,lpf655a5296ar66,lpf655a5296ar67,lpf655a5296ar69],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpf655a5296ak6:FQ.allOk 8 lpf655a5296ac6=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac7:List FQ.C:=[⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar77,lpf655a5296ar78,lpf655a5296ar79,lpf655a5296ar80,lpf655a5296ar81,lpf655a5296ar82,lpf655a5296ar83,lpf655a5296ar84],[3,16195583100,67267607040,8000,8000,9257883639,3386617773,6095927292,44999955500,22732345960,44999979500,32000,-9572342352,3775876083,3001035231,530385414,1542980556]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar77,lpf655a5296ar78,lpf655a5296ar79,lpf655a5296ar80,lpf655a5296ar81,lpf655a5296ar82,lpf655a5296ar83,lpf655a5296ar85,lpf655a5296ar86],[3,16195583100,67267607040,8000,8000,3386617773,6095927292,44999955500,22732345960,44999979500,32000,-9572342352,3775876083,3001035231,530385414,9257883639,1542980556]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar88,lpf655a5296ar79,lpf655a5296ar89,lpf655a5296ar90,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar94,lpf655a5296ar95],[3,16195583100,3775876083,89999953000,8000,8000,9257883639,3386617773,33866174730,32000,530385414,-3984241830,3001035231,1542980556,27770247438,67732325460,89999959000]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar34,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar96,lpf655a5296ar89,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar97,lpf655a5296ar98,lpf655a5296ar99,lpf655a5296ar100,lpf655a5296ar101],[1,5398527700,1258625361,30000003000,3085961213,1128872591,2031975764,4316279845,176795138,1000345077,514326852,33866178730,29999997000,11288728910,22577449820,22577441820]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar34,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar88,lpf655a5296ar79,lpf655a5296ar89,lpf655a5296ar90,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar102,lpf655a5296ar94,lpf655a5296ar95],[1,5398527700,1258625361,29999987000,3085961213,1128872591,11288724910,16000,176795138,-1328080610,1000345077,514326852,9256749146,8000,22577441820,29999997000]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar103,lpf655a5296ar34,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar89,lpf655a5296ar90,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar102,lpf655a5296ar98,lpf655a5296ar100,lpf655a5296ar104],[1,5398527700,1258625361,16000,30000003000,3085961213,1128872591,2031975764,176795138,-1328084610,1000345077,514326852,8000,29999997000,22577449820,22577457820]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar79,lpf655a5296ar89,lpf655a5296ar90,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar105,lpf655a5296ar95,lpf655a5296ar100,lpf655a5296ar94],[3,16195583100,3775876083,89999953000,8000,8000,9257883639,3386617773,32000,530385414,-3984241830,3001035231,1542980556,6095927292,89999959000,67732349460,67732325460]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar107,lpf655a5296ar96,lpf655a5296ar89,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar95,lpf655a5296ar108,lpf655a5296ar97,lpf655a5296ar109],[1,5398527700,1258625361,22577441820,7422545180,3085961213,1128872591,22577457820,4316279845,176795138,1000345077,514326852,29999997000,4063959528,22577449820,2031975764]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar74,lpf655a5296ar88,lpf655a5296ar111,lpf655a5296ar107,lpf655a5296ar112,lpf655a5296ar79,lpf655a5296ar96,lpf655a5296ar89,lpf655a5296ar85,lpf655a5296ar86],[1,5398527700,1258625361,1000345077,11090935112,18909051888,1128872591,2031975764,18513490292,8000,11486506708,22577449820,4316279845,176795138,3085961213,514326852]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar88,lpf655a5296ar111,lpf655a5296ar107,lpf655a5296ar112,lpf655a5296ar79,lpf655a5296ar89,lpf655a5296ar113,lpf655a5296ar114],[1,5398527700,1258625361,1000345077,11090935112,18909051888,3085961213,1128872591,2031975764,18513490292,8000,11486506708,22577449820,176795138,4316279845,514326852]⟩]
private theorem lpf655a5296ak7:FQ.allOk 16 lpf655a5296ac7=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac8:List FQ.C:=[⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar92,lpf655a5296ar119,lpf655a5296ar120],[3,16195583100,3775876083,3001035231,43516785018,37562641783,9257883639,50799290595,6095924292,3000,28221790775,33866171730,-30614918363,530385414,1542980556,1128872591,67732379460]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar123,lpf655a5296ar124,lpf655a5296ar125],[2,10797055400,2517250722,2000690154,18231740133,32907075816,37562613783,6171922426,22577449820,57742260818,-12884124302,353590276,18513498292,1028653704,4995055321,1128872591,21278836552]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar126,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar127],[18,97173498600,22655256498,18006211386,711189972330,667495162868,191509540968,55547301834,101598521190,2000,203197048380,609591307140,-115957112718,3182312484,166621484628,9257883336,10159852319]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar78,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar92,lpf655a5296ar128,lpf655a5296ar129],[4,21594110800,5034501444,4001380308,27432479538,19980205284,17722472102,12343844852,45154919640,8127903056,9709983436,50009891358,-25768248604,707180552,2057307408,1128873391,1128871791]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar123,lpf655a5296ar130],[2,10797055400,2517250722,2000690154,45154939640,29011230012,21278836552,5644358955,6171922426,22577449820,33866193730,-12884124302,353590276,18513498292,1028653704,16933088865,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar131],[12,64782332400,15103504332,12004140924,90310023280,38602669152,127673019312,135464686920,37031534556,45154903640,135464698920,135464806920,-77304745812,2121541656,111080989752,6171922224,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar132],[24,129564664800,30207008664,24008281848,270929853840,257824952864,255346038624,270929373840,74063069112,45154903640,270929397840,361239421120,-154609491624,4243083312,222161979504,12343844448,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar133,lpf655a5296ar134,lpf655a5296ar125],[40,215941108000,50345014440,40013803080,956040432275,358438197060,851153382080,123438448520,451548996400,955043003520,-257682486040,7071805520,370269965840,20573074080,4995055321,17582396499,325675624620]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar133,lpf655a5296ar127],[2,10797055400,2517250722,2000690154,100299939422,74166117652,6171922426,11288727910,22577449820,21278834552,67732363460,-12884124302,353590276,18513498292,1028653704,100,1128872491]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar129],[2,10797055400,2517250722,2000690154,32567598462,6433778192,22577447820,6171922426,11288725910,22577449820,21278836552,22577467820,-12884124302,353590276,18513498292,1028653704,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar133,lpf655a5296ar130],[4,21594110800,5034501444,4001380308,21788108583,19980221284,62877399742,12343844852,40299951922,4854947718,45154935640,-25768248604,707180552,32172048866,2057307408,1128872591,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar131],[12,64782332400,15103504332,12004140924,217983042592,38602669152,135464686920,37031534556,45154903640,135464698920,127673019312,135464806920,-77304745812,2121541656,111080989752,6171922224,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar132],[24,129564664800,30207008664,24008281848,526275892464,257824952864,270929373840,74063069112,45154903640,270929397840,255346038624,361239421120,-154609491624,4243083312,222161979504,12343844448,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar135,lpf655a5296ar136,lpf655a5296ar125],[40,215941108000,50345014440,40013803080,374225821800,854548515620,123438448520,103296199960,348252796440,251747143560,-257682486040,7071805520,22017169400,20573074080,4995055321,17582396499,325675624620]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar135,lpf655a5296ar127],[2,10797055400,2517250722,2000690154,100299941922,74166117652,6171922426,11288727910,22577449820,21278834552,67732363460,-12884124302,353590276,18513498292,1028653704,100,1128872491]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar129],[2,10797055400,2517250722,2000690154,11288761910,6433778192,21278836552,22577447820,6171922426,11288725910,22577449820,22577467820,-12884124302,353590276,18513498292,1028653704,1128872591]⟩]
private theorem lpf655a5296ak8:FQ.allOk 17 lpf655a5296ac8=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac9:List FQ.C:=[⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar133,lpf655a5296ar137],[4,21594110800,5034501444,4001380308,21788108583,19980221284,62877399742,12343844852,40299951922,4854947718,45154935640,-25768248604,707180552,32172048866,2057307408,1128872591,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar92,lpf655a5296ar133,lpf655a5296ar138,lpf655a5296ar125],[260,1403617202000,327242593860,260089720020,1752639325780,5027093456560,802349915380,208536328880,319777369760,2615291106840,1284708503160,-1674936159260,45966735880,133724981520,41259057836,17582396499,1941067595040]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar133,lpf655a5296ar139,lpf655a5296ar125],[560,3023175512000,704830202160,560193243120,3315068177860,11260383358720,1728138279280,1446146799440,4875539150160,3524460009840,-3607554804560,99005277280,308240371600,288023037120,105095567492,17582396499,3856162884720]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar139,lpf655a5296ar127],[6,32391166200,7551752166,6002070462,300899831766,222498372956,18515767278,33866173730,67732349460,63836509656,203197094380,-38652372906,1060770828,55540494876,3085961112,50,3386617173]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar123,lpf655a5296ar140],[2,10797055400,2517250722,2000690154,29011230012,15634509597,5644358955,6171922426,22577449820,5644326955,33866193730,-12884124302,353590276,18513498292,1028653704,16933088865,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar134,lpf655a5296ar125],[80,431882216000,100690028880,80027606160,2336660566835,1016579713380,1702306764160,246876897040,903097992800,2109888219880,-515364972080,14143611040,740539931680,41146148160,4995055321,40159848319,801202908870]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar142,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar127],[2,10797055400,2517250722,2000690154,63216875096,6171922426,11288739910,22577449820,21278834552,30649303634,37083043826,-12884124302,353590276,18513498292,1028653704,200,1128872391]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar130],[2,10797055400,2517250722,2000690154,46421943897,19774999722,22577447820,6171922426,22577449820,18200093122,30787450300,-12884124302,353590276,18513498292,1028653704,307874343,820998248]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar136,lpf655a5296ar125],[80,431882216000,100690028880,80027606160,623575260575,1808998137660,246876897040,206592399920,696505592880,503494287120,-515364972080,14143611040,44034338800,41146148160,4995055321,40159848319,801202908870]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar128,lpf655a5296ar129],[50,269926385000,62931268050,50017253850,217881265830,499802022840,596605086460,154298060650,314387038710,564436245500,500098913580,-322103107550,8839756900,462837457300,25716342600,1608444548,26613370227]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar130],[2,10797055400,2517250722,2000690154,28221850775,19774999722,18200093122,22577447820,6171922426,22577449820,30787450300,-12884124302,353590276,18513498292,1028653704,307874343,820998248]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar137],[2,10797055400,2517250722,2000690154,28221850775,19774999722,18200093122,22577447820,6171922426,22577449820,30787450300,-12884124302,353590276,18513498292,1028653704,307874343,820998248]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar138,lpf655a5296ar125],[500,2699263850000,629312680500,500172538500,4449543292980,10302242152400,1542980606500,527982348880,488005533120,5156356921880,2343642328120,-3221031075500,88397569000,257163426000,41259057836,40159848319,4907118559640]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar138,lpf655a5296ar127],[6,32391166200,7551752166,6002070462,300899827766,222498364956,18515767278,33866175730,67732349460,63836509656,203197090380,-38652372906,1060770828,55540494876,3085961112,100,3386617173]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar141,lpf655a5296ar139,lpf655a5296ar125],[1040,5614468808000,1308970375440,1040358880080,8708876112260,22713778823200,3209399661520,2685701198960,9054572707440,6545425732560,-6699744637040,183866943520,572446404400,534899926080,105095567492,40159848319,10014039332120]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar134,lpf655a5296ar125],[60,323911662000,75517521660,60020704620,1646350499555,687508955220,1376631179540,185157672780,677323494600,1532465611700,-386523729060,10607708280,555404948760,30859611120,4995055321,28871122409,638365096560]⟩]
private theorem lpf655a5296ak9:FQ.allOk 17 lpf655a5296ac9=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac10:List FQ.C:=[⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar142,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar127],[2,10797055400,2517250722,2000690154,63216876096,6171922426,11288737910,22577449820,21278836552,30649302634,37083048826,-12884124302,353590276,18513498292,1028653704,200,1128872391]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar92,lpf655a5296ar128,lpf655a5296ar129],[4,21594110800,5034501444,4001380308,47412684822,17722472102,12343844852,45154919640,8127903056,9709983436,19980205284,50009891358,-25768248604,707180552,2057307408,1128873391,1128871791]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar130],[20,107970554000,25172507220,20006901540,511939962135,290112300120,225774478200,61719224260,225774498200,212788365520,338661937300,-128841243020,3535902760,185134982920,10286537040,3386617773,7902108137]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar136,lpf655a5296ar125],[60,323911662000,75517521660,60020704620,436462349675,1431674433060,185157672780,154944299940,522379194660,377620715340,-386523729060,10607708280,33025754100,30859611120,4995055321,28871122409,638365096560]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar142,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar135,lpf655a5296ar127],[2,10797055400,2517250722,2000690154,63216883096,6171922426,11288727910,22577449820,21278834552,30649304634,37083058826,-12884124302,353590276,18513498292,1028653704,100,1128872491]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar130],[20,107970554000,25172507220,20006901540,299151596615,290112300120,212788365520,225774478200,61719224260,225774498200,338661937300,-128841243020,3535902760,185134982920,10286537040,3386617773,7902108137]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar137],[20,107970554000,25172507220,20006901540,299151596615,290112300120,212788365520,225774478200,61719224260,225774498200,338661937300,-128841243020,3535902760,185134982920,10286537040,3386617773,7902108137]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar138,lpf655a5296ar125],[380,2051440526000,478277637180,380131129260,3101091309380,8489848961200,1172665260940,368259338880,403891451440,3885824014360,1814175415640,-2447983617380,67182152440,195444203760,41259057836,28871122409,4042978944880]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar92,lpf655a5296ar143,lpf655a5296ar139,lpf655a5296ar125],[800,4318822160000,1006900288800,800276061600,6011972145060,19088992440800,2468768970400,2065923999200,6965055928800,5034942871200,-5153649720800,141436110400,440343388000,411461481600,105095567492,28871122409,8511534620800]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar144,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar145,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar93,lpf655a5296ar85,lpf655a5296ar86,lpf655a5296ar119],[3,16195583100,3775876083,3001035231,5644410955,128182277343,82717521423,16933085865,33866174730,67732373460,3000,-13681823498,530385414,27770247438,9257883639,1542980556,1128872591]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar144,lpf655a5296ar73,lpf655a5296ar126,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar146,lpf655a5296ar92],[1,5398527700,1258625361,1000345077,27262350000,66151604172,2793714242,1185301195,3160848355,3085961213,620878650,8748755205,37930188260,-7119395906,176795138,507993941,514326852]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar144,lpf655a5296ar126,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar117,lpf655a5296ar118,lpf655a5296ar146,lpf655a5296ar85,lpf655a5296ar86],[1,5398527700,1258625361,1000345077,27262350000,66151604172,2793714242,1185301195,3160848355,620878650,8748755205,37930188260,-7119395906,176795138,507993941,3085961213,514326852]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar126,lpf655a5296ar147,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar146,lpf655a5296ar86],[2,10797055400,2517250722,2000690154,45042154935,119659814924,5587428484,11853147455,6171922426,1241757300,6321696710,8014965345,75860376520,-14238791812,353590276,1015987882,1028653704]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar147,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar145,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar119,lpf655a5296ar146,lpf655a5296ar86],[1,5398527700,1258625361,1000345077,23894541095,68635114772,7760743442,3085961213,5079937410,1128849090,41768366370,564425545,-7947234106,176795138,206959550,507993941,514326852]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar119,lpf655a5296ar120,lpf655a5296ar86],[3,16195583100,3775876083,3001035231,43516785018,37562641783,9257883639,50799290595,6095924292,3000,28221790775,33866171730,-30614918363,530385414,1128872591,67732379460,1542980556]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar119,lpf655a5296ar93,lpf655a5296ar124,lpf655a5296ar86],[6,32391166200,7551752166,6002070462,84665539325,222498400956,63836521656,18515767278,33866165730,67732349460,203197102380,-38652370906,1060770828,400,55540494876,3386617173,3085961112]⟩]
private theorem lpf655a5296ak10:FQ.allOk 17 lpf655a5296ac10=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac11:List FQ.C:=[⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar119,lpf655a5296ar133,lpf655a5296ar86],[1,5398527700,1258625361,1000345077,14505595006,5622212316,3085961213,9407276925,2031975764,15051637880,1254291990,18814543850,-5814911156,176795138,125430199,376290997,514326852]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar93,lpf655a5296ar123,lpf655a5296ar140,lpf655a5296ar86],[2,10797055400,2517250722,2000690154,29011230012,15634509597,5644358955,6171922426,22577449820,5644326955,33866193730,-12884124302,353590276,18513498292,16933088865,1128872591,1028653704]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar119,lpf655a5296ar141,lpf655a5296ar86],[15,80977915500,18879380415,15005176155,115985355900,91859004680,46289418195,220130263245,30479621460,15000,135464588920,169330858650,-79697847400,2651927070,3386616973,3386618973,7714902780]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar148,lpf655a5296ar149,lpf655a5296ar119,lpf655a5296ar143,lpf655a5296ar86],[12,64782332400,15103504332,12004140924,106334760612,88162552627,37031534556,203197162380,24383697168,12000,107242798145,135464686920,-66016023902,2121541656,2257744382,3386618973,6171922224]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar126,lpf655a5296ar147,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar146,lpf655a5296ar86],[2,10797055400,2517250722,2000690154,45042154935,119659814924,5587428484,11853147455,6171922426,1241757300,6321696710,8014965345,75860376520,14238791812,353590276,1015987882,1028653704]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar147,lpf655a5296ar78,lpf655a5296ar122,lpf655a5296ar145,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar119,lpf655a5296ar146,lpf655a5296ar86],[1,5398527700,1258625361,1000345077,23894541095,68635114772,7760743442,3085961213,5079937410,1128849090,41768366370,564425545,7947234106,176795138,206959550,507993941,514326852]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar119,lpf655a5296ar120,lpf655a5296ar86],[3,16195583100,3775876083,3001035231,43516785018,37562641783,9257883639,50799290595,6095924292,3000,28221790775,33866171730,30614918363,530385414,1128872591,67732379460,1542980556]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar103,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar88,lpf655a5296ar122,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar119,lpf655a5296ar93,lpf655a5296ar124,lpf655a5296ar86],[6,32391166200,7551752166,6002070462,84665539325,222498400956,63836521656,18515767278,33866165730,67732349460,203197102380,38652370906,1060770828,400,55540494876,3386617173,3085961112]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar119,lpf655a5296ar133,lpf655a5296ar86],[1,5398527700,1258625361,1000345077,14505595006,5622212316,3085961213,9407276925,2031975764,15051637880,1254291990,18814543850,5814911156,176795138,125430199,376290997,514326852]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar121,lpf655a5296ar73,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar122,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar93,lpf655a5296ar123,lpf655a5296ar140,lpf655a5296ar86],[2,10797055400,2517250722,2000690154,29011230012,15634509597,5644358955,6171922426,22577449820,5644326955,33866193730,12884124302,353590276,18513498292,16933088865,1128872591,1028653704]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar119,lpf655a5296ar141,lpf655a5296ar86],[15,80977915500,18879380415,15005176155,115985355900,91859004680,46289418195,220130263245,30479621460,15000,135464588920,169330858650,79697847400,2651927070,3386616973,3386618973,7714902780]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar110,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar73,lpf655a5296ar116,lpf655a5296ar75,lpf655a5296ar88,lpf655a5296ar112,lpf655a5296ar78,lpf655a5296ar150,lpf655a5296ar151,lpf655a5296ar119,lpf655a5296ar143,lpf655a5296ar86],[12,64782332400,15103504332,12004140924,106334760612,88162552627,37031534556,203197162380,24383697168,12000,107242798145,135464686920,66016023902,2121541656,2257744382,3386618973,6171922224]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar107,lpf655a5296ar96,lpf655a5296ar89,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar95,lpf655a5296ar146,lpf655a5296ar108,lpf655a5296ar152,lpf655a5296ar153],[1,5398527700,1258625361,16933079365,16453525108,3085961213,100,67732357460,4316279845,176795138,1000345077,514326852,29999997000,1128872491,56443632550,5644362455,2483514200]⟩,⟨[lpf655a5296ar70,lpf655a5296ar71,lpf655a5296ar87,lpf655a5296ar103,lpf655a5296ar34,lpf655a5296ar73,lpf655a5296ar74,lpf655a5296ar154,lpf655a5296ar89,lpf655a5296ar90,lpf655a5296ar91,lpf655a5296ar92,lpf655a5296ar95,lpf655a5296ar146,lpf655a5296ar152,lpf655a5296ar94,lpf655a5296ar102],[1,5398527700,1258625361,22859743345,54383712168,3085961213,620878650,17497510410,176795138,-6408024020,1000345077,514326852,29999997000,507993941,2539969705,42897215460,30479644460]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar85,lpf655a5296ar157,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar161,lpf655a5296ar162],[3,16195583100,3775876083,3001035231,67732310460,62707625065,152707616065,9257883639,40639410276,83439977838,1128872591,530385414,61636425168,67732373460,1542980556,67732379460,15272979740]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar111,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar159,lpf655a5296ar83,lpf655a5296ar165],[3,3775876083,67732310460,44535237080,22267609540,8000,8000,9257883639,3386617773,6095927292,67732349460,16195583100,99635528938,-2393093588,530385414,67732357460,3001035231,1542980556]⟩]
private theorem lpf655a5296ak11:FQ.allOk 17 lpf655a5296ac11=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac12:List FQ.C:=[⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar111,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar159,lpf655a5296ar166,lpf655a5296ar167,lpf655a5296ar165],[3,3775876083,3001035231,67732310460,44535237080,22267609540,8000,8000,9257883639,3386617773,6095927292,67732349460,-2393093588,530385414,67732357460,99635528938,-16195583100,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar111,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar159,lpf655a5296ar168,lpf655a5296ar169,lpf655a5296ar165],[3,3775876083,3001035231,67732310460,44535237080,22267609540,8000,8000,9257883639,3386617773,6095927292,67732349460,-2393093588,530385414,67732357460,-94237001238,5398527700,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar111,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar159,lpf655a5296ar170,lpf655a5296ar171,lpf655a5296ar165],[3,3775876083,3001035231,67732310460,44535237080,22267609540,8000,8000,9257883639,3386617773,6095927292,67732349460,-2393093588,530385414,67732357460,83439945838,16195583100,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar111,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar172,lpf655a5296ar173,lpf655a5296ar82,lpf655a5296ar165,lpf655a5296ar159],[3,3001035231,67732310460,44535237080,22267609540,8000,8000,9257883639,3386617773,6095927292,67732349460,16195583100,99635528938,3984249830,530385414,3775876083,1542980556,67732357460]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar34,lpf655a5296ar121,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar175,lpf655a5296ar77,lpf655a5296ar176,lpf655a5296ar177,lpf655a5296ar178,lpf655a5296ar179,lpf655a5296ar180,lpf655a5296ar181,lpf655a5296ar95],[1,5398527700,7422551680,6500,8000,3085961213,1128872591,2031975764,6500,22577436820,-3190788784,17341589694,1258625361,1000345077,176795138,514326852,29999997000]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar182,lpf655a5296ar176,lpf655a5296ar177,lpf655a5296ar178,lpf655a5296ar179,lpf655a5296ar180,lpf655a5296ar181,lpf655a5296ar98,lpf655a5296ar100,lpf655a5296ar183],[3,16195583100,90000032000,8000,8000,9257883639,3386617773,6095927292,47000,-9572374352,52024769082,3775876083,3001035231,530385414,1542980556,89999912000,67732349460,67732357460]⟩]
private theorem lpf655a5296ak12:FQ.allOk 17 lpf655a5296ac12=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac13:List FQ.C:=[⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar163,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar186,lpf655a5296ar187],[4,5034501444,4001380308,85794256916,26413955476,146413943476,4515490364,102547630204,12343844852,4515490364,45154899640,21594110800,707180552,37026996584,23886123988,2057307408,48361713836,11293588383]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar162],[1,1258625361,1000345077,21448564229,6603488869,36603485869,1128872591,13546479092,3085961213,1128872591,11288724910,5398527700,24180856918,176795138,9256749146,18061959456,514326852,199210019]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar160,lpf655a5296ar177,lpf655a5296ar188,lpf655a5296ar187],[1,5398527700,1258625361,1000345077,16933074365,182707593565,212707590565,5644362455,67732357460,3085961213,5644362455,11288724910,176795138,9256749146,514326852,17341589694,4515489864,4316279845]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar157,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar160,lpf655a5296ar177,lpf655a5296ar187],[1,5398527700,1258625361,1000345077,22577436695,20902540105,50902537105,125,22577458820,3085961213,125,13546469842,376290822,176795138,20545473806,514326852,17341589694,553371625]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar157,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar189,lpf655a5296ar167],[2,2517250722,2000690154,43494758515,20776958460,80776952460,1660115125,31873998640,6171922426,1660115125,23772709934,199210019,353590276,24489798862,26561838000,1028653704,-29237552012,-10797055400]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar157,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar168,lpf655a5296ar169],[6,7551752166,6002070462,130484275545,62330875380,242330857380,4980345375,95621995920,18515767278,4980345375,71318129802,597630057,1060770828,73469396586,79685514000,3085961112,-76915600636,10797055400]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar157,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar170,lpf655a5296ar171],[2,2517250722,2000690154,43494758515,20776958460,80776952460,1660115125,31873998640,6171922426,1660115125,23772709934,199210019,353590276,24489798862,26561838000,1028653704,18440496612,10797055400]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar163,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar190,lpf655a5296ar186,lpf655a5296ar95,lpf655a5296ar187],[156,196345556316,156053832012,3492389963200,29690180720,2828046030148,481409949228,29690180720,1761041085960,842170321200,27580041528,1444052866776,931558835532,80234988912,146413943476,2471762613508,4679999532000,440449946937]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar184,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar88,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar190,lpf655a5296ar95,lpf655a5296ar162],[39,49086389079,39013458003,873097490800,7422545180,89070854160,120352487307,7422545180,440260271490,210542580300,1235881306754,6895010382,361013216694,850830362260,20058747228,36603485869,1169999883000,44372676610]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar107,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar157,lpf655a5296ar158,lpf655a5296ar93,lpf655a5296ar159,lpf655a5296ar160,lpf655a5296ar98,lpf655a5296ar191,lpf655a5296ar100],[2,2517250722,2000690154,43494758515,80776952460,6171922426,1660115125,31873998640,10797055400,29237552012,199210019,353590276,717088928,26561838000,1028653704,-20776958460,-1660115125,15671421228]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar193,lpf655a5296ar158,lpf655a5296ar194,lpf655a5296ar160],[1,1258625361,1000345077,22577436820,16453523508,1608447148,4515493164,4515493164,3085961213,1128872591,2031975764,13236623212,11938024344,5398527700,15149880990,929661972,176795138,13546471492,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar185,lpf655a5296ar154,lpf655a5296ar192,lpf655a5296ar107,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar158,lpf655a5296ar95,lpf655a5296ar195,lpf655a5296ar159,lpf655a5296ar160],[9,11327628249,9003105693,191244187890,241875967780,27773650917,2271061357,6872804080,13745945210,11952743490,143432993880,48586749300,203284590894,1591156242,16171261730,1015987882,155386074420,4628941668]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar193,lpf655a5296ar158,lpf655a5296ar105,lpf655a5296ar95,lpf655a5296ar194,lpf655a5296ar160],[3,3775876083,3001035231,67732310460,49360570524,18061964656,13546479492,13546479492,9257883639,3386617773,22577449820,16195583100,45449642970,2788985916,530385414,6095927292,13236623212,40639414476,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar194,lpf655a5296ar83,lpf655a5296ar165],[1,1258625361,22577436820,16453523508,1608447148,4515493164,4515493164,3085961213,1128872591,2031975764,13236623212,11938024344,5398527700,15149880990,1460047386,176795138,13546471492,1000345077,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar194,lpf655a5296ar166,lpf655a5296ar167,lpf655a5296ar165],[1,1258625361,1000345077,22577436820,16453523508,1608447148,4515493164,4515493164,3085961213,1128872591,2031975764,13236623212,11938024344,1460047386,176795138,13546471492,15149880990,-5398527700,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar194,lpf655a5296ar168,lpf655a5296ar169,lpf655a5296ar165],[3,3775876083,3001035231,67732310460,49360570524,4825341444,13546479492,13546479492,9257883639,3386617773,6095927292,39709869636,35814073032,4380142158,530385414,40639414476,-40051115270,5398527700,1542980556]⟩]
private theorem lpf655a5296ak13:FQ.allOk 18 lpf655a5296ac13=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac14:List FQ.C:=[⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar117,lpf655a5296ar164,lpf655a5296ar194,lpf655a5296ar170,lpf655a5296ar171,lpf655a5296ar165],[1,1258625361,1000345077,22577436820,16453523508,1608447148,4515493164,4515493164,3085961213,1128872591,2031975764,13236623212,11938024344,1460047386,176795138,13546471492,9751353290,5398527700,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar88,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar85,lpf655a5296ar196,lpf655a5296ar197,lpf655a5296ar172,lpf655a5296ar173,lpf655a5296ar82,lpf655a5296ar165,lpf655a5296ar194,lpf655a5296ar95],[6,6002070462,55540392876,142972973416,9256761146,18515767278,6773235546,12191854584,37026996584,32391166200,2395621204,9256761146,70667466898,3340127087,1060770828,7551752166,3085961112,37026996584,105945940832]⟩,⟨[lpf655a5296ar155,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar163,lpf655a5296ar172,lpf655a5296ar173,lpf655a5296ar82,lpf655a5296ar165,lpf655a5296ar194,lpf655a5296ar98,lpf655a5296ar191,lpf655a5296ar100,lpf655a5296ar198],[2,2000690154,45154873640,48056928006,3981025998,3981025998,6171922426,2257745182,4063951528,10797055400,665656221,353590276,2517250722,1028653704,11943061994,44075890008,-11943061994,45154899640,25249801650]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar75,lpf655a5296ar185,lpf655a5296ar111,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar199,lpf655a5296ar197,lpf655a5296ar200,lpf655a5296ar173,lpf655a5296ar150,lpf655a5296ar165],[1,1258625361,1000345077,15329666767,4685245041,9680292362,3085961213,2031975764,1128872591,19190832047,1128872591,5398527700,11943061994,6118897462,13546479092,176795138,3585829792,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar75,lpf655a5296ar185,lpf655a5296ar111,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar199,lpf655a5296ar197,lpf655a5296ar200,lpf655a5296ar201,lpf655a5296ar92,lpf655a5296ar165],[1,1258625361,1000345077,15329666767,4685245041,9680292362,3085961213,2031975764,1128872591,19190832047,1128872591,5398527700,11943061994,6118897462,13546479092,3055444378,176795138,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar75,lpf655a5296ar185,lpf655a5296ar111,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar199,lpf655a5296ar197,lpf655a5296ar200,lpf655a5296ar202,lpf655a5296ar164,lpf655a5296ar165],[1,1258625361,1000345077,15329666767,4685245041,9680292362,3085961213,2031975764,1128872591,19190832047,1128872591,5398527700,11943061994,6118897462,13546479092,3055444378,176795138,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar111,lpf655a5296ar85,lpf655a5296ar176,lpf655a5296ar82,lpf655a5296ar203,lpf655a5296ar204,lpf655a5296ar205,lpf655a5296ar206,lpf655a5296ar207],[3,16195583100,67732310460,22267627540,8000,8000,9257883639,3386617773,6095927292,22267609540,89999959000,83439945838,-9572374352,3775876083,3001035231,530385414,33866178730,33866178730,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar111,lpf655a5296ar85,lpf655a5296ar176,lpf655a5296ar208,lpf655a5296ar83,lpf655a5296ar209,lpf655a5296ar205,lpf655a5296ar210,lpf655a5296ar211],[3,16195583100,67732310460,22267627540,8000,8000,9257883639,3386617773,6095927292,22267609540,89999959000,83439945838,-9572374352,3775876083,3001035231,530385414,33866178730,33866178730,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar111,lpf655a5296ar176,lpf655a5296ar177,lpf655a5296ar208,lpf655a5296ar212,lpf655a5296ar180,lpf655a5296ar205,lpf655a5296ar213,lpf655a5296ar214],[3,16195583100,67732310460,22267627540,8000,8000,9257883639,3386617773,6095927292,22267609540,89999959000,-9572374352,52024769082,3775876083,3001035231,530385414,33866178730,33866178730,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar176,lpf655a5296ar177,lpf655a5296ar178,lpf655a5296ar179,lpf655a5296ar180,lpf655a5296ar205,lpf655a5296ar181,lpf655a5296ar98,lpf655a5296ar100,lpf655a5296ar213],[3,16195583100,67732310460,22267627540,8000,8000,9257883639,3386617773,6095927292,-9572374352,52024769082,3775876083,3001035231,530385414,33866178730,1542980556,89999959000,67732349460,33866178730]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar192,lpf655a5296ar85,lpf655a5296ar215,lpf655a5296ar216,lpf655a5296ar217,lpf655a5296ar148,lpf655a5296ar82,lpf655a5296ar218,lpf655a5296ar165],[3,16195583100,3001035231,45232308210,22577467820,38723785,45000004500,9257883639,3386617773,6095927292,22577449820,38207582628,22500002250,22383806895,-45116175855,8856903537,3775876083,530385414,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar85,lpf655a5296ar215,lpf655a5296ar217,lpf655a5296ar219,lpf655a5296ar86,lpf655a5296ar211],[1,5398527700,1258625361,1000345077,20968989672,14845076360,6123940312,2907046016,3085961213,1128872591,2031975764,13236623212,11938024344,9751353290,1608447148,-13546471492,1460047386,176795138,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar20,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar85,lpf655a5296ar215,lpf655a5296ar217,lpf655a5296ar220,lpf655a5296ar82,lpf655a5296ar203,lpf655a5296ar221,lpf655a5296ar214],[1,5398527700,18061943656,14845076360,2907046016,9030986328,3085961213,1128872591,2031975764,4515485164,9030978328,9751353290,4515493164,-13546471492,1460047386,1258625361,1000345077,176795138,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar115,lpf655a5296ar20,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar85,lpf655a5296ar215,lpf655a5296ar217,lpf655a5296ar222,lpf655a5296ar83,lpf655a5296ar223,lpf655a5296ar207],[1,5398527700,1258625361,18061943656,14845076360,2907046016,9030986328,3085961213,1128872591,2031975764,4515485164,9030978328,9751353290,4515493164,-13546471492,1460047386,1000345077,176795138,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar111,lpf655a5296ar192,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar227,lpf655a5296ar165],[9,48586749300,9003105693,67055144063,48849184720,27773650917,5587907850,1017418479,52153391737,107694152122,299376699824,41994994516,324051098406,-64074563154,11327628249,1591156242,4571945469,4628941668]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar217,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar228,lpf655a5296ar229,lpf655a5296ar230,lpf655a5296ar165,lpf655a5296ar231],[3,16195583100,3001035231,659881243104,659571431824,9257883639,33866174730,338661819300,729348407682,-137857820508,3775876083,530385414,27770247438,112887294100,90309802280,13546472292,1542980556,23706326811]⟩]
private theorem lpf655a5296ak14:FQ.allOk 18 lpf655a5296ac14=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac15:List FQ.C:=[⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar43,lpf655a5296ar184,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar224,lpf655a5296ar225,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar229,lpf655a5296ar165,lpf655a5296ar232,lpf655a5296ar233],[7,37789693900,7002415539,11128094000,98351855020,21601728491,79021074370,7732330460,36493302340,90461806018,-33495921867,8810377527,1237565966,64797244022,75154863640,3600287964,7902108137,111648109980]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar184,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar217,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar229,lpf655a5296ar230,lpf655a5296ar165,lpf655a5296ar95,lpf655a5296ar234],[16,86376443200,16005521232,260540131696,115484505636,49375379408,180619598560,25174730356,327814895816,-31644194903,20138005776,2828722208,148107986336,50349428712,9030980728,8229229632,429650523288,285715198052]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar75,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar230,lpf655a5296ar165,lpf655a5296ar98,lpf655a5296ar191,lpf655a5296ar100],[6,32391166200,6002070462,135464620920,52547763746,18515767278,12191854584,45154923640,90309835280,194359385444,-38652372906,7551752166,1060770828,3386617773,3085961112,-233787122866,11288745910,135464698920]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar235,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar236,lpf655a5296ar237,lpf655a5296ar95,lpf655a5296ar165],[6,32391166200,6002070462,287662994954,18515767278,67732349460,79021077370,203197054380,12000,194359385444,-38652372906,7551752166,1060770828,55540494876,31918254828,3386617773,279650592288,3085961112]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar182,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar238,lpf655a5296ar239,lpf655a5296ar165],[3,16195583100,3001035231,48851288693,145115318208,9257883639,33866174730,235115309208,84665448325,237063262110,187489500002,-36259275318,3775876083,530385414,27770247438,33866171730,3386617773,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar156,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar182,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar177,lpf655a5296ar226,lpf655a5296ar82,lpf655a5296ar92,lpf655a5296ar93,lpf655a5296ar238,lpf655a5296ar239,lpf655a5296ar165],[3,16195583100,3001035231,145115318208,48851288693,9257883639,33866174730,186264020515,84665448325,237063262110,187489500002,-36259275318,3775876083,530385414,27770247438,33866171730,3386617773,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar111,lpf655a5296ar192,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar177,lpf655a5296ar202,lpf655a5296ar240,lpf655a5296ar227,lpf655a5296ar165],[9,48586749300,11327628249,9003105693,67055144063,48849184720,27773650917,5587907850,1017418479,52153391737,107694152122,299376699824,41994994516,324051098406,64074563154,1591156242,4571945469,4628941668]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar177,lpf655a5296ar202,lpf655a5296ar240,lpf655a5296ar93,lpf655a5296ar229,lpf655a5296ar230,lpf655a5296ar165],[6,32391166200,7551752166,6002070462,112887129100,211209631046,63836509656,18515767278,67732349460,45154923640,79021089370,194359385444,38652372906,1060770828,55540494876,11288745910,3386617773,3085961112]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar235,lpf655a5296ar177,lpf655a5296ar202,lpf655a5296ar240,lpf655a5296ar93,lpf655a5296ar236,lpf655a5296ar237,lpf655a5296ar95,lpf655a5296ar165],[6,32391166200,7551752166,6002070462,287662994954,18515767278,67732349460,79021077370,203197054380,12000,194359385444,38652372906,1060770828,55540494876,31918254828,3386617773,279650592288,3085961112]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar182,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar177,lpf655a5296ar202,lpf655a5296ar240,lpf655a5296ar93,lpf655a5296ar238,lpf655a5296ar239,lpf655a5296ar165],[3,16195583100,3775876083,3001035231,48851288693,145115318208,9257883639,33866174730,235115309208,84665448325,237063262110,187489500002,36259275318,530385414,27770247438,33866171730,3386617773,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar185,lpf655a5296ar111,lpf655a5296ar192,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar177,lpf655a5296ar164,lpf655a5296ar241,lpf655a5296ar227,lpf655a5296ar165],[9,48586749300,11327628249,9003105693,67055144063,48849184720,27773650917,5587907850,1017418479,52153391737,107694152122,299376699824,41994994516,324051098406,1591156242,64074563154,4571945469,4628941668]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar115,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar177,lpf655a5296ar164,lpf655a5296ar241,lpf655a5296ar93,lpf655a5296ar229,lpf655a5296ar230,lpf655a5296ar165],[6,32391166200,7551752166,6002070462,112887129100,211209631046,63836509656,18515767278,67732349460,45154923640,79021089370,194359385444,1060770828,38652372906,55540494876,11288745910,3386617773,3085961112]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar235,lpf655a5296ar177,lpf655a5296ar164,lpf655a5296ar241,lpf655a5296ar93,lpf655a5296ar236,lpf655a5296ar237,lpf655a5296ar95,lpf655a5296ar165],[6,32391166200,7551752166,6002070462,287662994954,18515767278,67732349460,79021077370,203197054380,12000,194359385444,1060770828,38652372906,55540494876,31918254828,3386617773,279650592288,3085961112]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar43,lpf655a5296ar81,lpf655a5296ar88,lpf655a5296ar182,lpf655a5296ar224,lpf655a5296ar217,lpf655a5296ar177,lpf655a5296ar164,lpf655a5296ar241,lpf655a5296ar93,lpf655a5296ar238,lpf655a5296ar239,lpf655a5296ar165],[3,16195583100,3775876083,3001035231,48851288693,145115318208,9257883639,33866174730,235115309208,84665448325,237063262110,187489500002,530385414,36259275318,27770247438,33866171730,3386617773,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar224,lpf655a5296ar215,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar189,lpf655a5296ar167,lpf655a5296ar221,lpf655a5296ar242],[1,1258625361,1000345077,20423965792,18193512176,3190796784,3085961213,1128872591,2031975764,3269608300,8615686040,558072636,1595398392,-8536866524,3750679348,-7362961598,-5398527700,176795138,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar224,lpf655a5296ar215,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar168,lpf655a5296ar169,lpf655a5296ar221,lpf655a5296ar242],[3,3775876083,3001035231,61271897376,54580536528,9572390352,9257883639,3386617773,6095927292,9808824900,25847058120,1674217908,4786195176,-25610599572,11252038044,-16690357094,5398527700,530385414,1542980556]⟩]
private theorem lpf655a5296ak15:FQ.allOk 18 lpf655a5296ac15=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac16:List FQ.C:=[⟨[lpf655a5296ar155,lpf655a5296ar91,lpf655a5296ar156,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar224,lpf655a5296ar215,lpf655a5296ar217,lpf655a5296ar225,lpf655a5296ar170,lpf655a5296ar171,lpf655a5296ar221,lpf655a5296ar242],[1,1258625361,1000345077,20423965792,18193512176,3190796784,3085961213,1128872591,2031975764,3269608300,8615686040,558072636,1595398392,-8536866524,3750679348,1964433898,5398527700,176795138,514326852]⟩]
private theorem lpf655a5296ak16:FQ.allOk 18 lpf655a5296ac16=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac17:List FQ.C:=[⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar85,lpf655a5296ar176,lpf655a5296ar82,lpf655a5296ar203,lpf655a5296ar204,lpf655a5296ar243,lpf655a5296ar244,lpf655a5296ar207],[1,5398527700,22577436820,16453523508,1608447148,4515493164,4515493164,3085961213,1128872591,2031975764,13236623212,11938024344,9751353290,5840189544,1258625361,1000345077,176795138,3386617873,3386617873,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar85,lpf655a5296ar176,lpf655a5296ar208,lpf655a5296ar83,lpf655a5296ar209,lpf655a5296ar243,lpf655a5296ar245,lpf655a5296ar211],[1,5398527700,22577436820,16453523508,1608447148,4515493164,4515493164,3085961213,1128872591,2031975764,13236623212,11938024344,9751353290,5840189544,1258625361,1000345077,176795138,3386617873,3386617873,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar85,lpf655a5296ar176,lpf655a5296ar208,lpf655a5296ar212,lpf655a5296ar180,lpf655a5296ar243,lpf655a5296ar246,lpf655a5296ar214],[1,5398527700,22577436820,16453523508,1608447148,4515493164,4515493164,3085961213,1128872591,2031975764,13236623212,11938024344,9751353290,5840189544,1258625361,1000345077,176795138,3386617873,3386617873,514326852]⟩,⟨[lpf655a5296ar155,lpf655a5296ar71,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar77,lpf655a5296ar85,lpf655a5296ar176,lpf655a5296ar247,lpf655a5296ar248,lpf655a5296ar249,lpf655a5296ar180,lpf655a5296ar243,lpf655a5296ar181],[3,16195583100,58553755128,53713784412,9035889752,9035889752,9257883639,3386617773,6095927292,22769141640,27107645256,9178555332,2190521430,8499389152,13374393368,3775876083,3001035231,530385414,6776911314,1542980556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar111,lpf655a5296ar163,lpf655a5296ar176,lpf655a5296ar250,lpf655a5296ar251,lpf655a5296ar166,lpf655a5296ar252,lpf655a5296ar253,lpf655a5296ar205,lpf655a5296ar213,lpf655a5296ar254],[3,67732310460,22267627540,8000,8000,9257883639,3386617773,6095927292,22267609540,89999959000,16195583100,-9572374352,3775876083,3001035231,9986928690,1542980556,530385414,32275022488,22412150062,1591156242]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar88,lpf655a5296ar111,lpf655a5296ar77,lpf655a5296ar176,lpf655a5296ar247,lpf655a5296ar251,lpf655a5296ar166,lpf655a5296ar252,lpf655a5296ar253,lpf655a5296ar255,lpf655a5296ar256,lpf655a5296ar254,lpf655a5296ar167],[3,36185435184,55270797240,8000,8000,9257883639,3386617773,6095927292,23993619600,31546875276,-9572374352,33003169700,3001035231,9986928690,1542980556,530385414,3775876083,6086996343,1591156242,-16195583100]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar154,lpf655a5296ar88,lpf655a5296ar176,lpf655a5296ar251,lpf655a5296ar252,lpf655a5296ar253,lpf655a5296ar255,lpf655a5296ar256,lpf655a5296ar254,lpf655a5296ar168,lpf655a5296ar169,lpf655a5296ar95,lpf655a5296ar257],[3,67732310460,22267627540,8000,8000,9257883639,3386617773,55540494876,6095927292,-9572374352,3001035231,1542980556,530385414,3775876083,6086996343,33866178730,-4588400990,5398527700,89999959000,32275022488]⟩,⟨[lpf655a5296ar155,lpf655a5296ar34,lpf655a5296ar121,lpf655a5296ar174,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar175,lpf655a5296ar77,lpf655a5296ar176,lpf655a5296ar251,lpf655a5296ar258,lpf655a5296ar259,lpf655a5296ar260,lpf655a5296ar168,lpf655a5296ar169,lpf655a5296ar95,lpf655a5296ar255,lpf655a5296ar256],[3,22267655040,19500,24000,9257883639,3386617773,6095927292,19500,67732310460,-9572366352,3001035231,1542980556,530385414,3085961112,-4588400990,5398527700,89999991000,3775876083,4592191473]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar176,lpf655a5296ar251,lpf655a5296ar252,lpf655a5296ar253,lpf655a5296ar255,lpf655a5296ar256,lpf655a5296ar254,lpf655a5296ar168,lpf655a5296ar169,lpf655a5296ar98,lpf655a5296ar100,lpf655a5296ar257],[3,67732310460,22267627540,8000,8000,9257883639,3386617773,6095927292,-9572374352,3001035231,1542980556,530385414,3775876083,6086996343,33866178730,-4588400990,5398527700,89999959000,67732349460,32275022488]⟩,⟨[lpf655a5296ar155,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar182,lpf655a5296ar176,lpf655a5296ar251,lpf655a5296ar258,lpf655a5296ar259,lpf655a5296ar260,lpf655a5296ar168,lpf655a5296ar169,lpf655a5296ar98,lpf655a5296ar100,lpf655a5296ar255,lpf655a5296ar256,lpf655a5296ar183],[3,90000032000,8000,8000,9257883639,3386617773,6095927292,47000,-9572374352,3001035231,1542980556,530385414,3085961112,-4588400990,5398527700,89999912000,67732349460,3775876083,4592191473,67732357460]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar88,lpf655a5296ar111,lpf655a5296ar77,lpf655a5296ar163,lpf655a5296ar176,lpf655a5296ar247,lpf655a5296ar251,lpf655a5296ar252,lpf655a5296ar253,lpf655a5296ar255,lpf655a5296ar256,lpf655a5296ar254,lpf655a5296ar171],[3,36185435184,55270797240,8000,8000,9257883639,3386617773,6095927292,23993619600,31546875276,6208654410,-9572374352,33003169700,3001035231,1542980556,530385414,3775876083,6086996343,1591156242,9986928690]⟩]
private theorem lpf655a5296ak17:FQ.allOk 19 lpf655a5296ac17=true:=by decide +kernel
@[reducible] private noncomputable def lpf655a5296ac18:List FQ.C:=[⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar184,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar261,lpf655a5296ar203,lpf655a5296ar248,lpf655a5296ar249,lpf655a5296ar166,lpf655a5296ar258,lpf655a5296ar262,lpf655a5296ar243,lpf655a5296ar263],[1,22577436820,16453523508,1608447148,1595398392,1595398392,3085961213,1128872591,2031975764,13236623212,11938024344,5398527700,2920094772,431391683,1258625361,568953394,15149880990,514326852,176795138,2856232459,530385414]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar111,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar176,lpf655a5296ar248,lpf655a5296ar249,lpf655a5296ar264,lpf655a5296ar166,lpf655a5296ar258,lpf655a5296ar262,lpf655a5296ar243,lpf655a5296ar265],[7,158042057740,111723531092,29882885416,29882885416,21601728491,7902108137,14223830348,111723489092,819837088,89648600248,37789693900,37430193344,8810377527,6401196607,601218932,112951433858,3600287964,1237565966,22412150062,4313916830]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar163,lpf655a5296ar182,lpf655a5296ar176,lpf655a5296ar248,lpf655a5296ar249,lpf655a5296ar166,lpf655a5296ar266,lpf655a5296ar253,lpf655a5296ar265,lpf655a5296ar267,lpf655a5296ar243],[3,79630305604,56480469500,11157431408,11157431408,9257883639,3386617773,6095927292,32684461212,33472270224,16195583100,11897995144,12742472464,3775876083,3001035231,43459198914,1542980556,530385414,5972620210,2886659098,8368067556]⟩,⟨[lpf655a5296ar155,lpf655a5296ar106,lpf655a5296ar34,lpf655a5296ar20,lpf655a5296ar72,lpf655a5296ar81,lpf655a5296ar74,lpf655a5296ar75,lpf655a5296ar76,lpf655a5296ar192,lpf655a5296ar77,lpf655a5296ar163,lpf655a5296ar176,lpf655a5296ar247,lpf655a5296ar248,lpf655a5296ar249,lpf655a5296ar166,lpf655a5296ar266,lpf655a5296ar253,lpf655a5296ar268,lpf655a5296ar243],[3,61736067612,50531471928,11157431408,11157431408,9257883639,3386617773,6095927292,38680704060,33472270224,5996242848,16195583100,12742472464,5948997572,3775876083,3001035231,43459198914,1542980556,530385414,3085961112,8368067556]⟩]
private theorem lpf655a5296ak18:FQ.allOk 20 lpf655a5296ac18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x355:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ 514326852:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr kwz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 1 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr kwz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases fee73 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lpf655a5296ak6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x1 d2x0 d3x1
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x2 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.floor ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d1x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d4x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x2 d3x3
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpf655a5296ak2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lpf655a5296ak6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (FQ.f1 lpf655a5296ak0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha ut erz az z0x0 z0x1 d0x0 d1x1 d1x2 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpf655a5296ak6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpf655a5296ak6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpf655a5296ak4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 3 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d4x0 d4x3 d4x5 ve
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f5 lpf655a5296ak3 0 h.q.he.2 h.q.hv.1 z0x0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exact False.elim (FQ.f5 lpf655a5296ak3 1 z0x0 d2x1 d4x0 ve d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d2x0 d4x0 d4x5 d5x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpf655a5296ak4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos kwz z0x1 d0x0 d0x1 d0x2 d1x0 d1x1 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpf655a5296ak4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x1 d2x1 d3x0 d3x2 d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 lpf655a5296ak1 0 um d5x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x1 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos um z0x1 d0x0 d0x1 d0x2 d1x1 d2x1 d3x2 d4x0 d6x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpf655a5296ak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut uv uk ez kwz z0x1 d0x0 d0x1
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
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases step53 p (5069) with d3x0|d3x0
      ·rcases step53 w (-1286) with d4x0|d4x0
       ·exact False.elim (FQ.f7 lpf655a5296ak5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d3x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut cm z0x1 d0x0 d1x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut cm hg z0x1 d0x0 d1x0 d2x1 d5x0
      ·rcases step53 w (-1286) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases step53 p (5073) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut z0x1 d0x0 d2x1 d5x0 d6x0 d7x0
          ·exact False.elim (FQ.f8 lpf655a5296ak6 3 h.q.hv.1 h.q.hv.2 ut lf d0x0 d4x0 d6x0 d7x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut lf z0x1 d0x0 d2x1 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut hg lf z0x1 d0x0 d1x0 d2x1 d4x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.q.hK h.cz h.pay.floor ut cm z0x1 d0x0 d1x0 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.q.hK h.cz h.pay.floor ut cm hg z0x1 d0x0 d1x0 d2x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uk cm hg lf z0x1 d0x0 d1x0 d2x1 d5x0 d5x1 d5x5
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d1x0 d2x1
   ·rcases hf with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pos h.pay.floor um av uk cm hg z0x1 d0x1 d0x2 d1x0 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak11 15 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf655a5296ak0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpf655a5296ak0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak13 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpf655a5296ak2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak12 3 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 1 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut av cm hg ef her z0x0 z0x2 d0x1 d1x2 d2x0 d3x0
      ·rcases step53 r (129) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lpf655a5296ak3 2 hg d0x0 d2x0 d3x1 d3x3 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 2 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm z0x0 z0x2 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d4x0
    ·exact False.elim (FQ.f3 lpf655a5296ak2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpf655a5296ak2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpf655a5296ak1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpf655a5296ak1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpf655a5296ak1 3 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk rv lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak12 4 ζ h.q.hc h.q.hi h.q.hr h.q.hK h.cz h.pay.pos h.pay.pole.1 ur ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
       ·exact False.elim (FQ.f2 lpf655a5296ak1 4 h.q.he.2 vr d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpf655a5296ak12 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpf655a5296ak18 0 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpf655a5296ak18 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpf655a5296ak18 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 4 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpf655a5296ak18 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hk rv lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lpf655a5296ak0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 7 ζ h.q.hi h.q.hr h.q.hK h.cz h.pay.pos h.pay.pole.1 ur ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lpf655a5296ak1 4 h.q.he.2 vr d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 9 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpf655a5296ak17 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1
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
   ·exact False.elim (FQ.f8 lpf655a5296ak6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpf655a5296ak6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 d0x1
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (373) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak14 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (106) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.cz ut lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 3 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x2
     ·exact False.elim (FQ.f6 lpf655a5296ak4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lpf655a5296ak4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpf655a5296ak0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lpf655a5296ak4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak15 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpf655a5296ak16 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x355

section ProofsLocalPay72PriceProofG12863x359
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp994d3d8a17r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp994d3d8a17r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp994d3d8a17r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp994d3d8a17r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp994d3d8a17r4:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp994d3d8a17r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp994d3d8a17r6:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def lp994d3d8a17r7:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def lp994d3d8a17r8:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def lp994d3d8a17r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp994d3d8a17r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp994d3d8a17r11:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp994d3d8a17r12:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def lp994d3d8a17r13:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def lp994d3d8a17r14:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp994d3d8a17r15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp994d3d8a17r16:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp994d3d8a17r17:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp994d3d8a17r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp994d3d8a17r19:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp994d3d8a17r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp994d3d8a17r21:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp994d3d8a17r22:FQ.R:=.le (.sub (.mul (4) (.v 3)) (.mul (2) (.add (.v 4) (.v 1)))) (.v 5)
private noncomputable def lp994d3d8a17r23:FQ.R:=.le (.v 5) (.sub (.mul (4) (.v 3)) (.k 128))
private noncomputable def lp994d3d8a17r24:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp994d3d8a17r25:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 31))
private noncomputable def lp994d3d8a17r26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp994d3d8a17r27:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp994d3d8a17r28:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp994d3d8a17r29:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp994d3d8a17r30:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp994d3d8a17r31:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp994d3d8a17r32:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp994d3d8a17r33:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp994d3d8a17r34:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp994d3d8a17r35:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp994d3d8a17r36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def lp994d3d8a17r37:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp994d3d8a17r38:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 128))
private noncomputable def lp994d3d8a17r39:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp994d3d8a17r40:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp994d3d8a17r41:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp994d3d8a17r42:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp994d3d8a17r43:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp994d3d8a17r44:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp994d3d8a17r45:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp994d3d8a17r46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp994d3d8a17r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp994d3d8a17r48:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp994d3d8a17r49:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp994d3d8a17r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def lp994d3d8a17r51:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp994d3d8a17r52:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp994d3d8a17r53:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp994d3d8a17r54:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lp994d3d8a17r55:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7532062924) (.v 3))) (.mul (16136714729) (.sub (.v 4) (.v 5)))) (.mul (-15628380925) (.v 6))) (.mul (-211431789) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (796264247) (.v 9))) (.mul (4555926983) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (1124331154) (.v 12))) (.mul (1526075462) (.v 13))) (.mul (17619354) (.v 14))) (.mul (332728001) (.v 15))) (.k 0)
private noncomputable def lp994d3d8a17r56:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp994d3d8a17r57:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp994d3d8a17r58:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp994d3d8a17r59:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp994d3d8a17r60:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp994d3d8a17r61:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp994d3d8a17r62:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp994d3d8a17r63:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp994d3d8a17r64:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp994d3d8a17r65:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp994d3d8a17r66:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp994d3d8a17r67:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp994d3d8a17r68:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp994d3d8a17r69:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp994d3d8a17r70:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp994d3d8a17r71:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r72:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp994d3d8a17r73:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp994d3d8a17r74:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp994d3d8a17r75:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp994d3d8a17r76:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp994d3d8a17r77:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp994d3d8a17r78:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp994d3d8a17r79:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r80:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp994d3d8a17r81:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp994d3d8a17r82:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp994d3d8a17r83:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp994d3d8a17r84:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp994d3d8a17r85:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp994d3d8a17r86:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp994d3d8a17r87:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp994d3d8a17r88:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp994d3d8a17r89:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp994d3d8a17r90:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp994d3d8a17r91:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def lp994d3d8a17r92:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp994d3d8a17r93:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp994d3d8a17r94:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp994d3d8a17r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def lp994d3d8a17r96:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def lp994d3d8a17r97:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp994d3d8a17r98:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp994d3d8a17r99:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp994d3d8a17r100:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp994d3d8a17r101:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp994d3d8a17r102:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp994d3d8a17r103:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp994d3d8a17r104:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp994d3d8a17r105:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp994d3d8a17r106:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp994d3d8a17r107:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp994d3d8a17r108:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp994d3d8a17r109:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp994d3d8a17r110:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp994d3d8a17r111:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp994d3d8a17r112:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp994d3d8a17r113:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp994d3d8a17r114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp994d3d8a17r115:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp994d3d8a17r116:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp994d3d8a17r117:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp994d3d8a17r118:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp994d3d8a17r119:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp994d3d8a17r120:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp994d3d8a17r121:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp994d3d8a17r122:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp994d3d8a17r123:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp994d3d8a17r124:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp994d3d8a17r125:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp994d3d8a17r126:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp994d3d8a17r127:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp994d3d8a17r128:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp994d3d8a17r129:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp994d3d8a17r130:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def lp994d3d8a17r131:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp994d3d8a17r132:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp994d3d8a17r133:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def lp994d3d8a17r134:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7532062924) (.v 3))) (.mul (16136714729) (.sub (.v 4) (.v 5)))) (.mul (-15628380925) (.v 6))) (.mul (-211431789) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (796264247) (.v 9))) (.mul (4555926983) (.v 10))) (.mul (-14225039205) (.v 11))) (.mul (30000000100) (.v 12))) (.mul (1124331154) (.v 13))) (.mul (1526075462) (.v 14))) (.mul (17619354) (.v 15))) (.mul (332728001) (.v 16))) (.k 0)
private noncomputable def lp994d3d8a17r135:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp994d3d8a17r136:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp994d3d8a17r137:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp994d3d8a17r138:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r139:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp994d3d8a17r140:FQ.R:=.le (.mul (-6) (.k 128)) (.v 16)
private noncomputable def lp994d3d8a17r141:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp994d3d8a17r142:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp994d3d8a17r143:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp994d3d8a17r144:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp994d3d8a17r145:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp994d3d8a17r146:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp994d3d8a17r147:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp994d3d8a17r148:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp994d3d8a17r149:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp994d3d8a17r150:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp994d3d8a17r151:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp994d3d8a17r152:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp994d3d8a17r153:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp994d3d8a17r154:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp994d3d8a17r155:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp994d3d8a17r156:FQ.R:=.le (.mul (9) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r157:FQ.R:=.le (.mul (3) (.k 128)) (.v 16)
private noncomputable def lp994d3d8a17r158:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def lp994d3d8a17r159:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp994d3d8a17r160:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp994d3d8a17r161:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def lp994d3d8a17r162:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def lp994d3d8a17r163:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def lp994d3d8a17r164:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp994d3d8a17r165:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp994d3d8a17r166:FQ.R:=.le (.mul (15) (.k 128)) (.v 16)
private noncomputable def lp994d3d8a17r167:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp994d3d8a17r168:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r169:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def lp994d3d8a17r170:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lp994d3d8a17r171:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def lp994d3d8a17r172:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp994d3d8a17r173:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp994d3d8a17r174:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp994d3d8a17r175:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lp994d3d8a17r176:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp994d3d8a17r177:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp994d3d8a17r178:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp994d3d8a17r179:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp994d3d8a17r180:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp994d3d8a17r181:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp994d3d8a17r182:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp994d3d8a17r183:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp994d3d8a17r184:FQ.R:=.le (.mul (-5) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r185:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp994d3d8a17r186:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp994d3d8a17r187:FQ.R:=.le (.mul (2) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r188:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp994d3d8a17r189:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def lp994d3d8a17r190:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp994d3d8a17r191:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp994d3d8a17r192:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp994d3d8a17r193:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp994d3d8a17r194:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r195:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp994d3d8a17r196:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 57))
private noncomputable def lp994d3d8a17r197:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp994d3d8a17r198:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp994d3d8a17r199:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r200:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lp994d3d8a17r201:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def lp994d3d8a17r202:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def lp994d3d8a17r203:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def lp994d3d8a17r204:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp994d3d8a17r205:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp994d3d8a17r206:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp994d3d8a17r207:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp994d3d8a17r208:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp994d3d8a17r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp994d3d8a17r210:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp994d3d8a17r211:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp994d3d8a17r212:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp994d3d8a17r213:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lp994d3d8a17r214:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp994d3d8a17r215:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp994d3d8a17r216:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp994d3d8a17r217:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp994d3d8a17r218:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def lp994d3d8a17r219:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def lp994d3d8a17r220:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp994d3d8a17r221:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp994d3d8a17r222:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp994d3d8a17r223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp994d3d8a17r224:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp994d3d8a17r225:FQ.R:=.le (.mul (-8) (.k 128)) (.v 15)
private noncomputable def lp994d3d8a17r226:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp994d3d8a17r227:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp994d3d8a17r228:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def lp994d3d8a17r229:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp994d3d8a17r230:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def lp994d3d8a17r231:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def lp994d3d8a17r232:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def lp994d3d8a17r233:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp994d3d8a17r234:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp994d3d8a17r235:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp994d3d8a17r236:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp994d3d8a17r237:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def lp994d3d8a17r238:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp994d3d8a17r239:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp994d3d8a17r240:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp994d3d8a17r241:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lp994d3d8a17r242:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp994d3d8a17r243:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp994d3d8a17r244:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp994d3d8a17r245:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lp994d3d8a17r246:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lp994d3d8a17r247:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lp994d3d8a17r248:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp994d3d8a17r249:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lp994d3d8a17r250:FQ.R:=.le (.sub (.v 19) (.k 128)) (.v 13)
private noncomputable def lp994d3d8a17r251:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp994d3d8a17r252:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lp994d3d8a17r253:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def lp994d3d8a17c0:List FQ.C:=[⟨[lp994d3d8a17r0,lp994d3d8a17r1],[1,1]⟩,⟨[lp994d3d8a17r1,lp994d3d8a17r0],[1,1]⟩,⟨[lp994d3d8a17r2,lp994d3d8a17r3],[1,1]⟩]
private theorem lp994d3d8a17k0:FQ.allOk 1 lp994d3d8a17c0=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c1:List FQ.C:=[⟨[lp994d3d8a17r4,lp994d3d8a17r5,lp994d3d8a17r6],[4,1,1]⟩,⟨[lp994d3d8a17r4,lp994d3d8a17r5,lp994d3d8a17r7],[4,1,1]⟩,⟨[lp994d3d8a17r4,lp994d3d8a17r5,lp994d3d8a17r8],[4,1,1]⟩]
private theorem lp994d3d8a17k1:FQ.allOk 2 lp994d3d8a17c1=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c2:List FQ.C:=[⟨[lp994d3d8a17r9,lp994d3d8a17r10],[1,1]⟩,⟨[lp994d3d8a17r11,lp994d3d8a17r12],[1,1]⟩,⟨[lp994d3d8a17r13,lp994d3d8a17r14],[1,1]⟩,⟨[lp994d3d8a17r14,lp994d3d8a17r13],[1,1]⟩]
private theorem lp994d3d8a17k2:FQ.allOk 3 lp994d3d8a17c2=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c3:List FQ.C:=[⟨[lp994d3d8a17r15,lp994d3d8a17r16,lp994d3d8a17r17,lp994d3d8a17r18,lp994d3d8a17r19],[4,4,4,1,4]⟩,⟨[lp994d3d8a17r20,lp994d3d8a17r21,lp994d3d8a17r22,lp994d3d8a17r23,lp994d3d8a17r24,lp994d3d8a17r25],[2,2,1,1,-2,2]⟩,⟨[lp994d3d8a17r20,lp994d3d8a17r26,lp994d3d8a17r27,lp994d3d8a17r28,lp994d3d8a17r29,lp994d3d8a17r30],[2,1,1,1,-3,1]⟩]
private theorem lp994d3d8a17k3:FQ.allOk 6 lp994d3d8a17c3=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c4:List FQ.C:=[⟨[lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r31,lp994d3d8a17r32,lp994d3d8a17r33,lp994d3d8a17r34,lp994d3d8a17r35,lp994d3d8a17r36,lp994d3d8a17r37],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r31,lp994d3d8a17r32,lp994d3d8a17r33,lp994d3d8a17r34,lp994d3d8a17r35,lp994d3d8a17r38,lp994d3d8a17r37],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r31,lp994d3d8a17r32,lp994d3d8a17r33,lp994d3d8a17r34,lp994d3d8a17r35,lp994d3d8a17r39,lp994d3d8a17r37],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp994d3d8a17r15,lp994d3d8a17r40,lp994d3d8a17r41,lp994d3d8a17r32,lp994d3d8a17r42,lp994d3d8a17r43,lp994d3d8a17r44,lp994d3d8a17r45,lp994d3d8a17r46],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp994d3d8a17r15,lp994d3d8a17r40,lp994d3d8a17r41,lp994d3d8a17r32,lp994d3d8a17r42,lp994d3d8a17r43,lp994d3d8a17r44,lp994d3d8a17r45,lp994d3d8a17r47],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp994d3d8a17k4:FQ.allOk 8 lp994d3d8a17c4=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c5:List FQ.C:=[⟨[lp994d3d8a17r20,lp994d3d8a17r26,lp994d3d8a17r31,lp994d3d8a17r48,lp994d3d8a17r49,lp994d3d8a17r50,lp994d3d8a17r51,lp994d3d8a17r52,lp994d3d8a17r53,lp994d3d8a17r54],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp994d3d8a17k5:FQ.allOk 9 lp994d3d8a17c5=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c6:List FQ.C:=[⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r62,lp994d3d8a17r63,lp994d3d8a17r64,lp994d3d8a17r65,lp994d3d8a17r66,lp994d3d8a17r67,lp994d3d8a17r68,lp994d3d8a17r69],[1,30000000000,296902015,13799160923,30000000100,796264247,4555926983,7467935576,8457347364,7467935576,7532062924,211431789,1124331154,1526075462,17619354,332728001]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r62,lp994d3d8a17r63,lp994d3d8a17r64,lp994d3d8a17r65,lp994d3d8a17r66,lp994d3d8a17r67,lp994d3d8a17r68,lp994d3d8a17r70,lp994d3d8a17r71],[1,30000000000,296902015,13799160923,796264247,4555926983,7467935576,8457347364,7467935576,7532062924,211431789,1124331154,1526075462,17619354,30000000100,332728001]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r73,lp994d3d8a17r58,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r75,lp994d3d8a17r76,lp994d3d8a17r77,lp994d3d8a17r78,lp994d3d8a17r79,lp994d3d8a17r80,lp994d3d8a17r81],[1,30000000000,1124331154,296901556,22256507828,930065739,30000000100,796264247,4555926983,6813428974,459,17619354,1526075462,332728001,29999997000,15925282481]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r82,lp994d3d8a17r77,lp994d3d8a17r78,lp994d3d8a17r79,lp994d3d8a17r24,lp994d3d8a17r83,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r86],[4,120000000000,4497324616,120000012000,120000000400,3185056988,18223707932,15925282481,70477416,6104301848,1330912004,119999988000,47337555306,63701131760,62513523700,111038687066]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r64,lp994d3d8a17r82,lp994d3d8a17r77,lp994d3d8a17r78,lp994d3d8a17r79,lp994d3d8a17r24,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r87],[4,120000000000,4497324616,89026033148,120000000400,3185056988,18223707932,30973978852,15925282481,70477416,6104301848,1330912004,-5649101464,63701131760,62513523700,63701131760]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r75,lp994d3d8a17r90,lp994d3d8a17r64,lp994d3d8a17r76,lp994d3d8a17r82,lp994d3d8a17r77,lp994d3d8a17r70,lp994d3d8a17r71],[12,360000000000,13491973848,18312905544,263515275264,9555170964,54671123796,50045938388,31715209300,187540571100,61206727256,191103395280,47775847443,211432248,360000001200,3992736012]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r75,lp994d3d8a17r90,lp994d3d8a17r64,lp994d3d8a17r76,lp994d3d8a17r77,lp994d3d8a17r91,lp994d3d8a17r92],[12,360000000000,13491973848,18312905544,263515275264,360000001200,9555170964,54671123796,50045938388,31715209300,187540571100,61206727256,191103395280,211432248,47775847443,3992736012]⟩]
private theorem lp994d3d8a17k6:FQ.allOk 16 lp994d3d8a17c6=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c7:List FQ.C:=[⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r60,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r63,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r97,lp994d3d8a17r98],[12,360000000000,13491973848,18312905544,3563172180,96396164380,360000001200,236249501016,54671111796,12000,76063600520,95551685640,-125453097611,211432248,3992736012,3185056988,284025355836]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r102,lp994d3d8a17r103,lp994d3d8a17r104],[2,60000000000,2248662308,3052150924,31132036891,40889676072,23208331050,60000000200,15925282940,58407477506,-11728673932,35238708,6813428974,665456002,2427683370,796264247,12818009210]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r105,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r106],[18,540000000000,20237960772,27469358316,646373568714,570765728858,115362094890,540000001800,71663770230,2000,143327546460,569365562214,-105558059388,317148372,61320860766,5989104018,7166377223]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r60,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r63,lp994d3d8a17r100,lp994d3d8a17r65,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r107],[2,60000000000,2248662308,3052150924,29040167165,60000000200,7962642470,9111851966,2000,12818009210,15925280940,7665711455,23746562911,-11728673932,35238708,665456002,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r102,lp994d3d8a17r108],[2,60000000000,2248662308,3052150924,60749376546,31567848882,3981317235,60000000200,15925282940,12818009210,39374916836,-11728673932,35238708,6813428974,665456002,11943963705,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r109],[12,360000000000,13491973848,18312905544,160185924496,93855383652,76908055260,95551685640,360000001200,31850569880,95551697640,188473646196,-70372043592,211432248,40880573844,3992736012,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r110],[24,720000000000,26983947696,36625811088,384072988752,315113046824,153816110520,191103371280,720000002400,31850569880,191103395280,440648432152,-140744087184,422864496,81761147688,7985472024,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r112,lp994d3d8a17r104],[4,120000000000,4497324616,6104301848,113292547367,67213251924,51272028840,120000000400,31850565880,107104221532,-23457347864,70477416,13626857948,1330912004,242768337,1349760157,20780651680]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r106],[2,60000000000,2248662308,3052150924,84637289456,63418402762,60000000200,7962644470,15925282940,12818007210,63262836246,-11728673932,35238708,6813428974,665456002,100,796264147]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r107],[2,60000000000,2248662308,3052150924,36861449136,15642563942,15925280940,60000000200,7962642470,15925282940,12818009210,31412274366,-11728673932,35238708,6813428974,665456002,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r108],[4,120000000000,4497324616,6104301848,53816292097,15359842944,47775846820,120000000400,31850565880,9710733480,62824548732,-23457347864,70477416,13626857948,1330912004,796264247,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r109],[12,360000000000,13491973848,18312905544,237093979756,93855383652,95551685640,360000001200,31850569880,95551697640,76908055260,188473646196,-70372043592,211432248,40880573844,3992736012,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r110],[24,720000000000,26983947696,36625811088,537889099272,315113046824,191103371280,720000002400,31850569880,191103395280,153816110520,440648432152,-140744087184,422864496,81761147688,7985472024,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r63,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r113,lp994d3d8a17r104],[4,120000000000,4497324616,6104301848,39193116695,71381053232,120000000400,24964387132,6886178748,53113815252,-23457347864,70477416,6740679200,1330912004,242768337,1349760157,20780651680]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r65,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r106],[2,60000000000,2248662308,3052150924,52928088075,60000000200,7962644470,15925282940,12818007210,31553634865,31709201381,-11728673932,35238708,6813428974,665456002,100,796264147]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r107],[2,60000000000,2248662308,3052150924,24043439926,15642563942,12818009210,15925280940,60000000200,7962642470,15925282940,31412274366,-11728673932,35238708,6813428974,665456002,796264247]⟩]
private theorem lp994d3d8a17k7:FQ.allOk 17 lp994d3d8a17c7=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c8:List FQ.C:=[⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r108],[4,120000000000,4497324616,6104301848,44105558617,15359842944,9710733480,47775846820,120000000400,31850565880,62824548732,-23457347864,70477416,13626857948,1330912004,796264247,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r114],[4,120000000000,4497324616,6104301848,44105558617,15359842944,9710733480,47775846820,120000000400,31850565880,62824548732,-23457347864,70477416,13626857948,1330912004,796264247,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r63,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r115,lp994d3d8a17r104],[26,780000000000,29232610004,39677962012,264878459695,423484041298,780000002600,135273313218,71755365002,318244595998,-152472761116,458103204,16819211660,8650928026,2252874269,1349760157,121576634350]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r65,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r106],[2,60000000000,2248662308,3052150924,40110080865,12818007210,60000000200,7962644470,15925282940,31553634865,31709201381,-11728673932,35238708,6813428974,665456002,100,796264147]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r63,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r111,lp994d3d8a17r116,lp994d3d8a17r104],[56,1680000000000,62962544624,85460225872,535206032160,945344338968,1680000005600,349501419848,96406502472,743593413528,-328402870096,986683824,94369508800,18632768056,6098277032,1349760157,236938717240]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r116,lp994d3d8a17r106],[6,180000000000,6745986924,9156452772,253911881868,190255228286,180000000600,23887923410,47775848820,38454027630,189788512738,-35186021796,105716124,20440286922,1996368006,50,2388792141]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r102,lp994d3d8a17r117],[2,60000000000,2248662308,3052150924,12099476221,31567848882,12818009210,3981317235,60000000200,15925282940,39374916836,-11728673932,35238708,6813428974,665456002,11943963705,796264247]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r112,lp994d3d8a17r104],[8,240000000000,8994649232,12208603696,247220403379,148992604068,102544057680,240000000800,63701131760,223919176544,-46914695728,140954832,27253715896,2661824008,242768337,2942288651,48844353470]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r106],[2,60000000000,2248662308,3052150924,71819261746,63418372762,12818007210,60000000200,7962656470,15925282940,63262820246,-11728673932,35238708,6813428974,665456002,200,796264047]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r108],[22,660000000000,24735285388,33573660164,395861439941,275582555472,117110173900,175178090340,660000002200,175178112340,409236157786,-129015413252,387625788,74947718714,7320016022,2388792741,6370113976]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r80,lp994d3d8a17r113,lp994d3d8a17r104],[8,240000000000,8994649232,12208603696,70683084319,161389830700,240000000800,63701131760,106227630504,-46914695728,140954832,27253715896,2661824008,242768337,27544714992,2942288651,48844353470]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r119,lp994d3d8a17r106],[2,60000000000,2248662308,3052150924,71819284746,63418402762,12818007210,60000000200,7962644470,15925282940,63262836246,-11728673932,35238708,6813428974,665456002,100,796264147]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r114],[22,660000000000,24735285388,33573660164,395861439941,275582555472,117110173900,175178090340,660000002200,175178112340,409236157786,-129015413252,387625788,74947718714,7320016022,2388792741,6370113976]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r80,lp994d3d8a17r115,lp994d3d8a17r104],[50,1500000000000,56216557700,76303773100,423379972925,993974998620,1500000005000,398132073500,605076917630,-293216848300,880967700,170335724350,16636400050,2252874269,289846014740,2942288651,297921487560]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r115,lp994d3d8a17r106],[6,180000000000,6745986924,9156452772,215457850238,190255220286,38454027630,180000000600,23887925410,47775848820,189788508738,-35186021796,105716124,20440286922,1996368006,100,2388792141]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r80,lp994d3d8a17r116,lp994d3d8a17r104],[104,3120000000000,116930440016,158711848048,963014425912,2039222026080,3120000010400,828114712880,1380959196552,-609891044464,1832412816,354298306648,34603712104,6098277032,358081294896,2942288651,605553708600]⟩]
private theorem lp994d3d8a17k8:FQ.allOk 17 lp994d3d8a17c8=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c9:List FQ.C:=[⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r116,lp994d3d8a17r106],[6,180000000000,6745986924,9156452772,215457854238,190255228286,38454027630,180000000600,23887923410,47775848820,189788512738,-35186021796,105716124,20440286922,1996368006,50,2388792141]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r112],[120,3600000000000,134919738480,183129055440,2239191765440,3600000012000,546711237960,-703720435920,2114322480,39927360120,31631422123,3922888293940,2691958096810,1911033952800,910026965535,6016544396080,16144432697]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r113],[80,2400000000000,89946492320,122086036960,1062276305040,2400000008000,364474158640,-469146957280,1409548320,26618240080,15706137183,2399999760000,1417935301610,1274022635200,687406807175,3472881840820,16144432697]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r114],[120,3600000000000,134919738480,183129055440,1593414457560,3600000012000,546711237960,-703720435920,2114322480,39927360120,31631422123,3599999640000,2046180788930,1911033952800,910026965535,5047878434260,16144432697]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r115],[480,14400000000000,539678953920,732516221760,6050769176300,14400000048000,2186844951840,-2814881743680,8457289920,159709440480,94236823098,14399998560000,8184723155720,7644135811200,3801552189110,20191513737040,16144432697]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r118,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r116],[1040,31200000000000,1169304400160,1587118480480,13809591965520,31200000104000,4738164062320,-6098910444640,18324128160,346037121040,220324216076,31199996880000,18271714593960,16562294257600,8694122002820,44824575276720,16144432697]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r122,lp994d3d8a17r112,lp994d3d8a17r104],[2,60000000000,2248662308,3052150924,60085491791,36034309332,27254470000,60000000200,15925282940,55170566346,-11728673932,35238708,6813428974,665456002,80922779,715341468,12818009210]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r122,lp994d3d8a17r106],[2,60000000000,2248662308,3052150924,71819265746,63418382762,12818009210,60000000200,7962654470,15925282940,63262824246,-11728673932,35238708,6813428974,665456002,200,796264047]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r122,lp994d3d8a17r108],[20,600000000000,22486623080,30521509240,371818000015,315678488820,128180092100,159252809400,600000002000,159252829400,393749168360,-117286739320,352387080,68134289740,6654560020,2388792741,5573849729]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r122,lp994d3d8a17r80,lp994d3d8a17r113,lp994d3d8a17r104],[2,60000000000,2248662308,3052150924,17165003711,41561299360,60000000200,15925282940,26556907626,-11728673932,35238708,6813428974,665456002,80922779,6886178748,715341468,12818009210]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r122,lp994d3d8a17r114],[20,600000000000,22486623080,30521509240,499998092115,315678488820,159252809400,600000002000,159252829400,128180092100,393749168360,-117286739320,352387080,68134289740,6654560020,2388792741,5573849729]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r65,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r122,lp994d3d8a17r80,lp994d3d8a17r115,lp994d3d8a17r104],[38,1140000000000,42724583852,57990867556,789664687840,1140000003800,302580375860,153409223005,308251533809,-222844804708,669535452,129455150506,12643664038,2252874269,833181439990,2146024404,243542174990]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r65,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r79,lp994d3d8a17r122,lp994d3d8a17r80,lp994d3d8a17r116,lp994d3d8a17r104],[20,600000000000,22486623080,30521509240,415612993600,600000002000,159252829400,90342331810,175226744450,-117286739320,352387080,68134289740,6654560020,1524569258,419315276380,536506101,128180092100]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r79,lp994d3d8a17r97,lp994d3d8a17r122,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121],[80,2400000000000,89946492320,122086036960,898640500500,2400000008000,364474158640,-441874323190,1409548320,26618240080,5454526818,23668779653,2399999760000,1574996673440,1274022635200,1104653941645,3787004584480]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r105,lp994d3d8a17r74,lp994d3d8a17r123,lp994d3d8a17r100,lp994d3d8a17r124,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r101,lp994d3d8a17r70,lp994d3d8a17r71],[27,810000000000,30356941158,41204037474,217090738656,1407959630458,939845508196,3000,257989583028,7166377223,639057020631,3000,-122505202967,475722558,306972607839,810000002700,8983656027]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r125,lp994d3d8a17r58,lp994d3d8a17r126,lp994d3d8a17r100,lp994d3d8a17r124,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r127,lp994d3d8a17r128,lp994d3d8a17r79],[14,420000000000,15740636156,21365056468,614212029802,112016962762,1171700761784,18579494430,420000001400,37158988860,777270865462,14000,-137839214814,246670956,1370869995,9776829463,4658192014]⟩]
private theorem lp994d3d8a17k9:FQ.allOk 17 lp994d3d8a17c9=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c10:List FQ.C:=[⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r125,lp994d3d8a17r126,lp994d3d8a17r100,lp994d3d8a17r124,lp994d3d8a17r95,lp994d3d8a17r96,lp994d3d8a17r127,lp994d3d8a17r128,lp994d3d8a17r70,lp994d3d8a17r71],[14,420000000000,15740636156,21365056468,614212029802,112016962762,1171700761784,18579494430,37158988860,777270865462,14000,-137839214814,246670956,1370869995,9776829463,420000001400,4658192014]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r125,lp994d3d8a17r58,lp994d3d8a17r126,lp994d3d8a17r100,lp994d3d8a17r124,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r127,lp994d3d8a17r128,lp994d3d8a17r71],[14,420000000000,15740636156,21365056468,614212029802,112016962762,1171700761784,18579494430,420000001400,37158988860,777270865462,14000,-137839214814,246670956,1370869995,9776829463,4658192014]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r60,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r63,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r97,lp994d3d8a17r98,lp994d3d8a17r71],[12,360000000000,13491973848,18312905544,3563172180,96396164380,360000001200,236249501016,54671111796,12000,76063600520,95551685640,-125453097611,211432248,3185056988,284025355836,3992736012]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r97,lp994d3d8a17r101,lp994d3d8a17r103,lp994d3d8a17r71],[6,180000000000,6745986924,9156452772,146416237523,190255256286,180000000600,23887915410,47775848820,38454039630,189788520738,-35186019796,105716124,400,20440286922,2388792141,1996368006]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r63,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r97,lp994d3d8a17r111,lp994d3d8a17r71],[180,5400000000000,202379607720,274693583160,244114335865,253357084860,153402333780,5400000018000,2123615736060,820066856940,2533448530800,2699999730000,-1053389176310,3171483720,438295514,71006338959,59891040180]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r101,lp994d3d8a17r102,lp994d3d8a17r117,lp994d3d8a17r71],[2,60000000000,2248662308,3052150924,12099476221,31567848882,12818009210,3981317235,60000000200,15925282940,39374916836,-11728673932,35238708,6813428974,11943963705,796264247,665456002]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r131,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r97,lp994d3d8a17r101,lp994d3d8a17r118,lp994d3d8a17r80,lp994d3d8a17r71],[300,9000000000000,337299346200,457822638600,398057838995,9000000030000,5196174135810,2388792141000,2388792441000,1783246114735,-1597856762830,5285806200,32288865394,1022014346100,71006338959,6818695146270,99818400300]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r97,lp994d3d8a17r118,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r71],[300,9000000000000,337299346200,457822638600,3014870182080,9000000030000,1366778094900,-1597856762830,5285806200,32288865394,71006338959,8999999100000,5196174135810,4777584882000,4172038255735,12781140412620,99818400300]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r131,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r97,lp994d3d8a17r101,lp994d3d8a17r122,lp994d3d8a17r80,lp994d3d8a17r71],[80,2400000000000,89946492320,122086036960,208713468895,2400000008000,1574996673440,428297768705,637011317600,676356172940,-441874323190,1409548320,5454526818,272537158960,23668779653,1723643587060,26618240080]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r129,lp994d3d8a17r130,lp994d3d8a17r97,lp994d3d8a17r122,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r71],[80,2400000000000,89946492320,122086036960,898640500500,2400000008000,364474158640,-441874323190,1409548320,5454526818,23668779653,2399999760000,1574996673440,1274022635200,1104653941645,3787004584480,26618240080]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r125,lp994d3d8a17r58,lp994d3d8a17r126,lp994d3d8a17r100,lp994d3d8a17r124,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r127,lp994d3d8a17r128,lp994d3d8a17r71],[14,420000000000,15740636156,21365056468,614212029802,112016962762,1171700761784,18579494430,420000001400,37158988860,777270865462,14000,137839214814,246670956,1370869995,9776829463,4658192014]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r60,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r63,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r97,lp994d3d8a17r98,lp994d3d8a17r71],[12,360000000000,13491973848,18312905544,3563172180,96396164380,360000001200,236249501016,54671111796,12000,76063600520,95551685640,125453097611,211432248,3185056988,284025355836,3992736012]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r100,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r97,lp994d3d8a17r101,lp994d3d8a17r103,lp994d3d8a17r71],[6,180000000000,6745986924,9156452772,146416237523,190255256286,180000000600,23887915410,47775848820,38454039630,189788520738,35186019796,105716124,400,20440286922,2388792141,1996368006]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r63,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r97,lp994d3d8a17r111,lp994d3d8a17r71],[180,5400000000000,202379607720,274693583160,244114335865,253357084860,153402333780,5400000018000,2123615736060,820066856940,2533448530800,2699999730000,1053389176310,3171483720,438295514,71006338959,59891040180]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r93,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r74,lp994d3d8a17r100,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r101,lp994d3d8a17r102,lp994d3d8a17r117,lp994d3d8a17r71],[2,60000000000,2248662308,3052150924,12099476221,31567848882,12818009210,3981317235,60000000200,15925282940,39374916836,11728673932,35238708,6813428974,11943963705,796264247,665456002]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r93,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r131,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r97,lp994d3d8a17r101,lp994d3d8a17r118,lp994d3d8a17r80,lp994d3d8a17r71],[300,9000000000000,337299346200,457822638600,398057838995,9000000030000,5196174135810,2388792141000,2388792441000,1783246114735,1597856762830,5285806200,32288865394,1022014346100,71006338959,6818695146270,99818400300]⟩]
private theorem lp994d3d8a17k10:FQ.allOk 17 lp994d3d8a17c10=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c11:List FQ.C:=[⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r97,lp994d3d8a17r118,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r71],[300,9000000000000,337299346200,457822638600,3014870182080,9000000030000,1366778094900,1597856762830,5285806200,32288865394,71006338959,8999999100000,5196174135810,4777584882000,4172038255735,12781140412620,99818400300]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r99,lp994d3d8a17r58,lp994d3d8a17r94,lp994d3d8a17r131,lp994d3d8a17r74,lp994d3d8a17r90,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r97,lp994d3d8a17r101,lp994d3d8a17r122,lp994d3d8a17r80,lp994d3d8a17r71],[80,2400000000000,89946492320,122086036960,208713468895,2400000008000,1574996673440,428297768705,637011317600,676356172940,441874323190,1409548320,5454526818,272537158960,23668779653,1723643587060,26618240080]⟩,⟨[lp994d3d8a17r55,lp994d3d8a17r56,lp994d3d8a17r72,lp994d3d8a17r88,lp994d3d8a17r15,lp994d3d8a17r58,lp994d3d8a17r60,lp994d3d8a17r132,lp994d3d8a17r133,lp994d3d8a17r97,lp994d3d8a17r122,lp994d3d8a17r24,lp994d3d8a17r120,lp994d3d8a17r84,lp994d3d8a17r85,lp994d3d8a17r121,lp994d3d8a17r71],[80,2400000000000,89946492320,122086036960,898640500500,2400000008000,364474158640,441874323190,1409548320,5454526818,23668779653,2399999760000,1574996673440,1274022635200,1104653941645,3787004584480,26618240080]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r139,lp994d3d8a17r68,lp994d3d8a17r140],[6,6745986924,9058293998,99671813108,15486989426,15486989426,180000000600,4777585482,27335561898,40880573844,180000000000,316727138902,77171450452,-3554599673,105716124,111038687066,9156452772,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r137,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r139,lp994d3d8a17r142,lp994d3d8a17r143,lp994d3d8a17r140],[6,6745986924,9156452772,9058293998,99671813108,15486989426,15486989426,180000000600,4777585482,27335561898,40880573844,77171450452,-3554599673,105716124,111038687066,316727138902,-180000000000,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r137,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r139,lp994d3d8a17r144,lp994d3d8a17r145,lp994d3d8a17r140],[6,6745986924,9156452772,9058293998,99671813108,15486989426,15486989426,180000000600,4777585482,27335561898,40880573844,77171450452,-3554599673,105716124,111038687066,-256727138902,60000000000,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r146,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r137,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r139,lp994d3d8a17r147,lp994d3d8a17r148,lp994d3d8a17r140],[6,6745986924,9156452772,108730107106,15486989426,15486989426,180000000600,4777585482,9058293998,27335561898,31822279846,86229744450,-3554599673,105716124,111038687066,136727138902,180000000000,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r149,lp994d3d8a17r150,lp994d3d8a17r151,lp994d3d8a17r67,lp994d3d8a17r140],[6,9156452772,9058293998,210710500174,15486989426,15486989426,180000000600,4777585482,27335561898,40880573844,180000000000,205688451836,77171450452,111038687066,3871748045,105716124,6745986924,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r137,lp994d3d8a17r152,lp994d3d8a17r153,lp994d3d8a17r154,lp994d3d8a17r155,lp994d3d8a17r156,lp994d3d8a17r157,lp994d3d8a17r158,lp994d3d8a17r24,lp994d3d8a17r84,lp994d3d8a17r159],[1,30000000000,68040404728,30000000100,796264247,4555926983,38040401728,-7532062924,14225039205,1124331154,1526075462,17619354,332728001,7743494713,-8040404728,15925282940,23668777653]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r41,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r146,lp994d3d8a17r74,lp994d3d8a17r137,lp994d3d8a17r160,lp994d3d8a17r153,lp994d3d8a17r154,lp994d3d8a17r155,lp994d3d8a17r156,lp994d3d8a17r157,lp994d3d8a17r161,lp994d3d8a17r162],[6,180000000000,261202779050,40333109963,40333109963,180000000600,4777585482,40880573844,27335561898,86229744450,48410144187,85350235230,6745986924,9156452772,105716124,1996368006,184294951790,35473842382]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r137,lp994d3d8a17r152,lp994d3d8a17r153,lp994d3d8a17r154,lp994d3d8a17r155,lp994d3d8a17r156,lp994d3d8a17r157,lp994d3d8a17r161,lp994d3d8a17r163],[4,120000000000,151041676447,8814943951,8814943951,120000000400,3185056988,18223707932,27253715896,57486496300,64546858916,56900156820,4497324616,6104301848,70477416,1330912004,72516075711,77045222710]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r75,lp994d3d8a17r62,lp994d3d8a17r137,lp994d3d8a17r153,lp994d3d8a17r164,lp994d3d8a17r165,lp994d3d8a17r156,lp994d3d8a17r166],[1,30000000000,1354068960,35274063402,211431789,211431789,30000000100,796264247,4555926983,7320631135,7109199346,16136714729,29154269844,14225039205,1124331154,1526075462,17619354,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r41,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r137,lp994d3d8a17r153,lp994d3d8a17r167,lp994d3d8a17r68,lp994d3d8a17r168,lp994d3d8a17r169,lp994d3d8a17r170,lp994d3d8a17r84,lp994d3d8a17r171],[3,90000000000,3372993462,130601389525,44371627075,44371627075,90000000300,2388792741,13667780949,43114872225,42675117615,-10934332927,4578226386,52858062,998184003,92147475895,47775848820,109884397086]⟩]
private theorem lp994d3d8a17k11:FQ.allOk 17 lp994d3d8a17c11=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c12:List FQ.C:=[⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r172,lp994d3d8a17r61,lp994d3d8a17r89,lp994d3d8a17r173,lp994d3d8a17r75,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r174,lp994d3d8a17r139,lp994d3d8a17r175],[4,4497324616,6104301848,82811380246,120000000400,3185056529,18223707932,459,29786344759,62513490782,459,30973984360,120000000000,190502103028,57486496759,70477416,63701129924,1330912004]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r177,lp994d3d8a17r174,lp994d3d8a17r178,lp994d3d8a17r175],[15,16864967310,22891131930,176588819387,206275135444,132490885729,94236817098,94236817098,450000001500,11943963705,68338904745,34067144870,450000000000,569740473123,38985541738,18080301654,264290310,166558030599,4990920015]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r178,lp994d3d8a17r68,lp994d3d8a17r140],[15,16864967310,215574361125,167289593706,6573728092,86931615899,94236817098,94236817098,450000001500,11943963705,68338904745,79626414700,450000000000,569740473123,18873172584,264290310,166558030599,22891131930,4990920015]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r178,lp994d3d8a17r142,lp994d3d8a17r143,lp994d3d8a17r140],[15,16864967310,22891131930,215574361125,167289593706,6573728092,86931615899,94236817098,94236817098,450000001500,11943963705,68338904745,79626414700,18873172584,264290310,166558030599,569740473123,-450000000000,4990920015]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r178,lp994d3d8a17r144,lp994d3d8a17r145,lp994d3d8a17r140],[15,16864967310,22891131930,215574361125,167289593706,6573728092,86931615899,94236817098,94236817098,450000001500,11943963705,68338904745,79626414700,18873172584,264290310,166558030599,-419740473123,150000000000,4990920015]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r95,lp994d3d8a17r138,lp994d3d8a17r178,lp994d3d8a17r147,lp994d3d8a17r148,lp994d3d8a17r140],[15,16864967310,22891131930,215574361125,167289593706,6573728092,86931615899,94236817098,94236817098,450000001500,11943963705,68338904745,79626414700,18873172584,264290310,166558030599,119740473123,450000000000,4990920015]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r172,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r149,lp994d3d8a17r179,lp994d3d8a17r180,lp994d3d8a17r151,lp994d3d8a17r132,lp994d3d8a17r140],[1,1124331154,1526075462,30094907863,30000000100,796264247,4555926983,4424636233,796264247,30000000000,18903978549,24779096520,3129017754,9611208198,17298665677,17619354,3528402287,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r172,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r149,lp994d3d8a17r179,lp994d3d8a17r180,lp994d3d8a17r181,lp994d3d8a17r79,lp994d3d8a17r140],[1,1124331154,1526075462,30094907863,30000000100,796264247,4555926983,4424636233,796264247,30000000000,18903978549,24779096520,3129017754,9611208198,17298665677,3475544225,17619354,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r172,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r149,lp994d3d8a17r179,lp994d3d8a17r180,lp994d3d8a17r182,lp994d3d8a17r138,lp994d3d8a17r140],[1,1124331154,1526075462,30094907863,30000000100,796264247,4555926983,4424636233,796264247,30000000000,18903978549,24779096520,3129017754,9611208198,17298665677,3475544225,17619354,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r146,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r152,lp994d3d8a17r67,lp994d3d8a17r183,lp994d3d8a17r184,lp994d3d8a17r185,lp994d3d8a17r186,lp994d3d8a17r169],[6,180000000000,108730107106,15486989426,15486989426,180000000600,4777585482,9058293998,27335561898,31822279846,136727138902,86229744450,-14218398692,6745986924,9156452772,105716124,55519343533,55519343533,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r146,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r152,lp994d3d8a17r154,lp994d3d8a17r68,lp994d3d8a17r187,lp994d3d8a17r185,lp994d3d8a17r188,lp994d3d8a17r189],[6,180000000000,108730107106,15486989426,15486989426,180000000600,4777585482,9058293998,27335561898,31822279846,136727138902,86229744450,-14218398692,6745986924,9156452772,105716124,55519343533,55519343533,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r152,lp994d3d8a17r153,lp994d3d8a17r154,lp994d3d8a17r155,lp994d3d8a17r156,lp994d3d8a17r185,lp994d3d8a17r190,lp994d3d8a17r157,lp994d3d8a17r158,lp994d3d8a17r80,lp994d3d8a17r101],[2,60000000000,28743248150,12662450694,60000000200,1592528494,15925282940,-15064125848,28450078410,2248662308,3052150924,35238708,23668777653,23668777653,665456002,15486989426,59999994000,6813428974]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r41,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r173,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r191,lp994d3d8a17r192,lp994d3d8a17r193,lp994d3d8a17r129,lp994d3d8a17r67,lp994d3d8a17r194,lp994d3d8a17r140],[6,180000000000,9156452772,353350254945,167263872097,10222636203,180000000600,4777585482,27335561898,13626857948,98944716560,164750362397,78520617947,127621318277,-92147475895,33073532689,6745986924,105716124,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r191,lp994d3d8a17r193,lp994d3d8a17r195,lp994d3d8a17r71,lp994d3d8a17r189,lp994d3d8a17r196],[48,1440000000000,53967895392,73251622176,1012431700208,282914520028,909406793292,1440000004800,38220683856,218684495184,254804527040,1302043005588,378813442584,454703396646,-992422443714,136966943235,845728992,15970944048,765727909662]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r195,lp994d3d8a17r71,lp994d3d8a17r189,lp994d3d8a17r197],[18,540000000000,20237960772,27469358316,264902937556,618504642574,60087826226,60087826226,540000001800,14332756446,82006685694,40880573844,258768067252,-40880573844,174289558002,-3850370045,317148372,5989104018,264981771458]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r74,lp994d3d8a17r173,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r191,lp994d3d8a17r193,lp994d3d8a17r198,lp994d3d8a17r67,lp994d3d8a17r183,lp994d3d8a17r199,lp994d3d8a17r157],[10,300000000000,206053136744,49189499810,125649089464,300000001000,7962642470,38254068631,7305201199,48214142334,79826982082,487648738,62824544732,-111038687066,12582115056,11243311540,15260754620,176193540,3327280010]⟩]
private theorem lp994d3d8a17k12:FQ.allOk 18 lp994d3d8a17c12=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c13:List FQ.C:=[⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r191,lp994d3d8a17r193,lp994d3d8a17r167,lp994d3d8a17r68,lp994d3d8a17r168,lp994d3d8a17r169,lp994d3d8a17r200],[6,180000000000,6745986924,381796599080,99174974142,177486508300,180000000600,4777585482,27335561898,31850565880,354187353114,174972998600,88743254150,-219768794172,33073532689,9156452772,105716124,1996368006,255242636554]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r167,lp994d3d8a17r68,lp994d3d8a17r168,lp994d3d8a17r169,lp994d3d8a17r170,lp994d3d8a17r80,lp994d3d8a17r84,lp994d3d8a17r201],[1,30000000000,1124331154,14371624075,30000003000,30000000100,796264247,4555926983,7743494713,29712028631,-1883015731,1526075462,17619354,332728001,31412272366,29999997000,15925282940,7743494713]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r70,lp994d3d8a17r193,lp994d3d8a17r167,lp994d3d8a17r68,lp994d3d8a17r168,lp994d3d8a17r169,lp994d3d8a17r80,lp994d3d8a17r84,lp994d3d8a17r202,lp994d3d8a17r203],[4,120000000000,4497324616,57486496300,120000012000,120000000400,3185056988,18223707932,6800974940,-31850565880,8174073259,6104301848,70477416,1330912004,119999988000,63701131760,31850565880,62824544732]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r146,lp994d3d8a17r70,lp994d3d8a17r193,lp994d3d8a17r167,lp994d3d8a17r68,lp994d3d8a17r168,lp994d3d8a17r169,lp994d3d8a17r80,lp994d3d8a17r204,lp994d3d8a17r205],[5,150000000000,5621655770,71858120375,55763197902,31412272366,31412272366,150000000500,3981321235,79626414700,39913491041,-55519343533,6291057528,7630377310,88096770,1663640005,24350895536,22779634915,55519343533]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r70,lp994d3d8a17r137,lp994d3d8a17r193,lp994d3d8a17r167,lp994d3d8a17r68,lp994d3d8a17r168,lp994d3d8a17r169,lp994d3d8a17r24,lp994d3d8a17r206,lp994d3d8a17r84],[5,150000000000,5621655770,127621318277,31412272366,31412272366,150000000500,3981321235,22779634915,39913491041,71858120375,-55519343533,6291057528,7630377310,88096770,1663640005,-47507224839,-55519343533,79626414700]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r208,lp994d3d8a17r153,lp994d3d8a17r209,lp994d3d8a17r67,lp994d3d8a17r79,lp994d3d8a17r210,lp994d3d8a17r211,lp994d3d8a17r140],[14,420000000000,21365056468,263247019364,364801484892,420000001400,37158988860,234205013700,240510798724,740111904602,37158988860,717331163178,-137839214814,15740636156,246670956,1370869995,9776829463,4658192014]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r212,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r70,lp994d3d8a17r207,lp994d3d8a17r208,lp994d3d8a17r209,lp994d3d8a17r67,lp994d3d8a17r79,lp994d3d8a17r101,lp994d3d8a17r140,lp994d3d8a17r213,lp994d3d8a17r214],[3,90000000000,4578226386,43622304529,2921945556,66769524861,90000000300,23887924410,46350915533,22256508287,23230484139,-5649047193,3372993462,52858062,10220143461,998184003,108993685041,2388792741]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r137,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r209,lp994d3d8a17r67,lp994d3d8a17r79,lp994d3d8a17r101,lp994d3d8a17r215,lp994d3d8a17r216,lp994d3d8a17r140,lp994d3d8a17r217,lp994d3d8a17r80,lp994d3d8a17r218],[62,1860000000000,94616678644,1860000006200,493683771140,672470034630,1747471086478,4376894603666,-719716075472,69708531548,1092399948,211216298194,1144501986328,60296910015,20629136062,925931328308,1187529779370,71225436716]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r209,lp994d3d8a17r67,lp994d3d8a17r79,lp994d3d8a17r101,lp994d3d8a17r215,lp994d3d8a17r140,lp994d3d8a17r217,lp994d3d8a17r80,lp994d3d8a17r219],[2,60000000000,3052150924,60593814030,60000006000,60000000200,15925282940,7743494713,43937067836,-3766031462,2248662308,35238708,6813428974,7743494713,665456002,39594060593,59999994000,1592528494]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r60,lp994d3d8a17r137,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r209,lp994d3d8a17r67,lp994d3d8a17r79,lp994d3d8a17r216,lp994d3d8a17r140,lp994d3d8a17r217,lp994d3d8a17r24,lp994d3d8a17r206,lp994d3d8a17r84],[2,60000000000,3052150924,149975270388,60000000200,9111853966,123418362762,47337559306,123125197022,-11728673932,2248662308,35238708,796264247,665456002,94675114612,-63418368762,39374916836,31850565880]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r220,lp994d3d8a17r153,lp994d3d8a17r209,lp994d3d8a17r67,lp994d3d8a17r79,lp994d3d8a17r101,lp994d3d8a17r221,lp994d3d8a17r222,lp994d3d8a17r80,lp994d3d8a17r140],[18,540000000000,27469358316,8444968162,540000001800,143327546460,213676400148,569365418214,36000,540076085526,-105558065388,20237960772,317148372,61320860766,61903525526,7166378223,745231035986,5989104018]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r209,lp994d3d8a17r67,lp994d3d8a17r79,lp994d3d8a17r101,lp994d3d8a17r223,lp994d3d8a17r224,lp994d3d8a17r140],[1,30000000000,1526075462,22487748746,24184858425,30000000100,7962641470,54184855425,22487769746,63481990003,51237940227,-9845658201,1124331154,17619354,3406714487,7962640470,796264247,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r208,lp994d3d8a17r153,lp994d3d8a17r182,lp994d3d8a17r225,lp994d3d8a17r210,lp994d3d8a17r211,lp994d3d8a17r140],[14,420000000000,15740636156,21365056468,263247019364,364801484892,420000001400,37158988860,234205013700,240510798724,740111904602,37158988860,717331163178,137839214814,246670956,1370869995,9776829463,4658192014]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r193,lp994d3d8a17r208,lp994d3d8a17r153,lp994d3d8a17r182,lp994d3d8a17r225,lp994d3d8a17r101,lp994d3d8a17r215,lp994d3d8a17r216,lp994d3d8a17r140],[6,180000000000,6745986924,9156452772,62780108554,8445244162,104901932864,180000000600,47775848820,47337563306,71225478716,180025361842,35186021796,105716124,20440286922,23449635896,2388792741,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r220,lp994d3d8a17r153,lp994d3d8a17r182,lp994d3d8a17r225,lp994d3d8a17r101,lp994d3d8a17r221,lp994d3d8a17r222,lp994d3d8a17r80,lp994d3d8a17r140],[18,540000000000,20237960772,27469358316,8444968162,540000001800,143327546460,213676400148,569365418214,36000,540076085526,105558065388,317148372,61320860766,61903525526,7166378223,745231035986,5989104018]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r182,lp994d3d8a17r225,lp994d3d8a17r101,lp994d3d8a17r223,lp994d3d8a17r224,lp994d3d8a17r140],[1,30000000000,1124331154,1526075462,22487748746,24184858425,30000000100,7962641470,54184855425,22487769746,63481990003,51237940227,9845658201,17619354,3406714487,7962640470,796264247,332728001]⟩]
private theorem lp994d3d8a17k13:FQ.allOk 18 lp994d3d8a17c13=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c14:List FQ.C:=[⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r208,lp994d3d8a17r153,lp994d3d8a17r138,lp994d3d8a17r226,lp994d3d8a17r210,lp994d3d8a17r211,lp994d3d8a17r140],[14,420000000000,15740636156,21365056468,263247019364,364801484892,420000001400,37158988860,234205013700,240510798724,740111904602,37158988860,717331163178,246670956,137839214814,1370869995,9776829463,4658192014]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r193,lp994d3d8a17r208,lp994d3d8a17r153,lp994d3d8a17r138,lp994d3d8a17r226,lp994d3d8a17r101,lp994d3d8a17r215,lp994d3d8a17r216,lp994d3d8a17r140],[6,180000000000,6745986924,9156452772,62780108554,8445244162,104901932864,180000000600,47775848820,47337563306,71225478716,180025361842,105716124,35186021796,20440286922,23449635896,2388792741,1996368006]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r15,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r220,lp994d3d8a17r153,lp994d3d8a17r138,lp994d3d8a17r226,lp994d3d8a17r101,lp994d3d8a17r221,lp994d3d8a17r222,lp994d3d8a17r80,lp994d3d8a17r140],[18,540000000000,20237960772,27469358316,8444968162,540000001800,143327546460,213676400148,569365418214,36000,540076085526,317148372,105558065388,61320860766,61903525526,7166378223,745231035986,5989104018]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r41,lp994d3d8a17r66,lp994d3d8a17r74,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r193,lp994d3d8a17r153,lp994d3d8a17r138,lp994d3d8a17r226,lp994d3d8a17r101,lp994d3d8a17r223,lp994d3d8a17r224,lp994d3d8a17r140],[1,30000000000,1124331154,1526075462,22487748746,24184858425,30000000100,7962641470,54184855425,22487769746,63481990003,51237940227,17619354,9845658201,3406714487,7962640470,796264247,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r191,lp994d3d8a17r193,lp994d3d8a17r227,lp994d3d8a17r143,lp994d3d8a17r199,lp994d3d8a17r228],[1,1124331154,1526075462,11378429300,17501065037,7532062924,30000000100,796264247,4555926983,2313594277,6079625739,8856245413,2097019176,3766031462,-3554599673,-31272236845,-30000000000,17619354,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r191,lp994d3d8a17r193,lp994d3d8a17r144,lp994d3d8a17r145,lp994d3d8a17r199,lp994d3d8a17r228],[1,1124331154,1526075462,11378429300,17501065037,7532062924,30000000100,796264247,4555926983,2313594277,6079625739,8856245413,2097019176,3766031462,-3554599673,-21272236845,10000000000,17619354,332728001]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r78,lp994d3d8a17r141,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r207,lp994d3d8a17r191,lp994d3d8a17r193,lp994d3d8a17r147,lp994d3d8a17r148,lp994d3d8a17r199,lp994d3d8a17r228],[1,1124331154,1526075462,11378429300,17501065037,7532062924,30000000100,796264247,4555926983,2313594277,6079625739,8856245413,2097019176,3766031462,-3554599673,1272236845,30000000000,17619354,332728001]⟩]
private theorem lp994d3d8a17k14:FQ.allOk 18 lp994d3d8a17c14=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c15:List FQ.C:=[⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r70,lp994d3d8a17r160,lp994d3d8a17r67,lp994d3d8a17r183,lp994d3d8a17r184,lp994d3d8a17r229,lp994d3d8a17r230,lp994d3d8a17r169],[60,1800000000000,862297444500,669158374824,26294912368,347726463596,225961887720,225961887720,1800000006000,47775854820,273355618980,318505658800,478961892492,150985380672,67459869240,91564527720,1057161240,166558030599,166558030599,19963680060]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r70,lp994d3d8a17r160,lp994d3d8a17r154,lp994d3d8a17r68,lp994d3d8a17r187,lp994d3d8a17r229,lp994d3d8a17r231,lp994d3d8a17r189],[60,1800000000000,862297444500,669158374824,26294912368,347726463596,225961887720,225961887720,1800000006000,47775854820,273355618980,318505658800,478961892492,150985380672,67459869240,91564527720,1057161240,166558030599,166558030599,19963680060]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r70,lp994d3d8a17r160,lp994d3d8a17r154,lp994d3d8a17r155,lp994d3d8a17r156,lp994d3d8a17r229,lp994d3d8a17r232,lp994d3d8a17r157],[60,1800000000000,862297444500,669158374824,26294912368,347726463596,225961887720,225961887720,1800000006000,47775854820,273355618980,318505658800,478961892492,150985380672,67459869240,91564527720,1057161240,166558030599,166558030599,19963680060]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r146,lp994d3d8a17r173,lp994d3d8a17r137,lp994d3d8a17r152,lp994d3d8a17r153,lp994d3d8a17r154,lp994d3d8a17r155,lp994d3d8a17r156,lp994d3d8a17r233,lp994d3d8a17r234,lp994d3d8a17r157,lp994d3d8a17r158,lp994d3d8a17r80,lp994d3d8a17r210],[18,540000000000,213193845191,540000001800,9776829463,172756918345,22779634915,68275023074,-317814211952,256050705690,20237960772,27469358316,317148372,304137538537,304137538537,5989104018,412738523814,448945288011,4555926983]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r56,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r235,lp994d3d8a17r70,lp994d3d8a17r160,lp994d3d8a17r236,lp994d3d8a17r237,lp994d3d8a17r238,lp994d3d8a17r156,lp994d3d8a17r229,lp994d3d8a17r166],[12,360000000000,172459488900,133366283265,67846584882,45192377544,45192377544,360000001200,9555170964,54671123796,59372932686,6492298611,83738564676,28188107164,3552546241,13491973848,18312905544,211432248,31804879392,3992736012]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r74,lp994d3d8a17r89,lp994d3d8a17r136,lp994d3d8a17r137,lp994d3d8a17r152,lp994d3d8a17r239,lp994d3d8a17r240,lp994d3d8a17r142,lp994d3d8a17r241,lp994d3d8a17r242,lp994d3d8a17r185,lp994d3d8a17r190,lp994d3d8a17r233],[6,9058293998,99671813108,15486989426,15486989426,180000000600,4777585482,27335561898,40880573844,180000000000,77171450452,-14218398692,6745986924,9156452772,175499061090,1996368006,105716124,55202195161,35307019453,317148372]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r75,lp994d3d8a17r62,lp994d3d8a17r136,lp994d3d8a17r137,lp994d3d8a17r240,lp994d3d8a17r142,lp994d3d8a17r241,lp994d3d8a17r242,lp994d3d8a17r243,lp994d3d8a17r244,lp994d3d8a17r233],[1,1248352836,35274063402,211431789,211431789,30000000100,796264247,4555926983,7214915011,7109199346,16030998605,30000000000,29154269844,1526075462,29249843515,332728001,17619354,1124331154,2191531464,52858062]⟩]
private theorem lp994d3d8a17k15:FQ.allOk 19 lp994d3d8a17c15=true:=by decide +kernel
@[reducible] private noncomputable def lp994d3d8a17c16:List FQ.C:=[⟨[lp994d3d8a17r134,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r41,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r152,lp994d3d8a17r183,lp994d3d8a17r237,lp994d3d8a17r238,lp994d3d8a17r142,lp994d3d8a17r245,lp994d3d8a17r246,lp994d3d8a17r229,lp994d3d8a17r247],[60,862297444500,669158374824,26294912368,347726463596,376947268392,376947268392,1800000006000,47775854820,273355618980,318505658800,1800000000000,301970761344,35565210201,67459869240,55999317519,2278961892492,19963680060,1057161240,163386546879,3171483720]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r152,lp994d3d8a17r237,lp994d3d8a17r238,lp994d3d8a17r248,lp994d3d8a17r142,lp994d3d8a17r245,lp994d3d8a17r246,lp994d3d8a17r229,lp994d3d8a17r249],[14,201202737050,146652898072,54077458204,83212334598,83212334598,420000001400,11147699458,63782977762,38497897664,87150619608,420000000000,60975788260,15740636156,10249999269,11115057199,550725887022,4658192014,246670956,35307019453,11855070067]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r176,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r152,lp994d3d8a17r238,lp994d3d8a17r250,lp994d3d8a17r248,lp994d3d8a17r142,lp994d3d8a17r245,lp994d3d8a17r246,lp994d3d8a17r233,lp994d3d8a17r247],[14,201202737050,146652898072,54077458204,83212334598,83212334598,420000001400,11147699458,63782977762,38497897664,87150619608,420000000000,60975788260,2538686039,15740636156,18826370429,550725887022,4658192014,246670956,11855070067,35307019453]⟩,⟨[lp994d3d8a17r134,lp994d3d8a17r57,lp994d3d8a17r15,lp994d3d8a17r176,lp994d3d8a17r251,lp994d3d8a17r26,lp994d3d8a17r135,lp994d3d8a17r66,lp994d3d8a17r59,lp994d3d8a17r60,lp994d3d8a17r61,lp994d3d8a17r173,lp994d3d8a17r136,lp994d3d8a17r152,lp994d3d8a17r237,lp994d3d8a17r238,lp994d3d8a17r142,lp994d3d8a17r252,lp994d3d8a17r242,lp994d3d8a17r253,lp994d3d8a17r229],[3,43114872225,34330348725,5032999052,1454049973,15648453479,15648453479,90000000300,2388792741,13667780949,34442682432,27406177084,90000000000,14516918078,3372993462,4578226386,120188706681,998184003,52858062,1996368006,8109794034]⟩]
private theorem lp994d3d8a17k16:FQ.allOk 20 lp994d3d8a17c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x359:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,7532062924,16136714729,-15628380925,-211431789,0,30000000000,30000005000,796264247,4555926983,-14225039205,30000000100,1124331154,1526075462,17619354⟩ 332728001:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp994d3d8a17k6 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr kz hz.hw z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp994d3d8a17k6 1 ζ h.q.hc h.q.he.1 h.q.hi h.pay.pos h.pay.pole.1 un ue ezr kz hz.hw z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases fee73 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 lp994d3d8a17k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x1 d2x0 d3x1
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x2 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.floor ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 ut ez ezr erz hz.hw z0x0 z0x1 d1x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x2 d3x3
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d3x3 d4x0 d4x1 d4x5 ve vr d5x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d3x3 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp994d3d8a17k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp994d3d8a17k2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d1x1 d2x0 d3x3 d4x0 d4x1 d4x5 ve vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.floor ut rb erz az z0x0 z0x1 d0x0 d1x1 d1x2
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d0x2 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha av erz az z0x0 z0x1 d0x2 d1x1 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp994d3d8a17k4 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d1x1 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp994d3d8a17k4 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz av erz az z0x0 z0x1 d1x1 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp994d3d8a17k3 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp994d3d8a17k6 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hK h.cz h.pay.pos ut uk kwz z0x1 d0x1 d0x2 d1x0 d2x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp994d3d8a17k6 3 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp994d3d8a17k6 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d1x5 ve d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp994d3d8a17k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp994d3d8a17k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 0 ζ h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un uv av uk cm hg ie z0x1 d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 3 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp994d3d8a17k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 6 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp994d3d8a17k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp994d3d8a17k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 7 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp994d3d8a17k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp994d3d8a17k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 6 ζ h.q.hL h.q.hX h.q.hi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 7 ζ h.q.hL h.q.hX h.q.hi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 8 ζ h.q.hL h.q.hX h.q.hi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1 d0x1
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
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp994d3d8a17k15 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 9 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp994d3d8a17k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp994d3d8a17k15 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp994d3d8a17k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp994d3d8a17k15 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      rcases step53 w (42) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 11 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp994d3d8a17k15 3 ζ h.q.hc h.q.he.1 h.cz h.pay.pos um av ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x2
       ·have vr:=hv d5x0
        rcases splitGap53 h.q.hp (by decide) (31) with d6x0|d6x0
        ·exact False.elim (FQ.f6 lp994d3d8a17k3 1 h.q.he.2 h.q.hv.2 d0x0 d1x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 8 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d5x5 d6x0
      ·rcases step53 k (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hs g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp994d3d8a17k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp994d3d8a17k15 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur hg hs rv lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue ie g0x0 wax0 wax1 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp994d3d8a17k16 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp994d3d8a17k16 1 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp994d3d8a17k16 2 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk xmu2 lmu xmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp994d3d8a17k15 5 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp994d3d8a17k16 3 ζ h.q.he.1 h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp994d3d8a17k15 6 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue cm ie xmu2 g0x0 y2 y d1x0 d1x1 d2x0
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
   ·exact False.elim (FQ.f8 lp994d3d8a17k4 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp994d3d8a17k4 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 d0x1 d1x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k12 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg ie la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 wax2 d0x2 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
        ·rcases step53 k (83) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp994d3d8a17k11 12 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x1 d2x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·rcases step53 p (373) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp994d3d8a17k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.cz ut hg lm high.w2 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (399) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 7 ζ h.q.hc h.q.hX h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 9 ζ h.q.hc h.q.hX h.q.hi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 10 ζ h.q.hc h.q.hX h.q.hi h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x2
     ·exact False.elim (FQ.f6 lp994d3d8a17k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz ut lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp994d3d8a17k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp994d3d8a17k0 1 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz ut lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp994d3d8a17k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp994d3d8a17k14 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie lm la high.eq g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x359
