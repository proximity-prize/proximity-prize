import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofG12863x116
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp77ac2e3b37r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp77ac2e3b37r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp77ac2e3b37r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp77ac2e3b37r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp77ac2e3b37r4:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp77ac2e3b37r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp77ac2e3b37r6:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def lp77ac2e3b37r7:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def lp77ac2e3b37r8:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def lp77ac2e3b37r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp77ac2e3b37r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp77ac2e3b37r11:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp77ac2e3b37r12:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def lp77ac2e3b37r13:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def lp77ac2e3b37r14:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp77ac2e3b37r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (2) (.k 128))
private noncomputable def lp77ac2e3b37r16:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def lp77ac2e3b37r17:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp77ac2e3b37r18:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def lp77ac2e3b37r19:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def lp77ac2e3b37r20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp77ac2e3b37r21:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp77ac2e3b37r22:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp77ac2e3b37r23:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp77ac2e3b37r24:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp77ac2e3b37r25:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp77ac2e3b37r26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp77ac2e3b37r27:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp77ac2e3b37r28:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp77ac2e3b37r29:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp77ac2e3b37r30:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp77ac2e3b37r31:FQ.R:=.le (.v 3) (.k 85)
private noncomputable def lp77ac2e3b37r32:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp77ac2e3b37r33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp77ac2e3b37r34:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp77ac2e3b37r35:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp77ac2e3b37r36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp77ac2e3b37r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp77ac2e3b37r38:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp77ac2e3b37r39:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp77ac2e3b37r40:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def lp77ac2e3b37r41:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp77ac2e3b37r42:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp77ac2e3b37r43:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp77ac2e3b37r44:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp77ac2e3b37r45:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp77ac2e3b37r46:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp77ac2e3b37r47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp77ac2e3b37r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp77ac2e3b37r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp77ac2e3b37r50:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1000003000) (.sub (.v 0) (.v 1))) (.mul (979067899) (.v 1))) (.mul (-939808584) (.v 2))) (.mul (313045910) (.v 3))) (.mul (454590467) (.sub (.v 4) (.v 5)))) (.mul (-304331913) (.v 6))) (.mul (-48861516) (.sub (.v 7) (.v 5)))) (.mul (118939880) (.v 8))) (.mul (13957234) (.v 9))) (.mul (970486852) (.v 10))) (.mul (69107540) (.v 11))) (.mul (29721463) (.v 12))) (.mul (25637148) (.v 13))) (.mul (4071793) (.v 14))) (.mul (11517907) (.v 15))) (.k 0)
private noncomputable def lp77ac2e3b37r51:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp77ac2e3b37r52:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp77ac2e3b37r53:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp77ac2e3b37r54:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp77ac2e3b37r55:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp77ac2e3b37r56:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp77ac2e3b37r57:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp77ac2e3b37r58:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp77ac2e3b37r59:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp77ac2e3b37r60:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp77ac2e3b37r61:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp77ac2e3b37r62:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp77ac2e3b37r63:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp77ac2e3b37r64:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp77ac2e3b37r65:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp77ac2e3b37r66:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp77ac2e3b37r67:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r68:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp77ac2e3b37r69:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp77ac2e3b37r70:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp77ac2e3b37r71:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp77ac2e3b37r72:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp77ac2e3b37r73:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp77ac2e3b37r74:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp77ac2e3b37r75:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp77ac2e3b37r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def lp77ac2e3b37r77:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def lp77ac2e3b37r78:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp77ac2e3b37r79:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp77ac2e3b37r80:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp77ac2e3b37r81:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r82:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp77ac2e3b37r83:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp77ac2e3b37r84:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp77ac2e3b37r85:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp77ac2e3b37r86:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp77ac2e3b37r87:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp77ac2e3b37r88:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp77ac2e3b37r89:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp77ac2e3b37r90:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp77ac2e3b37r91:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp77ac2e3b37r92:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp77ac2e3b37r93:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def lp77ac2e3b37r94:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp77ac2e3b37r95:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp77ac2e3b37r96:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp77ac2e3b37r97:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp77ac2e3b37r98:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp77ac2e3b37r99:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp77ac2e3b37r100:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp77ac2e3b37r101:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp77ac2e3b37r102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp77ac2e3b37r103:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp77ac2e3b37r104:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp77ac2e3b37r105:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp77ac2e3b37r106:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp77ac2e3b37r107:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp77ac2e3b37r108:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp77ac2e3b37r109:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp77ac2e3b37r110:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp77ac2e3b37r111:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp77ac2e3b37r112:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp77ac2e3b37r113:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp77ac2e3b37r114:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp77ac2e3b37r115:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp77ac2e3b37r116:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp77ac2e3b37r117:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp77ac2e3b37r118:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def lp77ac2e3b37r119:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp77ac2e3b37r120:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp77ac2e3b37r121:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def lp77ac2e3b37r122:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1000003000) (.sub (.v 0) (.v 1))) (.mul (979067899) (.v 1))) (.mul (-939808584) (.v 2))) (.mul (313045910) (.v 3))) (.mul (454590467) (.sub (.v 4) (.v 5)))) (.mul (-304331913) (.v 6))) (.mul (-48861516) (.sub (.v 7) (.v 5)))) (.mul (118939880) (.v 8))) (.mul (5000) (.v 6))) (.mul (13957234) (.v 9))) (.mul (970486852) (.v 10))) (.mul (-405206034) (.v 11))) (.mul (69107540) (.v 12))) (.mul (29721463) (.v 13))) (.mul (25637148) (.v 14))) (.mul (4071793) (.v 15))) (.mul (11517907) (.v 16))) (.k 0)
private noncomputable def lp77ac2e3b37r123:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp77ac2e3b37r124:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp77ac2e3b37r125:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp77ac2e3b37r126:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp77ac2e3b37r127:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp77ac2e3b37r128:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lp77ac2e3b37r129:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r130:FQ.R:=.le (.mul (-6) (.k 128)) (.v 16)
private noncomputable def lp77ac2e3b37r131:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp77ac2e3b37r132:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp77ac2e3b37r133:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp77ac2e3b37r134:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp77ac2e3b37r135:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp77ac2e3b37r136:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp77ac2e3b37r137:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp77ac2e3b37r138:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp77ac2e3b37r139:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp77ac2e3b37r140:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp77ac2e3b37r141:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp77ac2e3b37r142:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp77ac2e3b37r143:FQ.R:=.le (.mul (9) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r144:FQ.R:=.le (.mul (15) (.k 128)) (.v 16)
private noncomputable def lp77ac2e3b37r145:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp77ac2e3b37r146:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp77ac2e3b37r147:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp77ac2e3b37r148:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp77ac2e3b37r149:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp77ac2e3b37r150:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp77ac2e3b37r151:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp77ac2e3b37r152:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp77ac2e3b37r153:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def lp77ac2e3b37r154:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp77ac2e3b37r155:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp77ac2e3b37r156:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp77ac2e3b37r157:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp77ac2e3b37r158:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp77ac2e3b37r159:FQ.R:=.le (.mul (-5) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r160:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp77ac2e3b37r161:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp77ac2e3b37r162:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def lp77ac2e3b37r163:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp77ac2e3b37r164:FQ.R:=.le (.mul (2) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r165:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp77ac2e3b37r166:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def lp77ac2e3b37r167:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp77ac2e3b37r168:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp77ac2e3b37r169:FQ.R:=.le (.mul (3) (.k 128)) (.v 16)
private noncomputable def lp77ac2e3b37r170:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp77ac2e3b37r171:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp77ac2e3b37r172:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp77ac2e3b37r173:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r174:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp77ac2e3b37r175:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp77ac2e3b37r176:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r177:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp77ac2e3b37r178:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r179:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def lp77ac2e3b37r180:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp77ac2e3b37r181:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp77ac2e3b37r182:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp77ac2e3b37r183:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp77ac2e3b37r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp77ac2e3b37r185:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp77ac2e3b37r186:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp77ac2e3b37r187:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp77ac2e3b37r188:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp77ac2e3b37r189:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp77ac2e3b37r190:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp77ac2e3b37r191:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp77ac2e3b37r192:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp77ac2e3b37r193:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp77ac2e3b37r194:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def lp77ac2e3b37r195:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp77ac2e3b37r196:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp77ac2e3b37r197:FQ.R:=.le (.mul (-8) (.k 128)) (.v 15)
private noncomputable def lp77ac2e3b37r198:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp77ac2e3b37r199:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp77ac2e3b37r200:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def lp77ac2e3b37r201:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp77ac2e3b37r202:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def lp77ac2e3b37r203:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def lp77ac2e3b37r204:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def lp77ac2e3b37r205:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def lp77ac2e3b37r206:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp77ac2e3b37r207:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp77ac2e3b37r208:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp77ac2e3b37r209:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lp77ac2e3b37r210:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp77ac2e3b37r211:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp77ac2e3b37r212:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp77ac2e3b37r213:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp77ac2e3b37r214:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp77ac2e3b37r215:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp77ac2e3b37r216:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lp77ac2e3b37r217:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lp77ac2e3b37r218:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lp77ac2e3b37r219:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp77ac2e3b37r220:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lp77ac2e3b37r221:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lp77ac2e3b37r222:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp77ac2e3b37r223:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
@[reducible] private noncomputable def lp77ac2e3b37c0:List FQ.C:=[⟨[lp77ac2e3b37r0,lp77ac2e3b37r1],[1,1]⟩,⟨[lp77ac2e3b37r2,lp77ac2e3b37r3],[1,1]⟩]
private theorem lp77ac2e3b37k0:FQ.allOk 1 lp77ac2e3b37c0=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c1:List FQ.C:=[⟨[lp77ac2e3b37r4,lp77ac2e3b37r5,lp77ac2e3b37r6],[4,1,1]⟩,⟨[lp77ac2e3b37r4,lp77ac2e3b37r5,lp77ac2e3b37r7],[4,1,1]⟩,⟨[lp77ac2e3b37r4,lp77ac2e3b37r5,lp77ac2e3b37r8],[4,1,1]⟩]
private theorem lp77ac2e3b37k1:FQ.allOk 2 lp77ac2e3b37c1=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c2:List FQ.C:=[⟨[lp77ac2e3b37r9,lp77ac2e3b37r10],[1,1]⟩,⟨[lp77ac2e3b37r11,lp77ac2e3b37r12],[1,1]⟩,⟨[lp77ac2e3b37r13,lp77ac2e3b37r14],[1,1]⟩,⟨[lp77ac2e3b37r14,lp77ac2e3b37r13],[1,1]⟩]
private theorem lp77ac2e3b37k2:FQ.allOk 3 lp77ac2e3b37c2=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c3:List FQ.C:=[⟨[lp77ac2e3b37r4,lp77ac2e3b37r15,lp77ac2e3b37r16,lp77ac2e3b37r17,lp77ac2e3b37r18,lp77ac2e3b37r19],[12,1,6,-6,2,10]⟩]
private theorem lp77ac2e3b37k3:FQ.allOk 5 lp77ac2e3b37c3=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c4:List FQ.C:=[⟨[lp77ac2e3b37r20,lp77ac2e3b37r21,lp77ac2e3b37r22,lp77ac2e3b37r23,lp77ac2e3b37r24],[4,4,4,1,4]⟩,⟨[lp77ac2e3b37r25,lp77ac2e3b37r26,lp77ac2e3b37r27,lp77ac2e3b37r28,lp77ac2e3b37r29,lp77ac2e3b37r30,lp77ac2e3b37r31],[7,6,8,2,3,3,12]⟩,⟨[lp77ac2e3b37r25,lp77ac2e3b37r26,lp77ac2e3b37r32,lp77ac2e3b37r33,lp77ac2e3b37r17,lp77ac2e3b37r34],[2,1,1,1,-3,1]⟩]
private theorem lp77ac2e3b37k4:FQ.allOk 6 lp77ac2e3b37c4=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c5:List FQ.C:=[⟨[lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r35,lp77ac2e3b37r36,lp77ac2e3b37r37,lp77ac2e3b37r38,lp77ac2e3b37r39,lp77ac2e3b37r40,lp77ac2e3b37r41],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp77ac2e3b37r20,lp77ac2e3b37r42,lp77ac2e3b37r43,lp77ac2e3b37r36,lp77ac2e3b37r44,lp77ac2e3b37r45,lp77ac2e3b37r46,lp77ac2e3b37r47,lp77ac2e3b37r48],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp77ac2e3b37r20,lp77ac2e3b37r42,lp77ac2e3b37r43,lp77ac2e3b37r36,lp77ac2e3b37r44,lp77ac2e3b37r45,lp77ac2e3b37r46,lp77ac2e3b37r47,lp77ac2e3b37r49],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp77ac2e3b37k5:FQ.allOk 8 lp77ac2e3b37c5=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c6:List FQ.C:=[⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r53,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r58,lp77ac2e3b37r59,lp77ac2e3b37r60,lp77ac2e3b37r61,lp77ac2e3b37r62,lp77ac2e3b37r63,lp77ac2e3b37r64,lp77ac2e3b37r65],[7,832579160,705216277,3968966721,346593601,146545707,483752780,97700638,6793407964,2830976679,2835539668,453790376,351156590,208050241,179460036,28502551,80625349]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r53,lp77ac2e3b37r54,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r58,lp77ac2e3b37r59,lp77ac2e3b37r60,lp77ac2e3b37r61,lp77ac2e3b37r62,lp77ac2e3b37r63,lp77ac2e3b37r64,lp77ac2e3b37r66,lp77ac2e3b37r67],[7,832579160,705216277,3968966721,346593601,146545707,97700638,6793407964,2830976679,2835539668,453790376,351156590,208050241,179460036,28502551,483752780,80625349]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r72,lp77ac2e3b37r73,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r75,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r66,lp77ac2e3b37r67],[6,713639280,178328778,153822888,2142758165,125610606,4527805845,625168035,27914468,155889617,759505626,910596235,2935716401,-748713545,24430758,414645240,69107442]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r78,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r79,lp77ac2e3b37r80,lp77ac2e3b37r81,lp77ac2e3b37r82,lp77ac2e3b37r83],[2,237879760,59442926,202794076,1234320946,723814852,41870202,138215080,27914468,1535244753,405728951,8143586,51274296,23035814,811457902,1879617168]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r84,lp77ac2e3b37r79,lp77ac2e3b37r80,lp77ac2e3b37r81,lp77ac2e3b37r85,lp77ac2e3b37r86,lp77ac2e3b37r87,lp77ac2e3b37r30,lp77ac2e3b37r88],[4,475759520,118885852,3916271596,83740404,276430160,55828936,3881947408,405728951,16287172,102548592,46071628,3158188558,3759234336,1535272754,1622915804,1217327652]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r73,lp77ac2e3b37r84,lp77ac2e3b37r79,lp77ac2e3b37r80,lp77ac2e3b37r81,lp77ac2e3b37r82,lp77ac2e3b37r89,lp77ac2e3b37r90],[2,237879760,59442926,2434639918,41870202,138215080,27914468,1535244753,405728951,476504120,169824549,8143586,51274296,23035814,132159706,723814852,1403113048]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r92,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r73,lp77ac2e3b37r60,lp77ac2e3b37r61,lp77ac2e3b37r84,lp77ac2e3b37r79,lp77ac2e3b37r66,lp77ac2e3b37r67],[4,475759520,118885852,102548592,185871916,1877181824,83740404,55828936,3070489506,811457902,1031455736,1196408492,1706656208,405728951,16287172,276430160,46071628]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r73,lp77ac2e3b37r60,lp77ac2e3b37r61,lp77ac2e3b37r79,lp77ac2e3b37r93,lp77ac2e3b37r94],[4,475759520,118885852,102548592,353352724,1709701016,83740404,276430160,55828936,3070489506,811457902,863974928,1447629704,1622915804,16287172,405728951,46071628]⟩]
private theorem lp77ac2e3b37k6:FQ.allOk 16 lp77ac2e3b37c6=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c7:List FQ.C:=[⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r58,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r95,lp77ac2e3b37r75,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r96,lp77ac2e3b37r97],[2,237879760,59442926,51274296,250443531,440547134,41870202,138215080,532313222,532313222,187221795,139572340,1932316457,-435667635,8143586,23035814,1438513280,27914468]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r58,lp77ac2e3b37r99,lp77ac2e3b37r72,lp77ac2e3b37r73,lp77ac2e3b37r59,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r100],[3,356819640,89164389,76911444,616080965,62805303,207322620,1923156318,2576486940,285428200,910596235,13957234,533242926,379752813,-855145852,12215379,34553721,1923156318]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r75,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r101],[2,237879760,59442926,51274296,540503268,229400098,41870202,138215080,139572340,1788413295,152560409,253168542,826212382,735036510,-296095295,8143586,23035814,13957234]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r75,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r103],[2,237879760,59442926,51274296,1168578798,229400098,253168542,41870202,138215080,139572340,1535244753,405728951,1079380924,481867968,-296095295,8143586,23035814,13957234]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r104],[2,237879760,59442926,51274296,813012726,229400098,126301896,532313222,41870202,138215080,139572340,1535244753,405728951,1002959532,-296095295,8143586,23035814,13957234]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r105,lp77ac2e3b37r106],[2,237879760,59442926,51274296,778119641,368972438,126301896,671885562,41870202,138215080,1535244753,405728951,1002959532,-296095295,8143586,23035814,6978617,6978617]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r107],[6,713639280,178328778,153822888,2578610518,688200294,378905688,1596939666,125610606,414645240,279144680,4605734259,1217186853,3008878596,-888285885,24430758,69107442,6978617]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r108],[12,1427278560,356657556,307645776,5715510396,1376400588,1874390096,3193879332,251221212,829290480,279144680,9211468518,2434373706,6576046552,-1776571770,48861516,138214884,6978617]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r109,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r110,lp77ac2e3b37r111],[6,713639280,178328778,153822888,2456872072,42290870,2508158576,645909424,125610606,414645240,4605734259,1217186853,4073505040,-888285885,24430758,69107442,305120818,41871702]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r103],[2,237879760,59442926,51274296,1650446766,229400098,963735936,253168542,41870202,138215080,139572340,1535244753,405728951,1561248892,-296095295,8143586,23035814,13957234]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r112,lp77ac2e3b37r106],[22,2616677360,653872186,564017256,11246083596,2942118098,3622478296,5855445442,460572222,1520365880,16887692283,4463018461,12149133572,-3257048245,89579446,253393954,41871702,111657872]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r72,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r112,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114],[150,17840982000,4458219450,3845572200,97668415102,3140265150,10366131000,144209597544,56809594,-21923099155,610768950,1727686050,961578159,140971287600,76926252720,61541057778,40841896155,192071709270]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r115,lp77ac2e3b37r106],[10,1189398800,297214630,256371480,5216535435,1147000490,2027232880,2661566110,209351010,691075400,7676223765,2028644755,5712659360,-1480476475,40717930,115179070,20935851,48850319]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r76,lp77ac2e3b37r77,lp77ac2e3b37r81,lp77ac2e3b37r115,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114,lp77ac2e3b37r116],[2,237879760,59442926,51274296,1371931970,41870202,138215080,1940973704,-296095295,8143586,23035814,13957234,1879617168,977006380,811457902,538877656,2651851474,165525492]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r58,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r95,lp77ac2e3b37r75,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r96,lp77ac2e3b37r97,lp77ac2e3b37r67],[2,237879760,59442926,51274296,250443531,440547134,41870202,138215080,532313222,532313222,187221795,139572340,1932316457,-435667635,8143586,1438513280,27914468,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r72,lp77ac2e3b37r73,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r100,lp77ac2e3b37r83,lp77ac2e3b37r67],[6,713639280,178328778,153822888,1232161930,125610606,414645240,3846312636,3768300219,759505626,1384673661,27914468,1066485852,-1710291704,24430758,3846312636,3340203722,69107442]⟩]
private theorem lp77ac2e3b37k7:FQ.allOk 17 lp77ac2e3b37c7=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c8:List FQ.C:=[⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r72,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r100,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114,lp77ac2e3b37r67],[3,356819640,89164389,76911444,773832427,62805303,207322620,2576486940,13957234,-855145852,12215379,1923156318,2819425752,1923156318,1384673661,912995739,4226065449,34553721]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r75,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r101,lp77ac2e3b37r67],[2,237879760,59442926,51274296,540503268,229400098,41870202,138215080,139572340,1788413295,152560409,253168542,826212382,735036510,-296095295,8143586,13957234,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r58,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r105,lp77ac2e3b37r67],[2,237879760,59442926,51274296,400930928,508544778,316319490,41870202,138215080,418717020,1940973704,178818922,495138412,444670172,-296095295,8143586,13957234,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r109,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r110,lp77ac2e3b37r111,lp77ac2e3b37r67],[6,713639280,178328778,153822888,2456872072,42290870,2508158576,645909424,125610606,414645240,4605734259,1217186853,4073505040,-888285885,24430758,305120818,41871702,69107442]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r72,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r112,lp77ac2e3b37r83,lp77ac2e3b37r67],[150,17840982000,4458219450,3845572200,2622692325,20742162382,3140265150,10366131000,76926252720,113439068655,38219203830,30770528889,56809594,-21923099155,610768950,961578159,140971287600,1727686050]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r72,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r112,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114,lp77ac2e3b37r67],[150,17840982000,4458219450,3845572200,97668415102,3140265150,10366131000,144209597544,56809594,-21923099155,610768950,961578159,140971287600,76926252720,61541057778,40841896155,192071709270,1727686050]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r115,lp77ac2e3b37r83,lp77ac2e3b37r67],[2,237879760,59442926,51274296,229400098,158961058,41870202,138215080,977006380,1535244753,373352164,405728951,165525492,-296095295,8143586,13957234,1548566184,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r117,lp77ac2e3b37r118,lp77ac2e3b37r115,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114,lp77ac2e3b37r116,lp77ac2e3b37r67],[2,237879760,59442926,51274296,1371931970,41870202,138215080,1940973704,-296095295,8143586,13957234,1879617168,977006380,811457902,538877656,2651851474,165525492,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r58,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r95,lp77ac2e3b37r75,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r96,lp77ac2e3b37r97,lp77ac2e3b37r67],[2,237879760,59442926,51274296,250443531,440547134,41870202,138215080,532313222,532313222,187221795,139572340,1932316457,435667635,8143586,1438513280,27914468,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r72,lp77ac2e3b37r73,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r100,lp77ac2e3b37r83,lp77ac2e3b37r67],[6,713639280,178328778,153822888,1232161930,125610606,414645240,3846312636,3768300219,759505626,1384673661,27914468,1066485852,1710291704,24430758,3846312636,3340203722,69107442]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r72,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r100,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114,lp77ac2e3b37r67],[3,356819640,89164389,76911444,773832427,62805303,207322620,2576486940,13957234,855145852,12215379,1923156318,2819425752,1923156318,1384673661,912995739,4226065449,34553721]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r75,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r101,lp77ac2e3b37r67],[2,237879760,59442926,51274296,540503268,229400098,41870202,138215080,139572340,1788413295,152560409,253168542,826212382,735036510,296095295,8143586,13957234,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r58,lp77ac2e3b37r59,lp77ac2e3b37r74,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r105,lp77ac2e3b37r67],[2,237879760,59442926,51274296,400930928,508544778,316319490,41870202,138215080,418717020,1940973704,178818922,495138412,444670172,296095295,8143586,13957234,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r52,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r109,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r110,lp77ac2e3b37r111,lp77ac2e3b37r67],[6,713639280,178328778,153822888,2456872072,42290870,2508158576,645909424,125610606,414645240,4605734259,1217186853,4073505040,888285885,24430758,305120818,41871702,69107442]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r72,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r112,lp77ac2e3b37r83,lp77ac2e3b37r67],[150,17840982000,4458219450,3845572200,2622692325,20742162382,3140265150,10366131000,76926252720,113439068655,38219203830,30770528889,56809594,21923099155,610768950,961578159,140971287600,1727686050]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r72,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r112,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114,lp77ac2e3b37r67],[150,17840982000,4458219450,3845572200,97668415102,3140265150,10366131000,144209597544,56809594,21923099155,610768950,961578159,140971287600,76926252720,61541057778,40841896155,192071709270,1727686050]⟩]
private theorem lp77ac2e3b37k8:FQ.allOk 17 lp77ac2e3b37c8=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c9:List FQ.C:=[⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r102,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r98,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r74,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r115,lp77ac2e3b37r83,lp77ac2e3b37r67],[2,237879760,59442926,51274296,229400098,158961058,41870202,138215080,977006380,1535244753,373352164,405728951,165525492,296095295,8143586,13957234,1548566184,23035814]⟩,⟨[lp77ac2e3b37r50,lp77ac2e3b37r51,lp77ac2e3b37r68,lp77ac2e3b37r69,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r55,lp77ac2e3b37r57,lp77ac2e3b37r120,lp77ac2e3b37r121,lp77ac2e3b37r115,lp77ac2e3b37r86,lp77ac2e3b37r113,lp77ac2e3b37r30,lp77ac2e3b37r88,lp77ac2e3b37r114,lp77ac2e3b37r116,lp77ac2e3b37r67],[2,237879760,59442926,51274296,1371931970,41870202,138215080,1940973704,296095295,8143586,13957234,1879617168,977006380,811457902,538877656,2651851474,165525492,23035814]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r124,lp77ac2e3b37r125,lp77ac2e3b37r66,lp77ac2e3b37r126,lp77ac2e3b37r127,lp77ac2e3b37r128],[2,59442926,51274296,608653826,2302480212,1879617168,41870202,138215080,27914468,1897152179,43821525,723814852,237879760,1050383496,8143586,811457902,23035814]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r125,lp77ac2e3b37r66,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r127,lp77ac2e3b37r64,lp77ac2e3b37r130],[6,178328778,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,713639280,4598780192,-107661439,24430758,3158188558,153822888,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r127,lp77ac2e3b37r131,lp77ac2e3b37r132,lp77ac2e3b37r130],[6,178328778,153822888,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,-107661439,24430758,3158188558,4598780192,-713639280,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r127,lp77ac2e3b37r133,lp77ac2e3b37r134,lp77ac2e3b37r130],[6,178328778,153822888,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,-107661439,24430758,3158188558,-4360900432,237879760,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r127,lp77ac2e3b37r135,lp77ac2e3b37r136,lp77ac2e3b37r130],[6,178328778,153822888,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,-107661439,24430758,3158188558,3885140912,713639280,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r125,lp77ac2e3b37r66,lp77ac2e3b37r137,lp77ac2e3b37r138,lp77ac2e3b37r63,lp77ac2e3b37r130,lp77ac2e3b37r127],[6,153822888,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,713639280,4598780192,180953713,24430758,178328778,69107442,3158188558]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r20,lp77ac2e3b37r102,lp77ac2e3b37r53,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r139,lp77ac2e3b37r140,lp77ac2e3b37r141,lp77ac2e3b37r142,lp77ac2e3b37r143,lp77ac2e3b37r144,lp77ac2e3b37r83],[6,713639280,3702962838,970319654,361907426,125610606,414645240,83743404,4605734259,1825961478,1217186853,-430645756,2431236204,178328778,153822888,24430758,69107442,5638851504]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r139,lp77ac2e3b37r140,lp77ac2e3b37r141,lp77ac2e3b37r142,lp77ac2e3b37r143,lp77ac2e3b37r144,lp77ac2e3b37r86,lp77ac2e3b37r30,lp77ac2e3b37r114],[3,356819640,912980739,1914286722,299102123,361907426,207322620,41871702,2911460556,-215322878,1215618102,89164389,76911444,12215379,34553721,1371796048,1217186853,1579094279]⟩]
private theorem lp77ac2e3b37k9:FQ.allOk 17 lp77ac2e3b37c9=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c10:List FQ.C:=[⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r66,lp77ac2e3b37r147,lp77ac2e3b37r126,lp77ac2e3b37r148,lp77ac2e3b37r128],[10,297214630,256371480,3043269130,3222767182,2796453142,2049736596,2259087606,691075400,139572340,8218826889,1486041631,361735416,1189398800,3453715576,224775238,40717930,3158188558,115179070]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r66,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r148,lp77ac2e3b37r64,lp77ac2e3b37r130],[10,297214630,3043269130,3222767182,2796453142,2049736596,2259087606,691075400,139572340,8218826889,1486041631,361735416,1189398800,3453715576,346929028,40717930,3158188558,256371480,115179070]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r148,lp77ac2e3b37r131,lp77ac2e3b37r132,lp77ac2e3b37r130],[10,297214630,256371480,3043269130,3222767182,2796453142,2049736596,2259087606,691075400,139572340,8218826889,1486041631,361735416,346929028,40717930,3158188558,3453715576,-1189398800,115179070]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r148,lp77ac2e3b37r133,lp77ac2e3b37r134,lp77ac2e3b37r130],[30,891643890,769114440,9129807390,9668301546,8389359426,6149209788,6777262818,2073226200,418717020,24656480667,4458124893,1085206248,1040787084,122153790,9474565674,-9171747928,1189398800,345537210]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r76,lp77ac2e3b37r129,lp77ac2e3b37r148,lp77ac2e3b37r135,lp77ac2e3b37r136,lp77ac2e3b37r130],[10,297214630,256371480,3043269130,3222767182,2796453142,2049736596,2259087606,691075400,139572340,8218826889,1486041631,361735416,346929028,40717930,3158188558,2264316776,1189398800,115179070]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r123,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r125,lp77ac2e3b37r149,lp77ac2e3b37r150,lp77ac2e3b37r151,lp77ac2e3b37r137,lp77ac2e3b37r138,lp77ac2e3b37r63,lp77ac2e3b37r130,lp77ac2e3b37r148,lp77ac2e3b37r83],[2,51274296,1260549536,15641612,142993914,138215080,27914468,1535244753,405728951,237879760,184864116,541249084,423789710,88521655,8143586,59442926,23035814,15641612,1140160704]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r125,lp77ac2e3b37r137,lp77ac2e3b37r138,lp77ac2e3b37r63,lp77ac2e3b37r130,lp77ac2e3b37r148,lp77ac2e3b37r86,lp77ac2e3b37r152,lp77ac2e3b37r30,lp77ac2e3b37r153],[3,76911444,912980739,1484887491,442235200,505040503,207322620,41871702,2911460556,356819640,18910318,12215379,89164389,34553721,429399231,799263740,-429399231,1217186853,863428894]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r154,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r150,lp77ac2e3b37r151,lp77ac2e3b37r155,lp77ac2e3b37r138,lp77ac2e3b37r120,lp77ac2e3b37r130],[2,59442926,51274296,453471636,2944489990,1851702700,41870202,138215080,1577116455,27914468,363857249,27914468,237879760,572532308,127267722,1058788468,8143586,236782649,23035814]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r154,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r150,lp77ac2e3b37r151,lp77ac2e3b37r155,lp77ac2e3b37r156,lp77ac2e3b37r81,lp77ac2e3b37r130],[2,59442926,51274296,453471636,2944489990,1851702700,41870202,138215080,1577116455,27914468,363857249,27914468,237879760,572532308,127267722,1058788468,212351891,8143586,23035814]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r154,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r150,lp77ac2e3b37r151,lp77ac2e3b37r155,lp77ac2e3b37r157,lp77ac2e3b37r129,lp77ac2e3b37r130],[2,59442926,51274296,453471636,2944489990,1851702700,41870202,138215080,1577116455,27914468,363857249,27914468,237879760,572532308,127267722,1058788468,212351891,8143586,23035814]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r66,lp77ac2e3b37r139,lp77ac2e3b37r63,lp77ac2e3b37r158,lp77ac2e3b37r159,lp77ac2e3b37r160,lp77ac2e3b37r161,lp77ac2e3b37r162],[6,713639280,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,3885140912,-430645756,178328778,153822888,24430758,1579094279,1579094279,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r66,lp77ac2e3b37r139,lp77ac2e3b37r163,lp77ac2e3b37r64,lp77ac2e3b37r164,lp77ac2e3b37r160,lp77ac2e3b37r165,lp77ac2e3b37r166],[6,713639280,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,3885140912,-430645756,178328778,153822888,24430758,1579094279,1579094279,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r139,lp77ac2e3b37r140,lp77ac2e3b37r163,lp77ac2e3b37r167,lp77ac2e3b37r143,lp77ac2e3b37r160,lp77ac2e3b37r168,lp77ac2e3b37r169],[6,713639280,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,-430645756,2431236204,178328778,153822888,24430758,1579094279,1579094279,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r43,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r66,lp77ac2e3b37r170,lp77ac2e3b37r171,lp77ac2e3b37r172,lp77ac2e3b37r117,lp77ac2e3b37r63,lp77ac2e3b37r173,lp77ac2e3b37r130],[2,237879760,51274296,108652326,120388832,155728201,958132798,138215080,27914468,1535244753,405728951,501047334,500001500,120459947,-655729701,93477795,59442926,8143586,23035814]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r66,lp77ac2e3b37r170,lp77ac2e3b37r172,lp77ac2e3b37r174,lp77ac2e3b37r67,lp77ac2e3b37r166],[10,1189398800,297214630,256371480,784181524,963679576,537365536,4308824202,691075400,139572340,8218826889,1486041631,361735416,2264316776,2259087606,-3158188558,346929028,40717930,115179070]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r66,lp77ac2e3b37r170,lp77ac2e3b37r172,lp77ac2e3b37r175,lp77ac2e3b37r63,lp77ac2e3b37r158,lp77ac2e3b37r176,lp77ac2e3b37r169],[10,1189398800,784181524,963679576,537365536,4308824202,691075400,139572340,8218826889,1486041631,361735416,2264316776,2259087606,-3158188558,346929028,297214630,256371480,40717930,115179070]⟩]
private theorem lp77ac2e3b37k10:FQ.allOk 18 lp77ac2e3b37c10=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c11:List FQ.C:=[⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r91,lp77ac2e3b37r43,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r66,lp77ac2e3b37r170,lp77ac2e3b37r172,lp77ac2e3b37r177,lp77ac2e3b37r64,lp77ac2e3b37r178,lp77ac2e3b37r162,lp77ac2e3b37r179],[2,237879760,59442926,349572220,120388832,276188148,958132798,138215080,27914468,1535244753,405728951,741967228,500001500,-776189648,93477795,51274296,8143586,23035814,240919894]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r58,lp77ac2e3b37r146,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r177,lp77ac2e3b37r64,lp77ac2e3b37r178,lp77ac2e3b37r162,lp77ac2e3b37r180],[2,237879760,59442926,209160520,884249420,330048658,371918860,138215080,27914468,1940973704,364367282,391941728,-391941728,26528612,29436475,51274296,8143586,23035814,399493306]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r99,lp77ac2e3b37r146,lp77ac2e3b37r181,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r140,lp77ac2e3b37r184,lp77ac2e3b37r63,lp77ac2e3b37r81,lp77ac2e3b37r96,lp77ac2e3b37r185,lp77ac2e3b37r130],[18,2140917840,461468664,1750114410,376831818,1243935720,1542047790,1082923736,2041582472,6263315846,18963174862,2624971526,20166794952,-3921008715,534986334,73292274,12946619520,251230212,207322326]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r43,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r184,lp77ac2e3b37r63,lp77ac2e3b37r81,lp77ac2e3b37r186,lp77ac2e3b37r187,lp77ac2e3b37r188,lp77ac2e3b37r130,lp77ac2e3b37r189],[30,3568196400,769114440,157637595378,163378566718,628053030,2073226200,23028671295,6085934265,93431010990,199018203000,-37548804165,891643890,122153790,35776764970,22453286180,3520095984,345537210,6621474948]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r145,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r184,lp77ac2e3b37r63,lp77ac2e3b37r81,lp77ac2e3b37r187,lp77ac2e3b37r188,lp77ac2e3b37r130,lp77ac2e3b37r83,lp77ac2e3b37r190,lp77ac2e3b37r191],[538,63989655440,13792785624,86336703284,37179856520,412980838557,109141087819,112190575374,311692385238,392623315272,-77793385385,15990147094,2190624634,25768651910,3568871049,6196633966,479848366282,371249794,11263084338]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r43,lp77ac2e3b37r145,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r140,lp77ac2e3b37r184,lp77ac2e3b37r63,lp77ac2e3b37r81,lp77ac2e3b37r130,lp77ac2e3b37r190,lp77ac2e3b37r192],[2,237879760,51274296,608653826,1132499640,29214350,1246976798,138215080,1535244753,405728951,-29214350,753029202,751983368,-156522955,59442926,8143586,23035814,27914468,1205106596]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r140,lp77ac2e3b37r184,lp77ac2e3b37r63,lp77ac2e3b37r81,lp77ac2e3b37r188,lp77ac2e3b37r130,lp77ac2e3b37r86,lp77ac2e3b37r152,lp77ac2e3b37r30],[6,713639280,153822888,1825961478,1298418944,125610606,414645240,5822921112,1028935670,2817376966,4489107544,-888285885,178328778,24430758,41871702,69107442,-5630656360,610218650,2434373706]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r184,lp77ac2e3b37r63,lp77ac2e3b37r81,lp77ac2e3b37r193,lp77ac2e3b37r83,lp77ac2e3b37r130,lp77ac2e3b37r194],[6,713639280,153822888,1800008326,688200294,125610606,414645240,4605734259,1217186853,1700821232,4683746676,4995444628,-888285885,178328778,24430758,41871702,6476285544,69107442,759505626]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r123,lp77ac2e3b37r52,lp77ac2e3b37r43,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r181,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r184,lp77ac2e3b37r63,lp77ac2e3b37r81,lp77ac2e3b37r195,lp77ac2e3b37r196,lp77ac2e3b37r130],[6,713639280,153822888,589036186,216563694,125610606,414645240,4605734259,1217186853,5855415198,3323737036,8792988462,6722264984,-1307002905,178328778,24430758,1596939666,83743404,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r99,lp77ac2e3b37r146,lp77ac2e3b37r181,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r140,lp77ac2e3b37r157,lp77ac2e3b37r197,lp77ac2e3b37r96,lp77ac2e3b37r185,lp77ac2e3b37r130],[18,2140917840,534986334,461468664,1750114410,376831818,1243935720,1542047790,1082923736,2041582472,6263315846,18963174862,2624971526,20166794952,3921008715,73292274,12946619520,251230212,207322326]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r140,lp77ac2e3b37r157,lp77ac2e3b37r197,lp77ac2e3b37r187,lp77ac2e3b37r188,lp77ac2e3b37r130],[36,4281835680,1069972668,922937328,715391114,753663636,2487871440,32755121529,2182405143,3413810650,3194476232,12562566484,6634663014,26934645264,5329715310,146584548,3880646318,251230212,414644652]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r157,lp77ac2e3b37r197,lp77ac2e3b37r193,lp77ac2e3b37r83,lp77ac2e3b37r130],[6,713639280,178328778,153822888,1673424055,308447481,379752813,125610606,414645240,4605734259,1217186853,1827405503,4683746676,4489107544,888285885,24430758,41871702,6476285544,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r52,lp77ac2e3b37r43,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r181,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r157,lp77ac2e3b37r197,lp77ac2e3b37r195,lp77ac2e3b37r196,lp77ac2e3b37r130],[6,713639280,178328778,153822888,589036186,216563694,125610606,414645240,4605734259,1217186853,5855415198,3323737036,8792988462,6722264984,1307002905,24430758,1596939666,83743404,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r70,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r99,lp77ac2e3b37r146,lp77ac2e3b37r181,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r140,lp77ac2e3b37r129,lp77ac2e3b37r198,lp77ac2e3b37r96,lp77ac2e3b37r185,lp77ac2e3b37r130],[18,2140917840,534986334,461468664,1750114410,376831818,1243935720,1542047790,1082923736,2041582472,6263315846,18963174862,2624971526,20166794952,73292274,3921008715,12946619520,251230212,207322326]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r20,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r140,lp77ac2e3b37r129,lp77ac2e3b37r198,lp77ac2e3b37r187,lp77ac2e3b37r188,lp77ac2e3b37r130],[36,4281835680,1069972668,922937328,715391114,753663636,2487871440,32755121529,2182405143,3413810650,3194476232,12562566484,6634663014,26934645264,146584548,5329715310,3880646318,251230212,414644652]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r129,lp77ac2e3b37r198,lp77ac2e3b37r193,lp77ac2e3b37r83,lp77ac2e3b37r130],[6,713639280,178328778,153822888,1673424055,308447481,379752813,125610606,414645240,4605734259,1217186853,1827405503,4683746676,4489107544,24430758,888285885,41871702,6476285544,69107442]⟩]
private theorem lp77ac2e3b37k11:FQ.allOk 18 lp77ac2e3b37c11=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c12:List FQ.C:=[⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r52,lp77ac2e3b37r43,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r181,lp77ac2e3b37r182,lp77ac2e3b37r172,lp77ac2e3b37r140,lp77ac2e3b37r129,lp77ac2e3b37r198,lp77ac2e3b37r195,lp77ac2e3b37r196,lp77ac2e3b37r130],[6,713639280,178328778,153822888,589036186,216563694,125610606,414645240,4605734259,1217186853,5855415198,3323737036,8792988462,6722264984,24430758,1307002905,1596939666,83743404,69107442]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r182,lp77ac2e3b37r170,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r199,lp77ac2e3b37r132,lp77ac2e3b37r176,lp77ac2e3b37r200],[42,1248301446,1076760216,4913945636,9553442568,12268653978,2902516680,586203828,38388104793,2372342991,4098643320,1293820600,6573964110,-6791145630,2269365192,-6734395192,-4995474960,171015306,483752094]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r182,lp77ac2e3b37r170,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r133,lp77ac2e3b37r134,lp77ac2e3b37r176,lp77ac2e3b37r200],[42,1248301446,1076760216,4913945636,9553442568,12268653978,2902516680,586203828,38388104793,2372342991,4098643320,1293820600,6573964110,-6791145630,2269365192,-5069236872,1665158320,171015306,483752094]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r80,lp77ac2e3b37r123,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r182,lp77ac2e3b37r170,lp77ac2e3b37r172,lp77ac2e3b37r183,lp77ac2e3b37r135,lp77ac2e3b37r136,lp77ac2e3b37r176,lp77ac2e3b37r200],[42,1248301446,1076760216,4913945636,9553442568,12268653978,2902516680,586203828,38388104793,2372342991,4098643320,1293820600,6573964110,-6791145630,2269365192,1738920232,4995474960,171015306,483752094]⟩]
private theorem lp77ac2e3b37k12:FQ.allOk 18 lp77ac2e3b37c12=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c13:List FQ.C:=[⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r146,lp77ac2e3b37r66,lp77ac2e3b37r139,lp77ac2e3b37r63,lp77ac2e3b37r158,lp77ac2e3b37r159,lp77ac2e3b37r201,lp77ac2e3b37r202,lp77ac2e3b37r162],[60,7136392800,18259614780,19336603092,5944166524,10834552328,12298419576,13554525636,4146452400,837434040,58229211120,8114579020,13585900656,8326296672,1783287780,1538228880,244307580,4737282837,4737282837,691074420]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r66,lp77ac2e3b37r139,lp77ac2e3b37r163,lp77ac2e3b37r64,lp77ac2e3b37r164,lp77ac2e3b37r201,lp77ac2e3b37r203,lp77ac2e3b37r166],[20,2378797600,6086538260,6445534364,5592906284,4099473192,4518175212,1382150800,279144680,16437653778,2972083262,723470832,4528633552,2775432224,594429260,512742960,81435860,1579094279,1579094279,230358140]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r66,lp77ac2e3b37r139,lp77ac2e3b37r163,lp77ac2e3b37r167,lp77ac2e3b37r143,lp77ac2e3b37r201,lp77ac2e3b37r204,lp77ac2e3b37r169],[20,2378797600,6086538260,6445534364,5592906284,4099473192,4518175212,1382150800,279144680,16437653778,2972083262,723470832,4528633552,2775432224,594429260,512742960,81435860,1579094279,1579094279,230358140]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r51,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r58,lp77ac2e3b37r146,lp77ac2e3b37r66,lp77ac2e3b37r139,lp77ac2e3b37r205,lp77ac2e3b37r206,lp77ac2e3b37r143,lp77ac2e3b37r201,lp77ac2e3b37r144],[1,118939880,147019560,416661130,59415020,173512189,194447290,69107540,13957234,970486852,157307353,258574381,221434444,37662854,75848670,29721463,25637148,4071793,55358611,11517907]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r70,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r125,lp77ac2e3b37r139,lp77ac2e3b37r207,lp77ac2e3b37r208,lp77ac2e3b37r131,lp77ac2e3b37r209,lp77ac2e3b37r210,lp77ac2e3b37r160,lp77ac2e3b37r168,lp77ac2e3b37r211],[6,1825961478,3413976982,2743592096,598204246,723814852,414645240,83743404,4605734259,1217186853,713639280,-430645756,178328778,153822888,457038372,69107442,24430758,1505802005,1035435455,73292274]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r139,lp77ac2e3b37r212,lp77ac2e3b37r208,lp77ac2e3b37r131,lp77ac2e3b37r209,lp77ac2e3b37r210,lp77ac2e3b37r213,lp77ac2e3b37r214,lp77ac2e3b37r211,lp77ac2e3b37r132],[6,186153516,3681988896,598204246,723814852,414645240,83743404,4605734259,1639807962,1217186853,-430645756,1371796048,153822888,457038372,69107442,24430758,178328778,292037772,73292274,-713639280]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r20,lp77ac2e3b37r102,lp77ac2e3b37r53,lp77ac2e3b37r54,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r139,lp77ac2e3b37r208,lp77ac2e3b37r209,lp77ac2e3b37r210,lp77ac2e3b37r213,lp77ac2e3b37r214,lp77ac2e3b37r211,lp77ac2e3b37r133,lp77ac2e3b37r134,lp77ac2e3b37r83],[6,3556378290,823735106,361907426,125610606,414645240,83743404,4605734259,1825961478,1217186853,-430645756,153822888,69107442,24430758,178328778,292037772,73292274,-219158612,237879760,5638851504]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r139,lp77ac2e3b37r208,lp77ac2e3b37r209,lp77ac2e3b37r210,lp77ac2e3b37r213,lp77ac2e3b37r214,lp77ac2e3b37r211,lp77ac2e3b37r133,lp77ac2e3b37r134,lp77ac2e3b37r86,lp77ac2e3b37r30,lp77ac2e3b37r114],[3,912980739,1840994448,299102123,361907426,207322620,41871702,2911460556,-215322878,76911444,34553721,12215379,89164389,146018886,36646137,-109579306,118939880,1371796048,1217186853,1505802005]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r125,lp77ac2e3b37r139,lp77ac2e3b37r212,lp77ac2e3b37r208,lp77ac2e3b37r209,lp77ac2e3b37r210,lp77ac2e3b37r213,lp77ac2e3b37r214,lp77ac2e3b37r211,lp77ac2e3b37r136],[6,186153516,3681988896,598204246,723814852,414645240,83743404,4605734259,1639807962,1217186853,256600908,-430645756,1371796048,153822888,69107442,24430758,178328778,292037772,73292274,457038372]⟩]
private theorem lp77ac2e3b37k13:FQ.allOk 19 lp77ac2e3b37c13=true:=by decide +kernel
@[reducible] private noncomputable def lp77ac2e3b37c14:List FQ.C:=[⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r215,lp77ac2e3b37r158,lp77ac2e3b37r205,lp77ac2e3b37r206,lp77ac2e3b37r131,lp77ac2e3b37r216,lp77ac2e3b37r217,lp77ac2e3b37r201,lp77ac2e3b37r218],[60,18259614780,19336603092,5944166524,10834552328,8135271240,9391377300,4146452400,837434040,58229211120,8114579020,7136392800,4163148336,699305403,1783287780,838923477,20722293456,691074420,244307580,4004360097,732922740]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r139,lp77ac2e3b37r205,lp77ac2e3b37r206,lp77ac2e3b37r219,lp77ac2e3b37r131,lp77ac2e3b37r216,lp77ac2e3b37r217,lp77ac2e3b37r201,lp77ac2e3b37r220],[14,4260576782,4325392614,3262349356,2776390514,3069481928,967505560,195401276,12065801967,1521013961,879392464,1665158320,1756321116,416100482,296833577,62086495,5208164688,161250698,57005102,1035435455,233101801]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r43,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r139,lp77ac2e3b37r205,lp77ac2e3b37r206,lp77ac2e3b37r131,lp77ac2e3b37r221,lp77ac2e3b37r210,lp77ac2e3b37r220,lp77ac2e3b37r222,lp77ac2e3b37r201],[6,1825961478,1751568726,230233486,810317858,1138796166,1264406772,414645240,83743404,5822921112,811457902,713639280,650538084,178328778,153822888,2078814132,69107442,24430758,227614479,89399595,405443940]⟩,⟨[lp77ac2e3b37r122,lp77ac2e3b37r91,lp77ac2e3b37r20,lp77ac2e3b37r145,lp77ac2e3b37r26,lp77ac2e3b37r92,lp77ac2e3b37r62,lp77ac2e3b37r56,lp77ac2e3b37r57,lp77ac2e3b37r119,lp77ac2e3b37r71,lp77ac2e3b37r146,lp77ac2e3b37r125,lp77ac2e3b37r139,lp77ac2e3b37r205,lp77ac2e3b37r206,lp77ac2e3b37r131,lp77ac2e3b37r221,lp77ac2e3b37r210,lp77ac2e3b37r223,lp77ac2e3b37r201],[2,456910840,735599228,346850448,379598722,421468924,138215080,27914468,1825856961,151742986,115116743,193741472,237879760,216846028,59442926,51274296,692938044,23035814,8143586,46071628,135147980]⟩]
private theorem lp77ac2e3b37k14:FQ.allOk 20 lp77ac2e3b37c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x116

section ProofsPay69PriceProofG12863N2
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fg73r4:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r5:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def fg73r6:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r7:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fg73r9:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r10:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r11:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r12:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r13:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r14:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r16:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r17:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r18:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r19:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r20:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def fg73r21:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def fg73r22:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r24:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r25:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r26:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r27:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r28:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r29:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r30:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r31:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def fg73r32:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def fg73r33:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def fg73r34:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r35:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 128))
private noncomputable def fg73r36:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def fg73r37:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r38:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r39:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r40:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fg73r41:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r42:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def fg73r44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r45:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r46:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def fg73r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def fg73r48:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def fg73r49:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def fg73r50:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def fg73r51:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def fg73r52:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (357945516) (.sub (.v 0) (.v 1))) (.mul (250958409) (.v 1))) (.mul (-349669381) (.v 2))) (.mul (113748945) (.v 3))) (.mul (173231113) (.sub (.v 4) (.v 5)))) (.mul (-286964057) (.v 6))) (.mul (-16909369) (.sub (.v 7) (.v 5)))) (.mul (43125070) (.v 8))) (.mul (5837613) (.v 9))) (.mul (14469952) (.v 10))) (.mul (25242349) (.v 11))) (.mul (11779058) (.v 12))) (.mul (10471212) (.v 13))) (.mul (1409114) (.v 14))) (.mul (4207041) (.v 15))) (.k 0)
private noncomputable def fg73r53:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r54:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r55:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r57:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r58:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r59:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r60:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r61:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r62:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r63:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r64:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r65:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r66:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r67:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r68:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fg73r69:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fg73r70:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fg73r71:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r72:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r73:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r74:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r75:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def fg73r76:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r78:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fg73r79:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r80:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r81:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r82:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r83:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fg73r84:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fg73r85:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r86:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r87:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r88:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r89:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r90:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r91:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r92:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r93:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r94:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r95:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fg73r96:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r97:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r98:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r99:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r100:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r101:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r102:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r103:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r104:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r105:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r106:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r107:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r108:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r109:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r110:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r111:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r112:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r113:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r116:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r117:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r118:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r119:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r120:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r122:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r124:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r129:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r130:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r131:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r132:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r133:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r134:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r135:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fg73r136:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r137:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r138:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def fg73r139:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r140:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r141:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r142:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fg73r143:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (357945516) (.sub (.v 0) (.v 1))) (.mul (250958409) (.v 1))) (.mul (-349669381) (.v 2))) (.mul (113748945) (.v 3))) (.mul (173231113) (.sub (.v 4) (.v 5)))) (.mul (-286964057) (.v 6))) (.mul (-16909369) (.sub (.v 7) (.v 5)))) (.mul (43125070) (.v 8))) (.mul (349677381) (.v 6))) (.mul (5837613) (.v 9))) (.mul (14469952) (.v 10))) (.mul (-154311517) (.v 11))) (.mul (25242349) (.v 12))) (.mul (11779058) (.v 13))) (.mul (10471212) (.v 14))) (.mul (1409114) (.v 15))) (.mul (4207041) (.v 16))) (.k 0)
private noncomputable def fg73r144:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fg73r145:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fg73r146:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r147:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r148:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r149:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r150:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r151:FQ.R:=.le (.mul (-6) (.k 128)) (.v 16)
private noncomputable def fg73r152:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def fg73r153:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r154:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r155:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def fg73r156:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r157:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r158:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r159:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r160:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def fg73r161:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r162:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r163:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r164:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fg73r165:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def fg73r166:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def fg73r167:FQ.R:=.le (.mul (9) (.k 128)) (.v 15)
private noncomputable def fg73r168:FQ.R:=.le (.mul (15) (.k 128)) (.v 16)
private noncomputable def fg73r169:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r170:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def fg73r171:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def fg73r172:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r173:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fg73r174:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fg73r175:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def fg73r176:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r177:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r178:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r179:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r180:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r181:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fg73r182:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r183:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r184:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r185:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r186:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r187:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def fg73r188:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fg73r189:FQ.R:=.le (.mul (-5) (.k 128)) (.v 15)
private noncomputable def fg73r190:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r191:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def fg73r192:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def fg73r193:FQ.R:=.le (.mul (2) (.k 128)) (.v 15)
private noncomputable def fg73r194:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def fg73r195:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fg73r196:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def fg73r197:FQ.R:=.le (.mul (3) (.k 128)) (.v 16)
private noncomputable def fg73r198:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r199:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def fg73r200:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def fg73r201:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r203:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fg73r204:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r205:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def fg73r206:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def fg73r207:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r208:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r209:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r210:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r211:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r212:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r214:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r215:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r216:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r217:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fg73r218:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r219:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r220:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r221:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r222:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r224:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r225:FQ.R:=.le (.mul (-8) (.k 128)) (.v 15)
private noncomputable def fg73r226:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r227:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r228:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def fg73r229:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def fg73r230:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 18))
private noncomputable def fg73r231:FQ.R:=.le (.sub (.v 17) (.v 18)) (.v 17)
private noncomputable def fg73r232:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r233:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def fg73r234:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def fg73r235:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def fg73r236:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def fg73r237:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def fg73r238:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 128))) (.v 14)
private noncomputable def fg73r239:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fg73r240:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def fg73r241:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r242:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def fg73r243:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r244:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def fg73r245:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def fg73r246:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def fg73r247:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def fg73r248:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def fg73r249:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r250:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 128))) (.v 14)
private noncomputable def fg73r251:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r252:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def fg73r253:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 128))
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:FQ.allOk 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r4,fg73r5],[2,1,1]⟩,⟨[fg73r6,fg73r7,fg73r8],[4,1,1]⟩,⟨[fg73r6,fg73r7,fg73r9],[4,1,1]⟩,⟨[fg73r6,fg73r7,fg73r10],[4,1,1]⟩]
private theorem fg73k1:FQ.allOk 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r11,fg73r12],[1,1]⟩,⟨[fg73r13,fg73r14],[1,1]⟩,⟨[fg73r15,fg73r16],[1,1]⟩,⟨[fg73r16,fg73r15],[1,1]⟩]
private theorem fg73k2:FQ.allOk 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r17,fg73r18,fg73r19,fg73r20,fg73r21],[4,4,4,1,4]⟩,⟨[fg73r22,fg73r23,fg73r24,fg73r25,fg73r26,fg73r27],[2,1,1,1,-3,1]⟩]
private theorem fg73k3:FQ.allOk 6 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r17,fg73r23,fg73r28,fg73r29,fg73r30,fg73r31,fg73r32,fg73r33,fg73r34],[1,51,43,2,2,1,4,-1,1]⟩,⟨[fg73r17,fg73r23,fg73r28,fg73r29,fg73r30,fg73r31,fg73r32,fg73r35,fg73r34],[1,51,43,2,2,1,4,-1,1]⟩,⟨[fg73r17,fg73r23,fg73r28,fg73r29,fg73r30,fg73r31,fg73r32,fg73r36,fg73r34],[1,51,43,2,2,1,4,1,1]⟩,⟨[fg73r17,fg73r37,fg73r38,fg73r29,fg73r39,fg73r40,fg73r41,fg73r42,fg73r43],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r17,fg73r37,fg73r38,fg73r29,fg73r39,fg73r40,fg73r41,fg73r42,fg73r44],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem fg73k4:FQ.allOk 8 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r22,fg73r23,fg73r28,fg73r45,fg73r46,fg73r47,fg73r48,fg73r49,fg73r50,fg73r51],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem fg73k5:FQ.allOk 9 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r52,fg73r53,fg73r17,fg73r54,fg73r55,fg73r56,fg73r57,fg73r58,fg73r59,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66,fg73r67],[2,86250140,16325456,213958213,16001,50484698,11675226,28939904,88384755,224290735,88368754,261268625,-227465888,23558116,20942424,2818228,8414082]⟩,⟨[fg73r52,fg73r53,fg73r17,fg73r54,fg73r55,fg73r57,fg73r58,fg73r59,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65,fg73r66,fg73r68,fg73r69],[2,86250140,16325456,213958213,16001,11675226,28939904,88384755,224290735,88368754,261268625,-227465888,23558116,20942424,2818228,50484698,8414082]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r74,fg73r75,fg73r76,fg73r62,fg73r77,fg73r78,fg73r79,fg73r68,fg73r69],[4,172500280,47116232,41884848,1772855748,1034034748,158277936,427948428,359344392,7783484,158213932,989642296,-191583785,5636456,488268200,100969396,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r17,fg73r80,fg73r54,fg73r56,fg73r57,fg73r81,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r89],[1,43125070,11779058,250942408,16001,106987107,25242349,5837613,1409114,-32660578,10471212,4207041,349669381,286964057,127381840,14469952,130642313]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r38,fg73r23,fg73r55,fg73r56,fg73r57,fg73r76,fg73r91,fg73r81,fg73r83,fg73r84,fg73r87,fg73r88,fg73r92],[4,172500280,47116232,857757944,1187261224,146011688,573960116,100969396,23350452,290098284,156321745,5636456,41884848,16828164,509527360,57879808,1199247092]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r17,fg73r80,fg73r54,fg73r56,fg73r57,fg73r58,fg73r81,fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r89],[1,43125070,11779058,250942408,16001,106987107,25242349,5837613,14469952,1409114,-32660578,10471212,4207041,349669381,286964057,156321744,130642313]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r38,fg73r23,fg73r55,fg73r56,fg73r57,fg73r58,fg73r76,fg73r91,fg73r81,fg73r83,fg73r84,fg73r87,fg73r92],[4,172500280,47116232,857757944,1187261224,146011688,573960116,100969396,23350452,57879808,290098284,156321745,5636456,41884848,16828164,625286976,1199247092]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r17,fg73r54,fg73r56,fg73r57,fg73r93,fg73r94,fg73r91,fg73r81,fg73r83,fg73r84,fg73r85,fg73r86,fg73r95],[4,172500280,47116232,522569252,481200380,427948428,100969396,23350452,102653720,522633256,1,5636456,41884848,16828164,1398677524,625286976,57879808]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r17,fg73r54,fg73r56,fg73r57,fg73r58,fg73r91,fg73r81,fg73r83,fg73r84,fg73r96,fg73r97,fg73r87,fg73r98,fg73r99],[4,172500280,47116232,1003833636,427948428,100969396,23350452,57879808,156321745,5636456,41884848,16828164,1398677524,573960116,625286976,1147856228,1199247092]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r17,fg73r54,fg73r56,fg73r57,fg73r58,fg73r100,fg73r91,fg73r81,fg73r83,fg73r84,fg73r96,fg73r87,fg73r98,fg73r101],[4,172500280,47116232,481200380,427948428,100969396,23350452,57879808,522633256,156321745,5636456,41884848,16828164,-271875964,625286976,1147856228,625286976]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r17,fg73r54,fg73r57,fg73r74,fg73r102,fg73r94,fg73r76,fg73r100,fg73r103,fg73r91,fg73r81,fg73r68,fg73r69],[12,517500840,141348696,125654544,3011308896,1283845284,70051356,173639424,224609504,1303972576,3443568684,263927192,1875860928,468965235,16909368,302908188,50484492]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r17,fg73r54,fg73r56,fg73r57,fg73r74,fg73r102,fg73r94,fg73r76,fg73r100,fg73r103,fg73r81,fg73r104,fg73r105],[12,517500840,141348696,125654544,3011308896,1283845284,302908188,70051356,173639424,224609504,1303972576,3443568684,263927192,1875860928,16909368,468965235,50484492]⟩]
private theorem fg73k6:FQ.allOk 16 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r54,fg73r56,fg73r106,fg73r74,fg73r75,fg73r76,fg73r61,fg73r77,fg73r78,fg73r79,fg73r84,fg73r107],[4,172500280,47116232,41884848,110127028,202670388,427948428,100969396,989642296,201066456,7783484,989578292,158277936,-438994359,5636456,329990264,16828164,989642296]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r54,fg73r56,fg73r58,fg73r59,fg73r61,fg73r62,fg73r108,fg73r77,fg73r78,fg73r84,fg73r109,fg73r110,fg73r111],[4,172500280,47116232,41884848,546778152,427948428,100969396,57879808,886268832,755777904,333702194,646780990,-230501205,5636456,16828164,121331816,11675226,359415892]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r76,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r113],[4,172500280,47116232,41884848,1018467780,1173527480,158277936,427948428,100969396,116752260,312643488,359415892,1223146816,-230501205,5636456,254763680,16828164,11675226]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r61,fg73r62,fg73r108,fg73r77,fg73r78,fg73r84,fg73r114],[4,172500280,47116232,41884848,555937264,359415892,427948428,100969396,116752260,57879808,158277936,391782456,405816992,350320784,-230501205,5636456,16828164,11675226]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r109,fg73r115],[4,172500280,47116232,41884848,308795108,706518440,359415892,216654066,427948428,100969396,312643488,872890036,-230501205,5636456,254763680,16828164,175128390,11675226]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r61,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r116],[4,172500280,47116232,41884848,478102424,359415892,389238204,427948428,100969396,77834840,310099236,2544252,756137776,-230501205,5636456,252219428,16828164,1945871]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r117],[8,345000560,94232464,83769696,150581176,1257367200,718831784,783564912,855896856,201938792,77834840,625286976,1667945232,-461002410,11272912,509527360,33656328,1945871]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r17,fg73r73,fg73r54,fg73r56,fg73r58,fg73r59,fg73r61,fg73r62,fg73r77,fg73r78,fg73r84,fg73r118,fg73r119,fg73r111],[4,172500280,47116232,41884848,224345408,915590510,427948428,100969396,57879808,195133076,410210026,289128736,-230501205,5636456,16828164,11675226,390141336,350256780]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r113],[4,172500280,47116232,41884848,659051888,1173527480,359415892,158277936,427948428,100969396,116752260,312643488,1223146816,-230501205,5636456,254763680,16828164,11675226]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r119,fg73r114],[4,172500280,47116232,41884848,473013920,359415892,391782456,427948428,100969396,116752260,312643488,756137776,-230501205,5636456,254763680,16828164,41461672,11675226]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r118,fg73r119,fg73r115],[4,172500280,47116232,41884848,356261660,242663632,508534716,427948428,100969396,312643488,756137776,-230501205,5636456,254763680,16828164,5837613,70649737,5837613]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r119,fg73r116],[4,172500280,47116232,41884848,473013920,359415892,391782456,427948428,100969396,77834840,312643488,756137776,-230501205,5636456,254763680,16828164,2544252,1945871]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r17,fg73r38,fg73r54,fg73r56,fg73r58,fg73r59,fg73r61,fg73r62,fg73r77,fg73r78,fg73r84,fg73r118,fg73r120],[4,172500280,47116232,41884848,175064386,224345408,430153900,427948428,100969396,57879808,625286976,625286976,289128736,-230501205,5636456,16828164,11675226,350256780]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r74,fg73r76,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r109,fg73r121],[4,172500280,47116232,41884848,706518440,142825830,216654066,427948428,100969396,312643488,216590062,872890036,-230501205,5636456,254763680,16828164,175128390,11675226]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r73,fg73r54,fg73r56,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r122,fg73r123,fg73r111],[20,862501400,235581160,209424240,792790735,733933000,4385548600,2139742140,504846980,1563217440,4295756840,-1152506025,28182280,1273818400,84140820,15166477,43209653,1645414690]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r73,fg73r54,fg73r56,fg73r124,fg73r74,fg73r61,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r122,fg73r125,fg73r111],[20,862501400,235581160,209424240,3449953215,2139742140,504846980,870465355,633894350,929323090,2567370720,-1152506025,28182280,344495310,84140820,15166477,43209653,1645414690]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r76,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r114],[4,172500280,47116232,41884848,473013920,317954220,391782456,427948428,100969396,116752260,312643488,41461672,756137776,-230501205,5636456,254763680,16828164,11675226]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r122,fg73r126],[44,1897503080,518278552,460733328,1470333898,6720932500,3603318032,4309607016,4707432708,1110663356,3439078368,9251533616,-2535513255,62001016,2802400480,185109804,35025678,93401808]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r73,fg73r54,fg73r56,fg73r124,fg73r74,fg73r61,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r122,fg73r127,fg73r111],[500,21562535000,5889529000,5235606000,84304395990,53493553500,12621174500,19385102960,12390586510,26689849490,60727495760,-28812650625,704557000,5155610510,2103520500,422371578,172838612,40703270720]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r76,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r116],[4,172500280,47116232,41884848,473013920,356871640,391782456,427948428,100969396,77834840,312643488,2544252,756137776,-230501205,5636456,254763680,16828164,1945871]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r73,fg73r54,fg73r56,fg73r58,fg73r59,fg73r61,fg73r62,fg73r77,fg73r78,fg73r84,fg73r122,fg73r128,fg73r111],[260,11212518200,3062555080,2722515120,21335809640,44633343530,27816647820,6563010740,3762187520,4854556540,22749104990,33375819360,-14982578325,366369640,1093830660,240373854,43209653,20958294440]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r73,fg73r54,fg73r56,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r129,fg73r123,fg73r111],[60,2587504200,706743480,628272720,1089221660,1291810380,14369963960,6419226420,1514540940,4689652320,12280611440,-3457518075,84546840,3821455200,252422460,60665908,114462482,5391238380]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r73,fg73r54,fg73r56,fg73r124,fg73r74,fg73r61,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r129,fg73r125,fg73r111],[60,2587504200,706743480,628272720,10880686340,6419226420,1514540940,2990557990,1901683050,2787969270,7702112160,-3457518075,84546840,1033485930,252422460,60665908,114462482,5391238380]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r74,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r129,fg73r126],[20,862501400,235581160,209424240,755897785,3532592200,1797079460,1958912280,2139742140,504846980,1563217440,4364450180,-1152506025,28182280,1273818400,84140820,17512839,40863291]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r73,fg73r54,fg73r56,fg73r124,fg73r74,fg73r61,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r129,fg73r127,fg73r111],[380,16387526600,4476042040,3979060560,67957159470,40655100660,9592092620,17604804980,9754743010,19946388350,46490794040,-21897614475,535463320,4256161250,1598675580,422371578,114462482,34144509740]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r73,fg73r54,fg73r56,fg73r124,fg73r74,fg73r61,fg73r62,fg73r77,fg73r78,fg73r79,fg73r84,fg73r129,fg73r128,fg73r111],[400,17250028000,4711623200,4188484800,72919450540,42794842800,10096939600,19555511660,12677887000,18586461800,51347414400,-23050120500,563645600,6889906200,1682816400,480747708,57231241,35941589200]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r130,fg73r131,fg73r61,fg73r62,fg73r77,fg73r78,fg73r132,fg73r84],[4,172500280,47116232,41884848,549218746,1988542708,74300544,181917598,427948428,100969396,8880500,81230260,118448338,1497396376,-276209465,5636456,14469952,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r130,fg73r131,fg73r61,fg73r62,fg73r77,fg73r78,fg73r132,fg73r68,fg73r69],[4,172500280,47116232,41884848,549218746,1988542708,74300544,181917598,427948428,8880500,81230260,118448338,1497396376,-276209465,5636456,14469952,100969396,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r130,fg73r61,fg73r62,fg73r133,fg73r108,fg73r134,fg73r135,fg73r132,fg73r69],[4,172500280,47116232,41884848,808874956,74300544,222532728,427948428,100969396,8880500,240293728,826332240,81230260,508603616,-276209465,5636456,14469952,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r61,fg73r62,fg73r133,fg73r108,fg73r134,fg73r135,fg73r136,fg73r132,fg73r69],[12,517500840,141348696,125654544,2604234868,436033632,454466184,1283845284,302908188,720881184,2461235720,350256780,1543571848,-864150395,16909368,8880500,43409856,50484492]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r17,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r134,fg73r135,fg73r136,fg73r107,fg73r69],[4,172500280,47116232,41884848,102043740,22192200,427948428,100969396,872890036,57879808,158277936,615112612,391782456,-438994359,5636456,7783484,989642296,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r62,fg73r134,fg73r135,fg73r79,fg73r110,fg73r69],[4,172500280,47116232,41884848,133666718,1173527480,359415892,158277936,427948428,100969396,116752260,312643488,1223146816,-230501205,5636456,254763680,11675226,16828164]⟩]
private theorem fg73k7:FQ.allOk 17 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r38,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r62,fg73r134,fg73r135,fg73r118,fg73r69],[4,172500280,47116232,41884848,49153014,556065272,427948428,100969396,350256780,57879808,625286976,125911372,625286976,289128736,-230501205,5636456,11675226,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r74,fg73r76,fg73r62,fg73r134,fg73r135,fg73r79,fg73r109,fg73r121,fg73r69],[4,172500280,47116232,41884848,706518440,142825830,216654066,427948428,100969396,312643488,216590062,872890036,-230501205,5636456,254763680,175128390,11675226,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r17,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r134,fg73r135,fg73r136,fg73r122,fg73r69],[300,12937521000,3533717400,3141363600,6416227630,23931366660,32096132100,7572704700,58044435480,4340985600,11870845200,46133445900,29383684200,-16842889615,422734200,88940152,742231722,1262112300]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r17,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r62,fg73r134,fg73r135,fg73r129,fg73r69],[4,172500280,47116232,41884848,138209246,144448288,427948428,100969396,817265820,57879808,158277936,503864180,391782456,55624216,-230501205,5636456,11675226,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r130,fg73r61,fg73r62,fg73r133,fg73r108,fg73r137,fg73r138,fg73r132,fg73r69],[4,172500280,47116232,41884848,808874956,74300544,222532728,427948428,100969396,8880500,240293728,826332240,81230260,508603616,276209465,5636456,14469952,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r61,fg73r62,fg73r133,fg73r108,fg73r137,fg73r138,fg73r136,fg73r132,fg73r69],[12,517500840,141348696,125654544,2604234868,436033632,454466184,1283845284,302908188,720881184,2461235720,350256780,1543571848,864150395,16909368,8880500,43409856,50484492]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r17,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r137,fg73r138,fg73r136,fg73r107,fg73r69],[4,172500280,47116232,41884848,102043740,22192200,427948428,100969396,872890036,57879808,158277936,615112612,391782456,438994359,5636456,7783484,989642296,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r112,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r106,fg73r74,fg73r62,fg73r137,fg73r138,fg73r79,fg73r110,fg73r69],[4,172500280,47116232,41884848,133666718,1173527480,359415892,158277936,427948428,100969396,116752260,312643488,1223146816,230501205,5636456,254763680,11675226,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r38,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r62,fg73r137,fg73r138,fg73r118,fg73r69],[4,172500280,47116232,41884848,49153014,556065272,427948428,100969396,350256780,57879808,625286976,125911372,625286976,289128736,230501205,5636456,11675226,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r38,fg73r72,fg73r73,fg73r54,fg73r56,fg73r74,fg73r76,fg73r62,fg73r137,fg73r138,fg73r79,fg73r109,fg73r121,fg73r69],[4,172500280,47116232,41884848,706518440,142825830,216654066,427948428,100969396,312643488,216590062,872890036,230501205,5636456,254763680,175128390,11675226,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r17,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r137,fg73r138,fg73r136,fg73r122,fg73r69],[300,12937521000,3533717400,3141363600,6416227630,23931366660,32096132100,7572704700,58044435480,4340985600,11870845200,46133445900,29383684200,16842889615,422734200,88940152,742231722,1262112300]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r71,fg73r90,fg73r17,fg73r54,fg73r56,fg73r106,fg73r58,fg73r59,fg73r76,fg73r61,fg73r62,fg73r137,fg73r138,fg73r129,fg73r69],[4,172500280,47116232,41884848,138209246,144448288,427948428,100969396,817265820,57879808,158277936,503864180,391782456,55624216,230501205,5636456,11675226,16828164]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r54,fg73r55,fg73r56,fg73r58,fg73r130,fg73r76,fg73r91,fg73r81,fg73r83,fg73r84,fg73r85,fg73r87,fg73r139,fg73r109],[6,258750420,70674348,1327224872,252178528,389744114,151454094,86819712,35025678,359533792,548888423,8454684,62827272,25242246,179506038,937930464,2480220766,1257623222]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r17,fg73r54,fg73r55,fg73r56,fg73r58,fg73r91,fg73r81,fg73r83,fg73r84,fg73r85,fg73r87,fg73r139,fg73r109,fg73r118],[6,258750420,70674348,1634220147,130825700,322229884,319692758,151454094,86819712,548888423,8454684,62827272,25242246,819245254,937930464,3040631614,1257623222,17512839]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r17,fg73r54,fg73r55,fg73r56,fg73r58,fg73r91,fg73r81,fg73r83,fg73r84,fg73r85,fg73r87,fg73r139,fg73r109,fg73r122],[12,517500840,141348696,3268440294,28146880,527707508,756137776,302908188,173639424,1302093301,16909368,125654544,50484492,1171481468,1875860928,6665024528,1931485144,35025678]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r54,fg73r55,fg73r56,fg73r58,fg73r76,fg73r91,fg73r81,fg73r83,fg73r84,fg73r85,fg73r87,fg73r139,fg73r109,fg73r129],[6,258750420,70674348,1531541327,205477624,436445018,151454094,86819712,102678820,665640683,8454684,62827272,25242246,249557394,937930464,3274136134,1024118702,17512839]⟩,⟨[fg73r52,fg73r53,fg73r70,fg73r90,fg73r17,fg73r54,fg73r56,fg73r94,fg73r91,fg73r81,fg73r83,fg73r84,fg73r85,fg73r86,fg73r140,fg73r141,fg73r132,fg73r142],[4,172500280,47116232,872826032,200994956,427948428,100969396,1923660376,116752261,5636456,41884848,16828164,1398677524,158277936,1531877920,116752260,23350452,35522000]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r72,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r102,fg73r94,fg73r145,fg73r68,fg73r146,fg73r147,fg73r148,fg73r149],[1,11779058,10471212,287984295,261292620,106987106,1,25242349,5837613,14469952,25663433,130658311,43125070,201457043,62713324,1409114,156321745,4207041]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r74,fg73r102,fg73r145,fg73r68,fg73r146,fg73r147,fg73r148,fg73r150,fg73r151],[12,141348696,125654544,175642420,144657680,761212028,522633256,302908188,70051356,173639424,1528582080,517500840,3462751004,576917468,16909368,2398494184,130658311,50484492]⟩,⟨[fg73r143,fg73r83,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r93,fg73r74,fg73r102,fg73r145,fg73r68,fg73r146,fg73r77,fg73r152,fg73r148,fg73r66,fg73r151],[12,141348696,320300100,761212028,522633256,302908188,70051356,175642420,173639424,1352939660,517500840,3462751004,752559888,-79930207,16909368,2398494184,125654544,50484492]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r93,fg73r74,fg73r102,fg73r146,fg73r77,fg73r152,fg73r148,fg73r153,fg73r154,fg73r151],[12,141348696,125654544,320300100,761212028,522633256,302908188,70051356,175642420,173639424,1352939660,752559888,-79930207,16909368,2398494184,3462751004,-517500840,50484492]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r93,fg73r74,fg73r102,fg73r146,fg73r77,fg73r152,fg73r148,fg73r155,fg73r156,fg73r151],[12,141348696,125654544,320300100,761212028,522633256,302908188,70051356,175642420,173639424,1352939660,752559888,-79930207,16909368,2398494184,-3290250724,172500280,50484492]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r93,fg73r74,fg73r102,fg73r146,fg73r77,fg73r152,fg73r148,fg73r157,fg73r158,fg73r151],[12,141348696,125654544,320300100,761212028,522633256,302908188,70051356,175642420,173639424,1352939660,752559888,-79930207,16909368,2398494184,2945250164,517500840,50484492]⟩,⟨[fg73r143,fg73r144,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r74,fg73r102,fg73r145,fg73r68,fg73r146,fg73r159,fg73r160,fg73r65,fg73r151,fg73r148],[12,125654544,175642420,144657680,761212028,522633256,302908188,70051356,173639424,1528582080,517500840,3462751004,576917468,130658311,16909368,141348696,50484492,2398494184]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r73,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r161,fg73r162,fg73r163,fg73r164,fg73r165,fg73r166,fg73r167,fg73r168],[6,258750420,376279944,514151966,203906973,380606014,261316628,151454094,35025678,86819712,468965232,-159860414,526374887,925869102,70674348,62827272,8454684,25242246]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r38,fg73r23,fg73r55,fg73r64,fg73r57,fg73r58,fg73r146,fg73r164,fg73r169,fg73r66,fg73r170,fg73r171,fg73r172,fg73r87,fg73r173],[12,517500840,141348696,3287068756,398790076,1682635360,302908188,70051356,173639424,752559888,1851738204,-369930733,125654544,16909368,50484492,3558496288,1875860928,3480006312]⟩]
private theorem fg73k8:FQ.allOk 17 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r52,fg73r53,fg73r70,fg73r38,fg73r23,fg73r55,fg73r56,fg73r57,fg73r58,fg73r174,fg73r76,fg73r81,fg73r83,fg73r84,fg73r86,fg73r87,fg73r107,fg73r175,fg73r92],[3,129375210,35337174,1297270105,167626507,488587828,75727047,17512839,43409856,585200717,391926936,4227342,31413636,12621123,468965235,468965232,585200717,585200717,1658989259]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r145,fg73r68,fg73r146,fg73r178,fg73r147,fg73r179,fg73r149],[20,235581160,209424240,2932327684,1985237772,1356349224,469188652,1670553488,504846980,116752260,289399040,1042144960,862501400,2573259428,1254266480,181985179,28182280,2398494184,84140820]⟩,⟨[fg73r143,fg73r83,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r145,fg73r68,fg73r146,fg73r77,fg73r152,fg73r179,fg73r66,fg73r151],[20,235581160,2932327684,1985237772,1356349224,469188652,1670553488,504846980,116752260,289399040,1042144960,862501400,2573259428,1254266480,266532019,28182280,2398494184,209424240,84140820]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r77,fg73r152,fg73r179,fg73r153,fg73r154,fg73r151],[20,235581160,209424240,1254266480,1678061204,730971292,1356349224,469188652,1670553488,504846980,116752260,289399040,1042144960,266532019,28182280,2398494184,2573259428,-862501400,84140820]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r77,fg73r152,fg73r179,fg73r155,fg73r156,fg73r151],[60,706743480,628272720,3762799440,5034183612,2192913876,4069047672,1407565956,5011660464,1514540940,350256780,868197120,3126434880,799596057,84546840,7195482552,-6857276884,862501400,252422460]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r146,fg73r77,fg73r152,fg73r179,fg73r157,fg73r158,fg73r151],[20,235581160,209424240,2932327684,1985237772,1356349224,469188652,1670553488,504846980,116752260,289399040,1042144960,1254266480,266532019,28182280,2398494184,1710758028,862501400,84140820]⟩,⟨[fg73r143,fg73r144,fg73r17,fg73r54,fg73r64,fg73r57,fg73r74,fg73r177,fg73r145,fg73r68,fg73r146,fg73r180,fg73r181,fg73r182,fg73r159,fg73r160,fg73r65,fg73r151,fg73r179],[6,62827272,1531254323,382244251,151454094,35025678,86819712,254763680,258750420,361909466,804539042,259678391,519500788,168580707,66148274,8454684,70674348,25242246,254763680]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r72,fg73r54,fg73r64,fg73r183,fg73r74,fg73r102,fg73r177,fg73r145,fg73r146,fg73r181,fg73r182,fg73r184,fg73r160,fg73r137,fg73r151],[4,47116232,41884848,1215820692,574507940,427948428,100969396,23350452,57879808,439476004,23350452,172500280,361343128,444745788,87139380,802838680,5636456,177359217,16828164]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r72,fg73r54,fg73r64,fg73r183,fg73r74,fg73r102,fg73r177,fg73r145,fg73r146,fg73r181,fg73r182,fg73r184,fg73r185,fg73r84,fg73r151],[4,47116232,41884848,1215820692,574507940,427948428,100969396,23350452,57879808,439476004,23350452,172500280,361343128,444745788,87139380,802838680,160449849,5636456,16828164]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r72,fg73r54,fg73r64,fg73r183,fg73r74,fg73r102,fg73r177,fg73r145,fg73r146,fg73r181,fg73r182,fg73r184,fg73r186,fg73r152,fg73r151],[4,47116232,41884848,1215820692,574507940,427948428,100969396,23350452,57879808,439476004,23350452,172500280,361343128,444745788,87139380,802838680,160449849,5636456,16828164]⟩,⟨[fg73r143,fg73r53,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r93,fg73r74,fg73r102,fg73r68,fg73r146,fg73r162,fg73r65,fg73r187,fg73r188,fg73r189,fg73r190,fg73r171],[3,129375210,80075025,190303007,130658314,75727047,17512839,43910605,43409856,338234915,736312541,188139972,-79930207,35337174,31413636,299811773,4227342,299811773,12621123]⟩,⟨[fg73r143,fg73r53,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r93,fg73r74,fg73r102,fg73r68,fg73r146,fg73r162,fg73r65,fg73r187,fg73r189,fg73r190,fg73r188,fg73r171],[3,129375210,80075025,190303007,130658314,75727047,17512839,43910605,43409856,338234915,736312541,188139972,-79930207,35337174,31413636,4227342,299811773,299811773,12621123]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r74,fg73r102,fg73r68,fg73r146,fg73r162,fg73r191,fg73r192,fg73r66,fg73r193,fg73r190,fg73r194],[3,129375210,43910605,36164420,190303007,130658314,75727047,17512839,43409856,382145520,736312541,144229367,-79930207,299811773,35337174,31413636,4227342,299811773,12621123]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r74,fg73r102,fg73r68,fg73r146,fg73r162,fg73r192,fg73r66,fg73r193,fg73r190,fg73r191,fg73r194],[3,129375210,43910605,36164420,190303007,130658314,75727047,17512839,43409856,382145520,736312541,144229367,-79930207,35337174,31413636,4227342,299811773,299811773,12621123]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r74,fg73r102,fg73r146,fg73r162,fg73r164,fg73r192,fg73r195,fg73r167,fg73r190,fg73r196,fg73r197],[3,129375210,43910605,36164420,190303007,130658314,75727047,17512839,43409856,382145520,144229367,-79930207,462934551,35337174,31413636,4227342,299811773,299811773,12621123]⟩,⟨[fg73r143,fg73r53,fg73r144,fg73r38,fg73r176,fg73r23,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r146,fg73r198,fg73r199,fg73r134,fg73r65,fg73r200,fg73r151],[12,517500840,125654544,3912355732,1153961168,398790076,1682635360,302908188,70051356,173639424,625286976,1706758084,752559888,1700758168,-1779248144,500070845,141348696,16909368,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r199,fg73r201,fg73r69,fg73r194],[20,862501400,235581160,209424240,1254266480,1678061204,730971292,1356349224,469188652,1670553488,504846980,116752260,289399040,1042144960,1710758028,-2398494184,266532019,28182280,84140820]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r199,fg73r202,fg73r65,fg73r187,fg73r203,fg73r197],[20,862501400,1254266480,1678061204,730971292,1356349224,469188652,1670553488,504846980,116752260,289399040,1042144960,1710758028,-2398494184,266532019,235581160,209424240,28182280,84140820]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r38,fg73r176,fg73r23,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r146,fg73r199,fg73r169,fg73r66,fg73r170,fg73r171,fg73r204],[12,517500840,141348696,3912355732,2854719336,398790076,1682635360,302908188,70051356,173639424,625286976,5108274420,752559888,-3480006312,500070845,125654544,16909368,50484492,3401516336]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r112,fg73r17,fg73r54,fg73r64,fg73r57,fg73r58,fg73r199,fg73r164,fg73r169,fg73r66,fg73r170,fg73r171,fg73r172,fg73r85,fg73r87,fg73r205],[4,172500280,47116232,250853296,1003833636,427948428,100969396,23350452,57879808,522633256,1662512580,-113748945,41884848,5636456,16828164,1670553488,1398677524,625286976,522633256]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r112,fg73r17,fg73r54,fg73r64,fg73r57,fg73r58,fg73r68,fg73r199,fg73r169,fg73r66,fg73r170,fg73r171,fg73r85,fg73r87,fg73r206,fg73r207],[4,172500280,47116232,250853296,1003833636,427948428,100969396,23350452,57879808,8040908,-312643488,95070241,41884848,5636456,16828164,1398677524,625286976,312643488,835276744]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r93,fg73r68,fg73r199,fg73r169,fg73r66,fg73r170,fg73r171,fg73r85,fg73r208,fg73r209],[20,862501400,235581160,1254266480,1678061204,469188652,1670553488,504846980,116752260,3126434880,1710758028,-2398494184,266532019,209424240,28182280,84140820,311173668,289399040,2398494184]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r68,fg73r146,fg73r199,fg73r169,fg73r66,fg73r170,fg73r171,fg73r96,fg73r210,fg73r87],[20,862501400,235581160,2932327684,469188652,1670553488,504846980,116752260,289399040,1710758028,1254266480,-2398494184,266532019,209424240,28182280,84140820,-943092812,-2398494184,3126434880]⟩,⟨[fg73r143,fg73r53,fg73r144,fg73r112,fg73r17,fg73r54,fg73r64,fg73r183,fg73r177,fg73r146,fg73r211,fg73r199,fg73r212,fg73r164,fg73r213,fg73r65,fg73r84,fg73r214,fg73r151],[12,517500840,125654544,423950492,1546428984,1283845284,302908188,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,-828628395,141348696,16909368,43409856,50484492]⟩,⟨[fg73r143,fg73r53,fg73r144,fg73r38,fg73r176,fg73r54,fg73r64,fg73r74,fg73r211,fg73r212,fg73r164,fg73r213,fg73r65,fg73r84,fg73r79,fg73r215,fg73r151,fg73r216,fg73r217],[44,1897503080,460733328,3573967944,5293204180,4707432708,1110663356,3439078368,1315907776,4403484964,1526075644,-1251238395,518278552,62001016,2802400480,1345480852,185109804,6766255736,256854972]⟩,⟨[fg73r143,fg73r53,fg73r144,fg73r17,fg73r54,fg73r64,fg73r74,fg73r146,fg73r199,fg73r164,fg73r213,fg73r65,fg73r84,fg73r79,fg73r218,fg73r215,fg73r219,fg73r151,fg73r220],[4,172500280,41884848,1345120339,427948428,100969396,312643488,1209667081,553197278,1723640624,-230501205,47116232,5636456,254763680,247434575,189010443,11675226,16828164,828227474]⟩,⟨[fg73r143,fg73r53,fg73r144,fg73r90,fg73r176,fg73r54,fg73r64,fg73r74,fg73r211,fg73r199,fg73r164,fg73r213,fg73r65,fg73r84,fg73r79,fg73r221,fg73r222,fg73r151,fg73r85],[12,517500840,125654544,1202926058,237416904,1283845284,302908188,937930464,1419038044,3669440448,3514466924,-691503615,141348696,16909368,764291040,657832290,35025678,50484492,5554378422]⟩,⟨[fg73r143,fg73r53,fg73r144,fg73r112,fg73r38,fg73r54,fg73r64,fg73r74,fg73r146,fg73r211,fg73r199,fg73r164,fg73r213,fg73r65,fg73r84,fg73r79,fg73r223,fg73r224,fg73r151],[12,517500840,125654544,1089437872,2034964080,1283845284,302908188,937930464,6230996652,2590473028,6946328496,5382503084,-1041760395,141348696,16909368,764291040,1175347368,70051356,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r112,fg73r17,fg73r54,fg73r64,fg73r183,fg73r177,fg73r146,fg73r211,fg73r199,fg73r212,fg73r164,fg73r186,fg73r225,fg73r214,fg73r151],[12,517500840,141348696,125654544,423950492,1546428984,1283845284,302908188,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,828628395,16909368,43409856,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r112,fg73r38,fg73r54,fg73r64,fg73r74,fg73r146,fg73r199,fg73r212,fg73r164,fg73r186,fg73r225,fg73r79,fg73r218,fg73r219,fg73r151],[12,517500840,141348696,125654544,155419792,2545819736,1283845284,302908188,937930464,116032516,831364360,1656454948,3514466924,691503615,16909368,764291040,481107580,35025678,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r90,fg73r54,fg73r64,fg73r74,fg73r146,fg73r211,fg73r199,fg73r212,fg73r226,fg73r164,fg73r186,fg73r225,fg73r79,fg73r222,fg73r151],[12,517500840,141348696,125654544,545093768,1283845284,302908188,937930464,1078247676,222139528,316161804,954574614,479740806,3514466924,691503615,16909368,764291040,35025678,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r112,fg73r38,fg73r54,fg73r64,fg73r74,fg73r146,fg73r211,fg73r199,fg73r164,fg73r186,fg73r225,fg73r79,fg73r223,fg73r224,fg73r151],[12,517500840,141348696,125654544,1089437872,2034964080,1283845284,302908188,937930464,6230996652,2590473028,6946328496,5382503084,1041760395,16909368,764291040,1175347368,70051356,50484492]⟩]
private theorem fg73k9:FQ.allOk 18 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r112,fg73r17,fg73r54,fg73r64,fg73r183,fg73r177,fg73r146,fg73r211,fg73r199,fg73r212,fg73r164,fg73r152,fg73r227,fg73r214,fg73r151],[12,517500840,141348696,125654544,423950492,1546428984,1283845284,302908188,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,16909368,828628395,43409856,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r112,fg73r38,fg73r54,fg73r64,fg73r74,fg73r146,fg73r199,fg73r212,fg73r164,fg73r152,fg73r227,fg73r79,fg73r218,fg73r219,fg73r151],[12,517500840,141348696,125654544,155419792,2545819736,1283845284,302908188,937930464,116032516,831364360,1656454948,3514466924,16909368,691503615,764291040,481107580,35025678,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r90,fg73r54,fg73r64,fg73r74,fg73r146,fg73r211,fg73r199,fg73r212,fg73r226,fg73r164,fg73r152,fg73r227,fg73r79,fg73r222,fg73r151],[12,517500840,141348696,125654544,545093768,1283845284,302908188,937930464,1078247676,222139528,316161804,954574614,479740806,3514466924,16909368,691503615,764291040,35025678,50484492]⟩,⟨[fg73r143,fg73r53,fg73r83,fg73r144,fg73r112,fg73r38,fg73r54,fg73r64,fg73r74,fg73r146,fg73r211,fg73r199,fg73r164,fg73r152,fg73r227,fg73r79,fg73r223,fg73r224,fg73r151],[12,517500840,141348696,125654544,1089437872,2034964080,1283845284,302908188,937930464,6230996652,2590473028,6946328496,5382503084,16909368,1041760395,764291040,1175347368,70051356,50484492]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r59,fg73r177,fg73r211,fg73r199,fg73r212,fg73r228,fg73r154,fg73r203,fg73r229],[42,494720436,439790904,3473381378,3057651585,2104730649,2388727845,1060178658,245179746,607737984,6585527502,4383680250,839421770,-1865414940,186880593,-2418686186,-1811252940,59182788,176695722]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r59,fg73r177,fg73r211,fg73r199,fg73r212,fg73r155,fg73r156,fg73r203,fg73r229],[42,494720436,439790904,3473381378,3057651585,2104730649,2388727845,1060178658,245179746,607737984,6585527502,4383680250,839421770,-1865414940,186880593,-1814935206,603750980,59182788,176695722]⟩,⟨[fg73r143,fg73r83,fg73r144,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r199,fg73r212,fg73r157,fg73r158,fg73r203,fg73r229],[6,70674348,62827272,376279944,556724765,645742618,193679152,300675807,341246835,151454094,35025678,86819712,312643488,-506322640,266532019,86776178,258750420,8454684,25242246]⟩]
private theorem fg73k10:FQ.allOk 18 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r143,fg73r83,fg73r144,fg73r17,fg73r38,fg73r54,fg73r55,fg73r64,fg73r57,fg73r74,fg73r177,fg73r230,fg73r231,fg73r145,fg73r68,fg73r146,fg73r178,fg73r147,fg73r179,fg73r151],[60,706743480,628272720,8796983052,5376915236,1407565956,5011660464,1514540940,350256780,868197120,2547636800,4647845752,4647845752,2587504200,7719778284,3762799440,545955537,84546840,7195482552,252422460]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r162,fg73r65,fg73r187,fg73r189,fg73r232,fg73r233,fg73r171],[10,431250700,627133240,839030602,365485646,678174612,234594326,835276744,252423490,58376130,144699520,521072480,855379014,533064038,117790580,104712120,14091140,299811773,299811773,42070410]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r162,fg73r192,fg73r66,fg73r193,fg73r232,fg73r234,fg73r194],[10,431250700,627133240,839030602,365485646,678174612,234594326,835276744,252423490,58376130,144699520,521072480,855379014,533064038,117790580,104712120,14091140,299811773,299811773,42070410]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r162,fg73r192,fg73r195,fg73r167,fg73r232,fg73r235,fg73r197],[10,431250700,627133240,839030602,365485646,678174612,234594326,835276744,252423490,58376130,144699520,521072480,855379014,533064038,117790580,104712120,14091140,299811773,299811773,42070410]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r162,fg73r164,fg73r192,fg73r195,fg73r167,fg73r232,fg73r236,fg73r197],[10,431250700,627133240,839030602,365485646,678174612,234594326,835276744,252423490,58376130,144699520,521072480,533064038,343868078,117790580,104712120,14091140,299811773,299811773,42070410]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r68,fg73r162,fg73r235,fg73r192,fg73r195,fg73r167,fg73r232,fg73r197],[10,431250700,627133240,839030602,365485646,678174612,234594326,835276744,252423490,58376130,144699520,521072480,855379014,533064038,299811773,117790580,104712120,14091140,299811773,42070410]⟩,⟨[fg73r143,fg73r53,fg73r112,fg73r17,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r161,fg73r68,fg73r146,fg73r162,fg73r237,fg73r238,fg73r167,fg73r232,fg73r168],[1,43125070,23670795,92021960,71253420,33767309,73219798,25242349,5837613,14469952,17747660,51539382,23690643,39042529,32690651,11779058,10471212,1409114,22250270,4207041]⟩,⟨[fg73r143,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r74,fg73r102,fg73r145,fg73r146,fg73r162,fg73r239,fg73r240,fg73r153,fg73r241,fg73r242,fg73r190,fg73r196,fg73r243],[3,43910605,36164420,190303007,130658314,75727047,17512839,43409856,382145520,129375210,144229367,-79930207,35337174,31413636,85140987,12621123,4227342,287129747,195136691,12682026]⟩,⟨[fg73r143,fg73r112,fg73r17,fg73r73,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r161,fg73r162,fg73r163,fg73r240,fg73r153,fg73r241,fg73r242,fg73r244,fg73r245,fg73r243,fg73r154],[6,376279944,463423862,153178869,380606014,261316628,151454094,35025678,86819712,468965232,-159860414,526374887,62827272,170281974,25242246,8454684,70674348,113311764,25364052,-258750420]⟩,⟨[fg73r143,fg73r112,fg73r17,fg73r73,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r161,fg73r162,fg73r163,fg73r240,fg73r241,fg73r242,fg73r244,fg73r245,fg73r243,fg73r155,fg73r156],[6,376279944,463423862,153178869,380606014,261316628,151454094,35025678,86819712,468965232,-159860414,526374887,62827272,25242246,8454684,70674348,113311764,25364052,-84031834,86250140]⟩,⟨[fg73r143,fg73r112,fg73r17,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r161,fg73r145,fg73r146,fg73r162,fg73r163,fg73r240,fg73r246,fg73r247,fg73r243,fg73r244,fg73r190,fg73r158],[3,114695313,191844826,190303007,130658314,75727047,17512839,43409856,234482616,44234223,73444659,-79930207,226465114,31413636,12621123,4227342,25242246,35337174,44095662,85140987]⟩]
private theorem fg73k11:FQ.allOk 19 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r143,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r145,fg73r162,fg73r65,fg73r237,fg73r238,fg73r153,fg73r246,fg73r248,fg73r232,fg73r249],[10,627133240,839030602,365485646,678174612,234594326,835276744,252423490,58376130,144699520,521072480,431250700,533064038,49105167,68685413,104712120,1286629714,42070410,14091140,257538353,42273420]⟩,⟨[fg73r143,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r145,fg73r162,fg73r237,fg73r238,fg73r250,fg73r153,fg73r246,fg73r248,fg73r232,fg73r251],[7,438993268,528395221,177271685,415796028,183858095,565051654,176696443,40863291,101289664,364750736,301875490,333860693,82453406,53784711,19513773,979209067,29449287,9863798,195136691,49105167]⟩,⟨[fg73r143,fg73r112,fg73r17,fg73r38,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r145,fg73r162,fg73r237,fg73r238,fg73r153,fg73r252,fg73r242,fg73r251,fg73r253,fg73r232],[1,62713324,69888799,17862883,53803200,28130853,78856254,25242349,5837613,14469952,52107248,43125070,43963563,11779058,10471212,134290777,4207041,1409114,11678551,3264469,26477612]⟩,⟨[fg73r143,fg73r112,fg73r17,fg73r176,fg73r54,fg73r55,fg73r64,fg73r57,fg73r58,fg73r177,fg73r94,fg73r161,fg73r145,fg73r162,fg73r237,fg73r238,fg73r153,fg73r252,fg73r242,fg73r251,fg73r232],[13,815273212,908554387,769535987,406231862,984600529,328150537,75888969,188109376,607299837,121592319,44345421,560625910,612057092,153127754,136125756,1745780101,54691533,18318482,109383066,344208956]⟩]
private theorem fg73k12:FQ.allOk 20 fg73c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG128x68p4d70966041:MixRules62 .aux 128 ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x1 d2x2 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 fg73k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (FQ.f8 fg73k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0)
      ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d3x0)
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 18 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d5x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d5x0
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 22 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 24 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 25 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut rb ez erz z0x0 z0x1 d0x0 d1x1 d1x2
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k4 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k7 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k4 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 fg73k3 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 fg73k1 0 d3x0 d4x0 d5x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez z0x0 z0x1 d0x1 d0x2 d3x0 d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 5 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 5 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 12 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 12 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 15 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 fg73k0 1 d3x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (FQ.f1 fg73k0 1 d3x1 d5x0)
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d6x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d1x5 ve d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k6 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 17 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 18 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 0 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos ut av yn ya cm hg ie z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 19 ζ h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 20 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 21 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 22 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 2 ζ h.q.hL h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 5 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 fg73k2 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 23 ζ h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 6 ζ h.q.hX h.q.hi h.bi h.cz h.pay.pos ut av cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2 d2x0
    ·exact False.elim (FQ.f3 fg73k2 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 7 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 8 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 10 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 11 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 11 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 1 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 2 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hk g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 3 hg d2x1 d3x0)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 3 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur hg ie hk lmu2 xmu2 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur hg ie hk lmu2 xmu2 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur hg ie hk lmu xmu wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hL lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 1 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 7 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k12 3 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av uk ur cm hk lmu xmu g0x0 y2 y d0x0 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 fg73k0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 8 ζ h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 9 ζ h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k11 10 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hk rv xmu y2 y d0x0 d1x0 d2x0 d3x1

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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 fg73k4 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 fg73k4 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 18 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k8 25 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 22 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 23 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact False.elim (FQ.f9 fg73k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 24 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 25 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
     ·exact False.elim (FQ.f6 fg73k3 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k9 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k10 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPay69PriceProofG12863N2
