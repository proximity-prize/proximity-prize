import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofF6463x64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpe27472f8e0r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpe27472f8e0r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpe27472f8e0r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lpe27472f8e0r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lpe27472f8e0r4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpe27472f8e0r5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpe27472f8e0r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpe27472f8e0r7:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpe27472f8e0r8:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpe27472f8e0r9:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpe27472f8e0r10:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpe27472f8e0r11:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lpe27472f8e0r12:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lpe27472f8e0r13:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lpe27472f8e0r14:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpe27472f8e0r15:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def lpe27472f8e0r16:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpe27472f8e0r17:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpe27472f8e0r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lpe27472f8e0r19:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lpe27472f8e0r20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpe27472f8e0r21:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpe27472f8e0r22:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpe27472f8e0r23:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lpe27472f8e0r24:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpe27472f8e0r25:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def lpe27472f8e0r26:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpe27472f8e0r27:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpe27472f8e0r28:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpe27472f8e0r29:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpe27472f8e0r30:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpe27472f8e0r31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpe27472f8e0r32:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpe27472f8e0r33:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpe27472f8e0r34:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpe27472f8e0r35:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpe27472f8e0r36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lpe27472f8e0r37:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lpe27472f8e0r38:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-17008199340) (.v 2))) (.mul (951949758) (.v 3))) (.mul (23782710275) (.sub (.v 4) (.v 5)))) (.mul (-24734644033) (.v 6))) (.mul (951941758) (.sub (.v 7) (.v 5)))) (.mul (8038768506) (.v 8))) (.mul (1328465767) (.v 9))) (.mul (7860092163) (.v 10))) (.mul (100) (.v 11))) (.mul (785200542) (.v 12))) (.mul (446598250) (.v 13))) (.k 0)
private noncomputable def lpe27472f8e0r39:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpe27472f8e0r40:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpe27472f8e0r41:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpe27472f8e0r42:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpe27472f8e0r43:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpe27472f8e0r44:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpe27472f8e0r45:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpe27472f8e0r46:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpe27472f8e0r47:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpe27472f8e0r48:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpe27472f8e0r49:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpe27472f8e0r50:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpe27472f8e0r51:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lpe27472f8e0r52:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpe27472f8e0r53:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpe27472f8e0r54:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpe27472f8e0r55:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpe27472f8e0r56:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpe27472f8e0r57:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpe27472f8e0r58:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lpe27472f8e0r59:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe27472f8e0r60:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe27472f8e0r61:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpe27472f8e0r62:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpe27472f8e0r63:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpe27472f8e0r64:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpe27472f8e0r65:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpe27472f8e0r66:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpe27472f8e0r67:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpe27472f8e0r68:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpe27472f8e0r69:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpe27472f8e0r70:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpe27472f8e0r71:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpe27472f8e0r72:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lpe27472f8e0r73:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe27472f8e0r74:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpe27472f8e0r75:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpe27472f8e0r76:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpe27472f8e0r77:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpe27472f8e0r78:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpe27472f8e0r79:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpe27472f8e0r80:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpe27472f8e0r81:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpe27472f8e0r82:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpe27472f8e0r83:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpe27472f8e0r84:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r85:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r86:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpe27472f8e0r87:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpe27472f8e0r88:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r89:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r90:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpe27472f8e0r91:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpe27472f8e0r92:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpe27472f8e0r93:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpe27472f8e0r94:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpe27472f8e0r95:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpe27472f8e0r96:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpe27472f8e0r97:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r98:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpe27472f8e0r99:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpe27472f8e0r100:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def lpe27472f8e0r101:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-17008199340) (.v 2))) (.mul (951949758) (.v 3))) (.mul (23782710275) (.sub (.v 4) (.v 5)))) (.mul (-24734644033) (.v 6))) (.mul (951941758) (.sub (.v 7) (.v 5)))) (.mul (8038768506) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1328465767) (.v 9))) (.mul (7860092163) (.v 10))) (.mul (-16538743677) (.v 11))) (.mul (100) (.v 12))) (.mul (785200542) (.v 13))) (.mul (446598250) (.v 14))) (.k 0)
private noncomputable def lpe27472f8e0r102:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lpe27472f8e0r103:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpe27472f8e0r104:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lpe27472f8e0r105:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lpe27472f8e0r106:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpe27472f8e0r107:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 14)
private noncomputable def lpe27472f8e0r108:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpe27472f8e0r109:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpe27472f8e0r110:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lpe27472f8e0r111:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe27472f8e0r112:FQ.R:=.le (.mul (-15) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r113:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpe27472f8e0r114:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lpe27472f8e0r115:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lpe27472f8e0r116:FQ.R:=.le (.mul (6) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r117:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe27472f8e0r118:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def lpe27472f8e0r119:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def lpe27472f8e0r120:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpe27472f8e0r121:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpe27472f8e0r122:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpe27472f8e0r123:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lpe27472f8e0r124:FQ.R:=.le (.mul (30) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r125:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lpe27472f8e0r126:FQ.R:=.le (.mul (-13) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r127:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def lpe27472f8e0r128:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpe27472f8e0r129:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpe27472f8e0r130:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpe27472f8e0r131:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lpe27472f8e0r132:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def lpe27472f8e0r133:FQ.R:=.le (.mul (-10) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r134:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpe27472f8e0r135:FQ.R:=.le (.v 15) (.mul (2) (.k 64))
private noncomputable def lpe27472f8e0r136:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r137:FQ.R:=.le (.v 15) (.mul (3) (.k 64))
private noncomputable def lpe27472f8e0r138:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 15))
private noncomputable def lpe27472f8e0r139:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpe27472f8e0r140:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 13)
private noncomputable def lpe27472f8e0r141:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lpe27472f8e0r142:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 15))) (.v 14)
private noncomputable def lpe27472f8e0r143:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lpe27472f8e0r144:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpe27472f8e0r145:FQ.R:=.le (.mul (4) (.v 11)) (.v 15)
private noncomputable def lpe27472f8e0r146:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpe27472f8e0r147:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lpe27472f8e0r148:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpe27472f8e0r149:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lpe27472f8e0r150:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpe27472f8e0r151:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpe27472f8e0r152:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lpe27472f8e0r153:FQ.R:=.le (.mul (0) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r154:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def lpe27472f8e0r155:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpe27472f8e0r156:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpe27472f8e0r157:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpe27472f8e0r158:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lpe27472f8e0r159:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpe27472f8e0r160:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lpe27472f8e0r161:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r162:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lpe27472f8e0r163:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe27472f8e0r164:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpe27472f8e0r165:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpe27472f8e0r166:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lpe27472f8e0r167:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r168:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpe27472f8e0r169:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r170:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def lpe27472f8e0r171:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpe27472f8e0r172:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lpe27472f8e0r173:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lpe27472f8e0r174:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpe27472f8e0r175:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r176:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpe27472f8e0r177:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpe27472f8e0r178:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lpe27472f8e0r179:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r180:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpe27472f8e0r181:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpe27472f8e0r182:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpe27472f8e0r183:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpe27472f8e0r184:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpe27472f8e0r185:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe27472f8e0r186:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r187:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe27472f8e0r188:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lpe27472f8e0r189:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def lpe27472f8e0r190:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lpe27472f8e0r191:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lpe27472f8e0r192:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpe27472f8e0r193:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lpe27472f8e0r194:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lpe27472f8e0r195:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpe27472f8e0r196:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lpe27472f8e0r197:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 14)
@[reducible] private noncomputable def lpe27472f8e0c0:List FQ.C:=[⟨[lpe27472f8e0r0,lpe27472f8e0r1],[1,1]⟩,⟨[lpe27472f8e0r1,lpe27472f8e0r0],[1,1]⟩,⟨[lpe27472f8e0r2,lpe27472f8e0r3],[1,1]⟩]
private theorem lpe27472f8e0k0:FQ.allOk 1 lpe27472f8e0c0=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c1:List FQ.C:=[⟨[lpe27472f8e0r4,lpe27472f8e0r5],[1,1]⟩,⟨[lpe27472f8e0r6,lpe27472f8e0r7,lpe27472f8e0r8,lpe27472f8e0r9],[3,1,1,2]⟩]
private theorem lpe27472f8e0k1:FQ.allOk 3 lpe27472f8e0c1=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c2:List FQ.C:=[⟨[lpe27472f8e0r10,lpe27472f8e0r11,lpe27472f8e0r12,lpe27472f8e0r13,lpe27472f8e0r14,lpe27472f8e0r15],[2,2,-1,1,1,4]⟩]
private theorem lpe27472f8e0k2:FQ.allOk 5 lpe27472f8e0c2=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c3:List FQ.C:=[⟨[lpe27472f8e0r10,lpe27472f8e0r16,lpe27472f8e0r17,lpe27472f8e0r18,lpe27472f8e0r19],[4,4,4,1,4]⟩,⟨[lpe27472f8e0r6,lpe27472f8e0r20,lpe27472f8e0r21,lpe27472f8e0r22,lpe27472f8e0r23,lpe27472f8e0r24,lpe27472f8e0r25],[5,3,3,3,4,1,6]⟩,⟨[lpe27472f8e0r6,lpe27472f8e0r20,lpe27472f8e0r26,lpe27472f8e0r27,lpe27472f8e0r28,lpe27472f8e0r29],[2,1,1,1,-3,1]⟩]
private theorem lpe27472f8e0k3:FQ.allOk 6 lpe27472f8e0c3=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c4:List FQ.C:=[⟨[lpe27472f8e0r10,lpe27472f8e0r30,lpe27472f8e0r31,lpe27472f8e0r22,lpe27472f8e0r32,lpe27472f8e0r33,lpe27472f8e0r34,lpe27472f8e0r35,lpe27472f8e0r36],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpe27472f8e0r10,lpe27472f8e0r30,lpe27472f8e0r31,lpe27472f8e0r22,lpe27472f8e0r32,lpe27472f8e0r33,lpe27472f8e0r34,lpe27472f8e0r35,lpe27472f8e0r37],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpe27472f8e0k4:FQ.allOk 8 lpe27472f8e0c4=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c5:List FQ.C:=[⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r41,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r44,lpe27472f8e0r45,lpe27472f8e0r46,lpe27472f8e0r47,lpe27472f8e0r48,lpe27472f8e0r49,lpe27472f8e0r50],[3,24116305518,41308303911,8000,8000,300,3985397301,23580276489,25512259010,48691649089,25512283010,32000,-2855801274,2355601626,1339794750]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r52,lpe27472f8e0r10,lpe27472f8e0r41,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r54,lpe27472f8e0r55,lpe27472f8e0r47,lpe27472f8e0r56,lpe27472f8e0r57,lpe27472f8e0r58],[4,32155074024,3140802168,30905842772,89094105228,400,5313863068,49469304066,68032733360,32000,98938608132,1786393000,18028935414,4132387275]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r10,lpe27472f8e0r41,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r54,lpe27472f8e0r55,lpe27472f8e0r56,lpe27472f8e0r57,lpe27472f8e0r59,lpe27472f8e0r60,lpe27472f8e0r61],[6,48232611036,4711203252,179999922000,600,7970794602,74203956099,34016334680,34016430680,2679589500,27043403121,114391529518,22399301467,34016382680]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r10,lpe27472f8e0r41,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r54,lpe27472f8e0r56,lpe27472f8e0r57,lpe27472f8e0r59,lpe27472f8e0r60,lpe27472f8e0r62,lpe27472f8e0r63],[2,16077537012,1570401084,77008189340,200,2656931534,24734652033,17008183340,893196500,9014467707,32461104726,6049082544,16000,17008215340]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r52,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r41,lpe27472f8e0r42,lpe27472f8e0r47,lpe27472f8e0r64,lpe27472f8e0r56,lpe27472f8e0r65,lpe27472f8e0r66,lpe27472f8e0r67],[12,96465222072,9422406504,296815728396,63184083604,32000,32000,1200,15941589204,296815856396,12397161825,5359179000,94321105956,204098264080,296815824396]⟩]
private theorem lpe27472f8e0k5:FQ.allOk 14 lpe27472f8e0c5=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c6:List FQ.C:=[⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r41,lpe27472f8e0r42,lpe27472f8e0r70,lpe27472f8e0r53,lpe27472f8e0r71,lpe27472f8e0r72,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r75],[2,16077537012,1570401084,222611900297,1464266721399,1003590047419,200,2656931534,18028935414,15720184326,247346536330,24734652033,41906510445,893196500,24734652033]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r77,lpe27472f8e0r78,lpe27472f8e0r46,lpe27472f8e0r71,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r79],[6,48232611036,4711203252,124881537385,633363409783,207284720143,41176815989,600,5350763881,18450917486,33427426265,221411057832,14213454109,2679589500,2620030721]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r41,lpe27472f8e0r78,lpe27472f8e0r46,lpe27472f8e0r71,lpe27472f8e0r72,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r80,lpe27472f8e0r79],[18,144697833108,14133609756,380458254740,2008957021785,750272493573,1800,45576982104,114945934326,644681632788,73984936926,64043417851,8038768500,5350763881,7860092163]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r43,lpe27472f8e0r53,lpe27472f8e0r54,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r80,lpe27472f8e0r82],[6,48232611036,4711203252,222007318008,120233341342,600,119561967030,41656563057,5503989921,66423240350,68699966178,43734919487,2679589500,2656931534,159415940040]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r53,lpe27472f8e0r71,lpe27472f8e0r83,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r80,lpe27472f8e0r57,lpe27472f8e0r84],[60,482326110360,47112032520,2060038719890,1179566155140,6000,288459931680,742039560990,1293982093465,987176968715,153309288400,26795895000,3669326614,270434031210,34349983089]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r43,lpe27472f8e0r44,lpe27472f8e0r54,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r80,lpe27472f8e0r85],[18,144697833108,14133609756,666021954024,214568745656,1800,199269961050,141481658934,285807940554,26569119340,365515838574,38212126771,8038768500,2656929934,7970797002]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r41,lpe27472f8e0r86,lpe27472f8e0r53,lpe27472f8e0r71,lpe27472f8e0r83,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r87,lpe27472f8e0r88],[2,16077537012,1570401084,81341060564,35649545224,200,2973002221,24734652033,39853957010,32000,5721864049,893196500,9014467707,19926986505,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r31,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r53,lpe27472f8e0r54,lpe27472f8e0r71,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r89,lpe27472f8e0r90],[20,160775370120,15704010840,1002048996555,922824991830,2000,261273008190,247346520330,338148819170,576920023360,57218640490,8931965000,90144677070,1834663307,11449994363]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r86,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r91,lpe27472f8e0r92],[4,32155074024,3140802168,44729759108,53138678680,400,53138646680,7579110986,37817784940,11651519126,11443728098,1786393000,6377416288,1328466567,1328464967]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r83,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r89,lpe27472f8e0r93],[22,176852907132,17274411924,18095805092,352291024454,240955195473,2200,261136491850,10944680513,398539906100,62940504539,9825161500,88214464264,3985397301,10627726136]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r86,lpe27472f8e0r53,lpe27472f8e0r83,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r94],[12,96465222072,9422406504,9798879264,213897271344,106277357360,1200,53138630680,31122574996,148407912198,159415988040,34331184294,5359179000,54086806242,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r83,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r95],[24,192930444144,18844813008,144088058512,427794542688,212554714720,2400,53138630680,234570674404,62245149992,425109237440,68662368588,10718358000,45928462492,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r43,lpe27472f8e0r44,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r62,lpe27472f8e0r90],[2,16077537012,1570401084,47246857294,44058416796,45745778396,200,13284657670,15720184326,11116409954,30292857010,5721864049,893196500,79707962020,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r43,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r62,lpe27472f8e0r92],[2,16077537012,1570401084,2852777342,9080213884,37001227668,200,13284657670,3453624691,12266559635,12468092398,5721864049,893196500,26569331340,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r76,lpe27472f8e0r96,lpe27472f8e0r41,lpe27472f8e0r43,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r62,lpe27472f8e0r93],[2,16077537012,1570401084,33962199624,4204443786,5891805386,39853973010,200,7993731633,7726452693,17008199340,5721864049,893196500,79707962020,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r43,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r62,lpe27472f8e0r94],[12,96465222072,9422406504,43685979392,54481283304,222007366008,1200,53138630680,20721748146,73599357810,74808554388,34331184294,5359179000,159415988040,1328465767]⟩]
private theorem lpe27472f8e0k6:FQ.allOk 15 lpe27472f8e0c6=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c7:List FQ.C:=[⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r43,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r62,lpe27472f8e0r95],[24,192930444144,18844813008,140510589464,2685305248,497153362696,2400,53138630680,94582126972,94060084940,202755739456,68662368588,10718358000,425109237440,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r68,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r53,lpe27472f8e0r71,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r97,lpe27472f8e0r90],[20,160775370120,15704010840,700593443525,1014558157180,356495452240,2000,242926375120,247346520330,613613289500,57218640490,8931965000,90144677070,1834663307,11449994363]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r43,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r91,lpe27472f8e0r92],[4,32155074024,3140802168,15158221972,44729759108,53138678680,400,53138646680,1201694698,30238673954,19230630112,11443728098,1786393000,1328466567,1328464967]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r53,lpe27472f8e0r46,lpe27472f8e0r83,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r97,lpe27472f8e0r93],[20,160775370120,15704010840,35937216850,356495452240,219197011555,2000,237543644625,9802875705,398539890100,57218640490,8931965000,80341801365,3985397301,9299260369]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r76,lpe27472f8e0r41,lpe27472f8e0r81,lpe27472f8e0r86,lpe27472f8e0r53,lpe27472f8e0r83,lpe27472f8e0r73,lpe27472f8e0r74,lpe27472f8e0r57,lpe27472f8e0r95],[24,192930444144,18844813008,19597758528,427794542688,212554714720,2400,53138630680,62245149992,296815824396,425109237440,68662368588,10718358000,108173612484,1328465767]⟩,⟨[lpe27472f8e0r38,lpe27472f8e0r39,lpe27472f8e0r51,lpe27472f8e0r52,lpe27472f8e0r41,lpe27472f8e0r42,lpe27472f8e0r98,lpe27472f8e0r54,lpe27472f8e0r47,lpe27472f8e0r64,lpe27472f8e0r56,lpe27472f8e0r66,lpe27472f8e0r79,lpe27472f8e0r99,lpe27472f8e0r100],[12,96465222072,9422406504,124197079110,1200,10701527762,314403782520,146418342076,192014595556,12397161825,5359179000,57680050004,5240061442,69988572544,26200307210]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r102,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r44,lpe27472f8e0r53,lpe27472f8e0r103,lpe27472f8e0r104,lpe27472f8e0r105,lpe27472f8e0r106,lpe27472f8e0r64,lpe27472f8e0r107,lpe27472f8e0r108],[3,2355601626,31592103802,8000,8000,300,3985397301,8185079998,23580276489,35228483119,24116305518,122908002685,15796082901,21650281481,1339794750,74203964099]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r102,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r103,lpe27472f8e0r104,lpe27472f8e0r105,lpe27472f8e0r106,lpe27472f8e0r109,lpe27472f8e0r110,lpe27472f8e0r111,lpe27472f8e0r112],[6,4711203252,227962295798,16000,16000,600,7970794602,47160552978,54086806242,48232611036,81037917176,47962325798,132037768202,16370159996,1427916637,2679589500]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r31,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r70,lpe27472f8e0r53,lpe27472f8e0r106,lpe27472f8e0r113,lpe27472f8e0r114,lpe27472f8e0r115,lpe27472f8e0r116,lpe27472f8e0r117,lpe27472f8e0r118],[1,8038768506,162991853660,30000008000,30000008000,100,1328465767,9014467707,7860092163,60000021000,-30951949758,16538743677,785200542,446598250,54734660033,90000016000]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r106,lpe27472f8e0r113,lpe27472f8e0r114,lpe27472f8e0r115,lpe27472f8e0r116,lpe27472f8e0r117,lpe27472f8e0r119,lpe27472f8e0r57],[2,16077537012,25983627320,94016404680,200,2656931534,24734652033,34016398680,-1903883516,33077487354,1570401084,893196500,49469304066,16000,9014467707]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r76,lpe27472f8e0r120,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r121,lpe27472f8e0r113,lpe27472f8e0r122,lpe27472f8e0r114,lpe27472f8e0r123,lpe27472f8e0r124],[6,48232611036,31592165802,105796013901,23179366079,8000,600,7970794602,47160552978,74203956099,-5711666548,51024598020,99232462062,4711203252,2679589500]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r114,lpe27472f8e0r125,lpe27472f8e0r126,lpe27472f8e0r127,lpe27472f8e0r66,lpe27472f8e0r67],[6,48232611036,4711203252,31592165802,179999970000,16000,16000,600,7970794602,47160552978,99232462062,-1427916637,2679589500,148407928198,102049132040,148407912198]⟩]
private theorem lpe27472f8e0k7:FQ.allOk 15 lpe27472f8e0c7=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c8:List FQ.C:=[⟨[lpe27472f8e0r101,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r129,lpe27472f8e0r104,lpe27472f8e0r105,lpe27472f8e0r107,lpe27472f8e0r130,lpe27472f8e0r131],[5,3926002710,26326804835,67531236351,12392239177,46782689429,20602280758,20602280758,500,6642328835,39300460815,15024112845,40193842530,122437601443,2232991250,20661936375,61806802274]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r104,lpe27472f8e0r105,lpe27472f8e0r64,lpe27472f8e0r107,lpe27472f8e0r131],[20,15704010840,105307219340,303184043604,220488381948,131918176176,98938672132,98938672132,2000,26569315340,157201843260,164897680220,160775370120,423632209372,20661936375,8931965000,296815856396]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r10,lpe27472f8e0r69,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r103,lpe27472f8e0r105,lpe27472f8e0r106,lpe27472f8e0r113,lpe27472f8e0r50,lpe27472f8e0r132,lpe27472f8e0r133,lpe27472f8e0r134],[6,48232611036,79554367600,16370159996,16000,16000,600,7970794602,47160552978,54086806242,197583394334,31592165802,-5711666548,4711203252,74203964099,2679589500,74203964099]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r10,lpe27472f8e0r69,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r103,lpe27472f8e0r105,lpe27472f8e0r106,lpe27472f8e0r113,lpe27472f8e0r135,lpe27472f8e0r115,lpe27472f8e0r136,lpe27472f8e0r134],[6,48232611036,79554367600,16370159996,16000,16000,600,7970794602,47160552978,54086806242,197583394334,31592165802,-5711666548,74203964099,4711203252,2679589500,74203964099]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r52,lpe27472f8e0r69,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r70,lpe27472f8e0r53,lpe27472f8e0r105,lpe27472f8e0r113,lpe27472f8e0r137,lpe27472f8e0r115,lpe27472f8e0r116,lpe27472f8e0r134,lpe27472f8e0r138],[3,24116305518,51024504020,51024566020,8000,8000,300,3985397301,27043403121,23580276489,232432871009,-2855833274,70512275510,2355601626,1339794750,70512275510,66820586921]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r129,lpe27472f8e0r113,lpe27472f8e0r114,lpe27472f8e0r115,lpe27472f8e0r116,lpe27472f8e0r117,lpe27472f8e0r119,lpe27472f8e0r65,lpe27472f8e0r66,lpe27472f8e0r139],[25,200969212650,378980544505,1937263372584,2500,8476992142,123673260165,470894496710,413468591925,19630013550,11164956250,123673260165,1484079321980,97563695943,301531723335,24734652033]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r10,lpe27472f8e0r69,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r103,lpe27472f8e0r104,lpe27472f8e0r106,lpe27472f8e0r113,lpe27472f8e0r140,lpe27472f8e0r141,lpe27472f8e0r142,lpe27472f8e0r134,lpe27472f8e0r143],[6,79554367600,16370159996,16000,16000,600,7970794602,47160552978,54086806242,48232611036,31592165802,-5711666548,4711203252,21436751982,2679589500,74203964099,56094813347]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r76,lpe27472f8e0r120,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r121,lpe27472f8e0r113,lpe27472f8e0r122,lpe27472f8e0r141,lpe27472f8e0r142,lpe27472f8e0r144,lpe27472f8e0r145,lpe27472f8e0r146],[6,31592165802,105796013901,23179366079,8000,600,7970794602,47160552978,74203956099,-5711666548,51024598020,21436751982,2679589500,4711203252,13397947500,-48232611036]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r76,lpe27472f8e0r120,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r121,lpe27472f8e0r113,lpe27472f8e0r122,lpe27472f8e0r142,lpe27472f8e0r144,lpe27472f8e0r145,lpe27472f8e0r147,lpe27472f8e0r148],[6,31592165802,105796013901,23179366079,8000,600,7970794602,47160552978,74203956099,-5711666548,51024598020,2679589500,4711203252,13397947500,-5359214970,16077537012]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r121,lpe27472f8e0r104,lpe27472f8e0r113,lpe27472f8e0r122,lpe27472f8e0r142,lpe27472f8e0r134,lpe27472f8e0r144,lpe27472f8e0r145,lpe27472f8e0r149],[12,63184331604,165233215644,32000,32000,1200,15941589204,94321105956,148407912198,53591718108,-11423333096,102049132040,5359179000,23179406079,9422406504,3616488921,42873503964]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r105,lpe27472f8e0r106,lpe27472f8e0r150,lpe27472f8e0r151,lpe27472f8e0r152,lpe27472f8e0r50,lpe27472f8e0r153],[3,24116305518,130567592782,30000008000,35265363967,35265363967,300,3985397301,23580276489,24734652033,59853089035,15796082901,51061407868,-54734660033,16918719665,2355601626,1339794750]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r105,lpe27472f8e0r106,lpe27472f8e0r151,lpe27472f8e0r125,lpe27472f8e0r126,lpe27472f8e0r154],[3,24116305518,2355601626,130567592782,81061415868,35265363967,35265363967,300,3985397301,23580276489,24734652033,161975904771,15796082901,-105796067901,16918719665,1339794750,102122815736]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r70,lpe27472f8e0r105,lpe27472f8e0r151,lpe27472f8e0r125,lpe27472f8e0r126,lpe27472f8e0r65,lpe27472f8e0r155],[5,40193842530,3926002710,26326804835,75796010901,13897675432,24734668033,24734668033,500,6642328835,123673260165,65714209813,-74203964099,11177396819,2232991250,39300460815,74203964099]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r105,lpe27472f8e0r106,lpe27472f8e0r151,lpe27472f8e0r125,lpe27472f8e0r126,lpe27472f8e0r156,lpe27472f8e0r157,lpe27472f8e0r67],[5,40193842530,3926002710,102122815736,24734668033,24734668033,500,6642328835,39300460815,65714209813,26326804835,-74203964099,11177396819,2232991250,-40224480267,-74203964099,123673260165]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r105,lpe27472f8e0r151,lpe27472f8e0r158,lpe27472f8e0r50,lpe27472f8e0r136],[5,40193842530,26326804835,75796010901,55122095487,32979544044,24734668033,24734668033,500,6642328835,39300460815,41224420055,65714209813,-74203964099,11177396819,3926002710,2232991250]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r31,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r44,lpe27472f8e0r129,lpe27472f8e0r105,lpe27472f8e0r159,lpe27472f8e0r151,lpe27472f8e0r160,lpe27472f8e0r161,lpe27472f8e0r162],[2,16077537012,1570401084,55983659320,29999990000,26000,200,2656931534,15720184326,40530773934,30000026000,56922528646,14999982000,-45000008000,7024029121,893196500,25530703934]⟩]
private theorem lpe27472f8e0k8:FQ.allOk 16 lpe27472f8e0c8=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c9:List FQ.C:=[⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r53,lpe27472f8e0r129,lpe27472f8e0r106,lpe27472f8e0r151,lpe27472f8e0r114,lpe27472f8e0r160,lpe27472f8e0r161,lpe27472f8e0r163],[3,24116305518,2355601626,44985126118,110976325330,3004830569,3004830569,300,3985397301,23580276489,9014467707,29990808037,-9014467707,31587295617,788452966,1339794750,59179851254]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r49,lpe27472f8e0r129,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r165,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r65,lpe27472f8e0r139],[6,48232611036,217577389182,101304419060,12450747590,600,22899988726,146131250370,455347735394,22899988726,425402931370,-81135870657,4711203252,2679589500,15277374570,7970794602]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r49,lpe27472f8e0r53,lpe27472f8e0r106,lpe27472f8e0r151,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r57,lpe27472f8e0r168,lpe27472f8e0r169,lpe27472f8e0r170],[10,80387685060,3833748246342,1725057467102,1000,123673260165,1536733051650,1236732841650,2638853120070,-497072995055,7852005420,4465982500,45072338535,742039720990,49469312066,85653966462]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r49,lpe27472f8e0r53,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r57,lpe27472f8e0r171,lpe27472f8e0r169,lpe27472f8e0r172,lpe27472f8e0r66,lpe27472f8e0r0],[10,80387685060,1000,123673260165,18792545142,194247078588,478711413378,-68803162745,7852005420,4465982500,45072338535,71446154812,6642328835,185946098442,170081993400,35355416496]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r49,lpe27472f8e0r53,lpe27472f8e0r106,lpe27472f8e0r151,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r57,lpe27472f8e0r171,lpe27472f8e0r172,lpe27472f8e0r66,lpe27472f8e0r173,lpe27472f8e0r174],[2,16077537012,200,24734652033,10530713934,8000,33077503354,-475974879,1570401084,893196500,9014467707,8000,49469312066,23485684746,2656931534,70530719934]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r69,lpe27472f8e0r49,lpe27472f8e0r43,lpe27472f8e0r106,lpe27472f8e0r151,lpe27472f8e0r165,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r169,lpe27472f8e0r156,lpe27472f8e0r157,lpe27472f8e0r67],[2,16077537012,19467489862,200,15720184326,10530721934,18935991098,34202655582,70949469550,-13760632549,1570401084,893196500,1328465767,-132792435444,5651333428,49469304066]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r52,lpe27472f8e0r49,lpe27472f8e0r53,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r57,lpe27472f8e0r175,lpe27472f8e0r66,lpe27472f8e0r176,lpe27472f8e0r0],[2,16077537012,12221923285,200,24734652033,30385985461,79707962020,70949469550,-13760632549,1570401084,893196500,9014467707,1328465767,60585714020,1834663307,33814881917]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r52,lpe27472f8e0r49,lpe27472f8e0r53,lpe27472f8e0r151,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r57,lpe27472f8e0r177,lpe27472f8e0r66,lpe27472f8e0r178,lpe27472f8e0r168,lpe27472f8e0r179],[2,16077537012,17365267969,200,24734652033,18935991098,70949469550,-13760632549,1570401084,893196500,9014467707,32100433689,31914176787,28551322154,34202655582,1328465767]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r52,lpe27472f8e0r49,lpe27472f8e0r53,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r180,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r57,lpe27472f8e0r66,lpe27472f8e0r181,lpe27472f8e0r0],[2,16077537012,10387259978,200,24734652033,24881995540,61361328950,3669326614,70949469550,-13760632549,1570401084,893196500,9014467707,60585714020,1328465767,35649545224]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r31,lpe27472f8e0r49,lpe27472f8e0r53,lpe27472f8e0r106,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r114,lpe27472f8e0r166,lpe27472f8e0r50,lpe27472f8e0r167,lpe27472f8e0r57,lpe27472f8e0r182,lpe27472f8e0r183],[6,48232611036,47874791774,461131156068,600,74203956099,563180352108,191931227822,546947690298,425402931370,-81135870657,4711203252,2679589500,27043403121,68699966178,7970794602]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r49,lpe27472f8e0r43,lpe27472f8e0r184,lpe27472f8e0r53,lpe27472f8e0r129,lpe27472f8e0r106,lpe27472f8e0r164,lpe27472f8e0r165,lpe27472f8e0r114,lpe27472f8e0r185,lpe27472f8e0r186],[4,32155074024,3140802168,314759519940,86759747336,400,379434471,5313863068,31060934181,12272246590,28694768110,2319461174,63766388816,56877130012,11579675894,1786393000]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r102,lpe27472f8e0r31,lpe27472f8e0r69,lpe27472f8e0r49,lpe27472f8e0r43,lpe27472f8e0r184,lpe27472f8e0r53,lpe27472f8e0r129,lpe27472f8e0r106,lpe27472f8e0r164,lpe27472f8e0r165,lpe27472f8e0r114,lpe27472f8e0r112,lpe27472f8e0r187],[4,32155074024,3140802168,314759519940,86759747336,400,379434471,5313863068,31060934181,12272246590,28694768110,2319461174,63766388816,56877130012,1786393000,11579675894]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r44,lpe27472f8e0r129,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r165,lpe27472f8e0r188,lpe27472f8e0r146,lpe27472f8e0r189],[21,16489211382,181317398936,372785271528,9995472459,9995472459,2100,27897781107,165061935423,252216177723,257214623472,70744818629,-44980167585,14993918208,-194440131095,-168814138626,9378563250]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r44,lpe27472f8e0r129,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r165,lpe27472f8e0r147,lpe27472f8e0r148,lpe27472f8e0r189],[21,16489211382,181317398936,372785271528,9995472459,9995472459,2100,27897781107,165061935423,252216177723,257214623472,70744818629,-44980167585,14993918208,-138168751553,56271379542,9378563250]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r102,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r44,lpe27472f8e0r129,lpe27472f8e0r164,lpe27472f8e0r151,lpe27472f8e0r165,lpe27472f8e0r190,lpe27472f8e0r149,lpe27472f8e0r189],[21,16489211382,181317398936,372785271528,9995472459,9995472459,2100,27897781107,165061935423,252216177723,257214623472,70744818629,-44980167585,14993918208,25625992469,168814138626,9378563250]⟩]
private theorem lpe27472f8e0k9:FQ.allOk 16 lpe27472f8e0c9=true:=by decide +kernel
@[reducible] private noncomputable def lpe27472f8e0c10:List FQ.C:=[⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r105,lpe27472f8e0r113,lpe27472f8e0r50,lpe27472f8e0r191,lpe27472f8e0r133,lpe27472f8e0r192],[20,160775370120,105307219340,303184043604,220488381948,131918176176,98938672132,98938672132,2000,26569315340,157201843260,164897680220,262856839252,178838349104,15704010840,74203964099,8931965000,74203964099]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r105,lpe27472f8e0r113,lpe27472f8e0r193,lpe27472f8e0r115,lpe27472f8e0r136,lpe27472f8e0r192],[20,160775370120,105307219340,303184043604,220488381948,131918176176,98938672132,98938672132,2000,26569315340,157201843260,164897680220,262856839252,178838349104,74203964099,15704010840,8931965000,74203964099]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r39,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r20,lpe27472f8e0r40,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r105,lpe27472f8e0r113,lpe27472f8e0r194,lpe27472f8e0r115,lpe27472f8e0r116,lpe27472f8e0r192],[20,160775370120,105307219340,303184043604,220488381948,131918176176,98938672132,98938672132,2000,26569315340,157201843260,164897680220,262856839252,178838349104,74203964099,15704010840,8931965000,74203964099]⟩,⟨[lpe27472f8e0r101,lpe27472f8e0r68,lpe27472f8e0r10,lpe27472f8e0r31,lpe27472f8e0r128,lpe27472f8e0r120,lpe27472f8e0r49,lpe27472f8e0r42,lpe27472f8e0r43,lpe27472f8e0r129,lpe27472f8e0r121,lpe27472f8e0r104,lpe27472f8e0r195,lpe27472f8e0r196,lpe27472f8e0r141,lpe27472f8e0r197,lpe27472f8e0r192],[18,94776497406,243933105333,45232073060,121406560588,4283773911,1800,23912383806,141481658934,95903248436,78756995643,144697833108,63869103186,14133609756,281620064970,8038768500,54327452256]⟩]
private theorem lpe27472f8e0k10:FQ.allOk 17 lpe27472f8e0c10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF6463x64:Rules53 .f 64 ⟨30000003000,30000003000,-17008199340,951949758,23782710275,-24734644033,951941758,0,8038768506,30000005000,1328465767,7860092163,-16538743677,100,785200542,0,446598250⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe27472f8e0k5 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr kwz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos um ut erz az t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz hz.hw t0 y0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz re ut erz hz.hw t0 y0 d1x0 d1x2 d1x3
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpe27472f8e0k0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpe27472f8e0k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit re ut ezr t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpe27472f8e0k0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpe27472f8e0k1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.q.ha h.cz h.pay.pole.1 ut ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpe27472f8e0k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpe27472f8e0k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ezr hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k6 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lpe27472f8e0k3 0 h.q.hv.1 ez kwz tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe27472f8e0k5 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos ut ez kz kwz y0 d0x0 d2x0
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe27472f8e0k5 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut ez kz y0 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe27472f8e0k5 3 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut ez y0 d0x0 d1x0 d2x0 d3x0 d3x1
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe27472f8e0k5 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz tf y0 d0x0 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 5 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.pay.pos uk ez kwz tf y0 d0x1 d0x2 d1x0 d1x2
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe27472f8e0k10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 2 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe27472f8e0k10 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 3 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe27472f8e0k10 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg hk wax0 wax1 wax3 d0x0 d1x0
     ·rcases step53 k (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 8 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 9 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos ut ie hk g0x0 wax1 wax3 d1x0 d2x0 d3x0
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (FQ.f1 lpe27472f8e0k0 1 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 5 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos av hk g0x0 wax1 wax3 d1x0 d2x0 d3x0 d3x1 d4x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe27472f8e0k10 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.q.hs h.cz h.pay.pos h.pay.pole.1 av ur cm hs lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 6 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe27472f8e0k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 7 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 8 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm hk rv y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lpe27472f8e0k4 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpe27472f8e0k4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 10 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpe27472f8e0k7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k8 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpe27472f8e0k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lpe27472f8e0k3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f5 lpe27472f8e0k2 0 h.q.ha hg high.eq d0x1 d1x0 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (158) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 3 ζ h.q.hc h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 4 ζ h.q.hc h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 5 ζ h.q.hc h.q.hv.2 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lpe27472f8e0k0 0 d0x0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 6 ζ h.q.hc h.q.he.2 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f3 lpe27472f8e0k1 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 7 ζ h.q.hc h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 8 ζ h.q.hc h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d3x0
       ·exact False.elim (FQ.f3 lpe27472f8e0k1 1 h.q.he.2 d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lpe27472f8e0k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 12 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 13 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpe27472f8e0k9 14 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x64

section ProofsLocalPay71ScoreCaseP32x60x824
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp30e42e37ebr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp30e42e37ebr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp30e42e37ebr2:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp30e42e37ebr3:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp30e42e37ebr4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp30e42e37ebr5:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp30e42e37ebr6:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp30e42e37ebr7:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp30e42e37ebr8:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp30e42e37ebr9:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp30e42e37ebr10:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 32))
private noncomputable def lp30e42e37ebr11:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp30e42e37ebr12:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp30e42e37ebr13:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp30e42e37ebr14:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 8))
private noncomputable def lp30e42e37ebr15:FQ.R:=.le (.k 32) (.v 0)
private noncomputable def lp30e42e37ebr16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (2) (.k 32))
private noncomputable def lp30e42e37ebr17:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def lp30e42e37ebr18:FQ.R:=.le (.v 2) (.k 33)
private noncomputable def lp30e42e37ebr19:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp30e42e37ebr20:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def lp30e42e37ebr21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp30e42e37ebr22:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp30e42e37ebr23:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp30e42e37ebr24:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (-2) (.k 32))
private noncomputable def lp30e42e37ebr25:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lp30e42e37ebr26:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def lp30e42e37ebr27:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp30e42e37ebr28:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lp30e42e37ebr29:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lp30e42e37ebr30:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp30e42e37ebr31:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp30e42e37ebr32:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp30e42e37ebr33:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp30e42e37ebr34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp30e42e37ebr35:FQ.R:=.eq (.v 5) (.mul (3) (.k 32))
private noncomputable def lp30e42e37ebr36:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 31))
private noncomputable def lp30e42e37ebr37:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp30e42e37ebr38:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp30e42e37ebr39:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp30e42e37ebr40:FQ.R:=.eq (.v 4) (.mul (3) (.k 32))
private noncomputable def lp30e42e37ebr41:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp30e42e37ebr42:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp30e42e37ebr43:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 32))
private noncomputable def lp30e42e37ebr44:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp30e42e37ebr45:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp30e42e37ebr46:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp30e42e37ebr47:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lp30e42e37ebr48:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp30e42e37ebr49:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp30e42e37ebr50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lp30e42e37ebr51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lp30e42e37ebr52:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp30e42e37ebr53:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp30e42e37ebr54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def lp30e42e37ebr55:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lp30e42e37ebr56:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lp30e42e37ebr57:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp30e42e37ebr58:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp30e42e37ebr59:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21154794155) (.sub (.v 0) (.v 1))) (.mul (5577398577) (.v 1))) (.mul (-24570021570) (.v 2))) (.mul (6091435566) (.v 3))) (.mul (6193592719) (.sub (.v 4) (.v 5)))) (.mul (-3125109000) (.v 6))) (.mul (-3668396288) (.sub (.v 7) (.v 5)))) (.mul (321572142) (.v 8))) (.mul (6000) (.v 9))) (.mul (1482053253) (.v 10))) (.mul (267738187) (.v 11))) (.mul (50818005) (.v 12))) (.mul (340927270) (.v 13))) (.k 0)
private noncomputable def lp30e42e37ebr60:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp30e42e37ebr61:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp30e42e37ebr62:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp30e42e37ebr63:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp30e42e37ebr64:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp30e42e37ebr65:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp30e42e37ebr66:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp30e42e37ebr67:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp30e42e37ebr68:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp30e42e37ebr69:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp30e42e37ebr70:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp30e42e37ebr71:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lp30e42e37ebr72:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp30e42e37ebr73:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp30e42e37ebr74:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp30e42e37ebr75:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lp30e42e37ebr76:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp30e42e37ebr77:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp30e42e37ebr78:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp30e42e37ebr79:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp30e42e37ebr80:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp30e42e37ebr81:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp30e42e37ebr82:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp30e42e37ebr83:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lp30e42e37ebr84:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lp30e42e37ebr85:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp30e42e37ebr86:FQ.R:=.le (.k 32) (.v 10)
private noncomputable def lp30e42e37ebr87:FQ.R:=.le (.mul (0) (.k 32)) (.v 13)
private noncomputable def lp30e42e37ebr88:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def lp30e42e37ebr89:FQ.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def lp30e42e37ebr90:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp30e42e37ebr91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lp30e42e37ebr92:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def lp30e42e37ebr93:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp30e42e37ebr94:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def lp30e42e37ebr95:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp30e42e37ebr96:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp30e42e37ebr97:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp30e42e37ebr98:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp30e42e37ebr99:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def lp30e42e37ebr100:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def lp30e42e37ebr101:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp30e42e37ebr102:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.neg (.k 3)))
private noncomputable def lp30e42e37ebr103:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp30e42e37ebr104:FQ.R:=.le (.mul (32) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp30e42e37ebr105:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp30e42e37ebr106:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def lp30e42e37ebr107:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp30e42e37ebr108:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp30e42e37ebr109:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp30e42e37ebr110:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp30e42e37ebr111:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp30e42e37ebr112:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp30e42e37ebr113:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp30e42e37ebr114:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def lp30e42e37ebr115:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp30e42e37ebr116:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp30e42e37ebr117:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lp30e42e37ebr118:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp30e42e37ebr119:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21154794155) (.sub (.v 0) (.v 1))) (.mul (5577398577) (.v 1))) (.mul (-24570021570) (.v 2))) (.mul (6091435566) (.v 3))) (.mul (6193592719) (.sub (.v 4) (.v 5)))) (.mul (-3125109000) (.v 6))) (.mul (-3668396288) (.sub (.v 7) (.v 5)))) (.mul (321572142) (.v 8))) (.mul (5000) (.v 6))) (.mul (6000) (.v 9))) (.mul (-3268964386) (.v 10))) (.mul (1482053253) (.v 11))) (.mul (267738187) (.v 12))) (.mul (50818005) (.v 13))) (.mul (340927270) (.v 14))) (.k 0)
private noncomputable def lp30e42e37ebr120:FQ.R:=.le (.sub (.v 10) (.k 32)) (.v 8)
private noncomputable def lp30e42e37ebr121:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp30e42e37ebr122:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lp30e42e37ebr123:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lp30e42e37ebr124:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def lp30e42e37ebr125:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lp30e42e37ebr126:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp30e42e37ebr127:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lp30e42e37ebr128:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp30e42e37ebr129:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp30e42e37ebr130:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp30e42e37ebr131:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp30e42e37ebr132:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp30e42e37ebr133:FQ.R:=.eq (.v 10) (.k 32)
private noncomputable def lp30e42e37ebr134:FQ.R:=.le (.mul (4) (.k 32)) (.v 12)
private noncomputable def lp30e42e37ebr135:FQ.R:=.le (.mul (3) (.k 32)) (.v 13)
private noncomputable def lp30e42e37ebr136:FQ.R:=.le (.mul (6) (.k 32)) (.v 14)
private noncomputable def lp30e42e37ebr137:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp30e42e37ebr138:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lp30e42e37ebr139:FQ.R:=.le (.mul (0) (.k 32)) (.v 14)
private noncomputable def lp30e42e37ebr140:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp30e42e37ebr141:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp30e42e37ebr142:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp30e42e37ebr143:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lp30e42e37ebr144:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp30e42e37ebr145:FQ.R:=.eq (.v 10) (.mul (3) (.k 32))
private noncomputable def lp30e42e37ebr146:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def lp30e42e37ebr147:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def lp30e42e37ebr148:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 32))
private noncomputable def lp30e42e37ebr149:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lp30e42e37ebr150:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp30e42e37ebr151:FQ.R:=.le (.mul (17) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp30e42e37ebr152:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp30e42e37ebr153:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp30e42e37ebr154:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lp30e42e37ebr155:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp30e42e37ebr156:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def lp30e42e37ebr157:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 4)
private noncomputable def lp30e42e37ebr158:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def lp30e42e37ebr159:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def lp30e42e37ebr160:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp30e42e37ebr161:FQ.R:=.le (.v 15) (.mul (2) (.k 32))
private noncomputable def lp30e42e37ebr162:FQ.R:=.le (.mul (2) (.k 32)) (.v 12)
private noncomputable def lp30e42e37ebr163:FQ.R:=.le (.mul (1) (.k 32)) (.v 14)
private noncomputable def lp30e42e37ebr164:FQ.R:=.le (.v 15) (.mul (3) (.k 32))
private noncomputable def lp30e42e37ebr165:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def lp30e42e37ebr166:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp30e42e37ebr167:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp30e42e37ebr168:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 12)
private noncomputable def lp30e42e37ebr169:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 32))) (.v 13)
private noncomputable def lp30e42e37ebr170:FQ.R:=.le (.mul (2) (.k 32)) (.v 10)
private noncomputable def lp30e42e37ebr171:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lp30e42e37ebr172:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp30e42e37ebr173:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp30e42e37ebr174:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lp30e42e37ebr175:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lp30e42e37ebr176:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def lp30e42e37ebr177:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lp30e42e37ebr178:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def lp30e42e37ebr179:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lp30e42e37ebr180:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp30e42e37ebr181:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def lp30e42e37ebr182:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lp30e42e37ebr183:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp30e42e37ebr184:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp30e42e37ebr185:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp30e42e37ebr186:FQ.R:=.eq (.v 10) (.mul (2) (.k 32))
private noncomputable def lp30e42e37ebr187:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lp30e42e37ebr188:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 32))
private noncomputable def lp30e42e37ebr189:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 32))
private noncomputable def lp30e42e37ebr190:FQ.R:=.le (.mul (11) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp30e42e37ebr191:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp30e42e37ebr192:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp30e42e37ebr193:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 32))
private noncomputable def lp30e42e37ebr194:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp30e42e37ebr195:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp30e42e37ebr196:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp30e42e37ebr197:FQ.R:=.le (.mul (2) (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp30e42e37ebr198:FQ.R:=.le (.mul (4) (.k 32)) (.v 10)
private noncomputable def lp30e42e37ebr199:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def lp30e42e37ebr200:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lp30e42e37ebr201:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp30e42e37ebr202:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lp30e42e37ebr203:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lp30e42e37ebr204:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 12)
private noncomputable def lp30e42e37ebr205:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lp30e42e37ebr206:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp30e42e37ebr207:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp30e42e37ebr208:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def lp30e42e37ebr209:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
@[reducible] private noncomputable def lp30e42e37ebc0:List FQ.C:=[⟨[lp30e42e37ebr0,lp30e42e37ebr1],[1,1]⟩]
private theorem lp30e42e37ebk0:FQ.allOk 1 lp30e42e37ebc0=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc1:List FQ.C:=[⟨[lp30e42e37ebr1,lp30e42e37ebr2,lp30e42e37ebr3],[2,1,1]⟩,⟨[lp30e42e37ebr4,lp30e42e37ebr2,lp30e42e37ebr5],[1,1,1]⟩]
private theorem lp30e42e37ebk1:FQ.allOk 2 lp30e42e37ebc1=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc2:List FQ.C:=[⟨[lp30e42e37ebr4,lp30e42e37ebr6,lp30e42e37ebr7,lp30e42e37ebr8,lp30e42e37ebr9],[3,2,1,1,2]⟩]
private theorem lp30e42e37ebk2:FQ.allOk 4 lp30e42e37ebc2=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc3:List FQ.C:=[⟨[lp30e42e37ebr10,lp30e42e37ebr11,lp30e42e37ebr12,lp30e42e37ebr13,lp30e42e37ebr14],[1,-4,4,4,4]⟩,⟨[lp30e42e37ebr15,lp30e42e37ebr16,lp30e42e37ebr17,lp30e42e37ebr18,lp30e42e37ebr19,lp30e42e37ebr20],[12,1,6,10,-6,2]⟩]
private theorem lp30e42e37ebk3:FQ.allOk 5 lp30e42e37ebc3=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc4:List FQ.C:=[⟨[lp30e42e37ebr21,lp30e42e37ebr22,lp30e42e37ebr23,lp30e42e37ebr24,lp30e42e37ebr25],[4,4,4,1,4]⟩,⟨[lp30e42e37ebr4,lp30e42e37ebr26,lp30e42e37ebr27,lp30e42e37ebr28,lp30e42e37ebr29,lp30e42e37ebr11,lp30e42e37ebr30],[10,12,-6,1,10,-6,2]⟩,⟨[lp30e42e37ebr4,lp30e42e37ebr31,lp30e42e37ebr32,lp30e42e37ebr33,lp30e42e37ebr34,lp30e42e37ebr35,lp30e42e37ebr36],[5,3,3,3,1,-4,6]⟩]
private theorem lp30e42e37ebk4:FQ.allOk 6 lp30e42e37ebc4=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc5:List FQ.C:=[⟨[lp30e42e37ebr4,lp30e42e37ebr37,lp30e42e37ebr38,lp30e42e37ebr39,lp30e42e37ebr40,lp30e42e37ebr41,lp30e42e37ebr42,lp30e42e37ebr43],[3,1,-1,1,-2,-5,-1,3]⟩]
private theorem lp30e42e37ebk5:FQ.allOk 7 lp30e42e37ebc5=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc6:List FQ.C:=[⟨[lp30e42e37ebr21,lp30e42e37ebr44,lp30e42e37ebr45,lp30e42e37ebr33,lp30e42e37ebr46,lp30e42e37ebr47,lp30e42e37ebr48,lp30e42e37ebr49,lp30e42e37ebr50],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp30e42e37ebr21,lp30e42e37ebr44,lp30e42e37ebr45,lp30e42e37ebr33,lp30e42e37ebr46,lp30e42e37ebr47,lp30e42e37ebr48,lp30e42e37ebr49,lp30e42e37ebr51],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp30e42e37ebk6:FQ.allOk 8 lp30e42e37ebc6=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc7:List FQ.C:=[⟨[lp30e42e37ebr4,lp30e42e37ebr31,lp30e42e37ebr45,lp30e42e37ebr52,lp30e42e37ebr47,lp30e42e37ebr53,lp30e42e37ebr54,lp30e42e37ebr55,lp30e42e37ebr56],[7,5,2,2,6,-3,1,1,3]⟩,⟨[lp30e42e37ebr4,lp30e42e37ebr31,lp30e42e37ebr32,lp30e42e37ebr33,lp30e42e37ebr57,lp30e42e37ebr47,lp30e42e37ebr53,lp30e42e37ebr54,lp30e42e37ebr55,lp30e42e37ebr58],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem lp30e42e37ebk7:FQ.allOk 9 lp30e42e37ebc7=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc8:List FQ.C:=[⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr61,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr66,lp30e42e37ebr67,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr70,lp30e42e37ebr71,lp30e42e37ebr72],[6,1929432852,15920188294,5575145954,5574935954,73944709760,19519663708,8892319518,34670842294,2490714020,1606429122,304908030,2045563620,27095289001,27095253001]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr73,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr74,lp30e42e37ebr66,lp30e42e37ebr67,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr70,lp30e42e37ebr75,lp30e42e37ebr76],[2,643144284,131684275504,51154785158,29954966018,31154791156,2964106506,3725033569,2525184431,-23817998580,535476374,101636010,681854540,12000,73944709760]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr61,lp30e42e37ebr73,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr77,lp30e42e37ebr66,lp30e42e37ebr78,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr70,lp30e42e37ebr75,lp30e42e37ebr79,lp30e42e37ebr80],[1,321572142,851378359,2217105360,15577395578,1482053253,1909002289,308091071,3668396288,267738187,50818005,340927270,6000,4182433277,16617046852]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr73,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr82,lp30e42e37ebr66,lp30e42e37ebr67,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr70,lp30e42e37ebr76],[1,321572142,69567171321,25577392579,14977483009,15577395578,1482053253,6000,3725021569,3125109000,-11908999290,267738187,50818005,340927270,36972354880]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr61,lp30e42e37ebr21,lp30e42e37ebr73,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr83,lp30e42e37ebr78,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr70,lp30e42e37ebr84,lp30e42e37ebr79,lp30e42e37ebr80],[2,643144284,1086574576,3818004578,5050392862,31154791156,2964106506,2525196431,7336792576,535476374,101636010,681854540,2525184431,12182871132,34466457988]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr61,lp30e42e37ebr73,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr85,lp30e42e37ebr66,lp30e42e37ebr67,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr86,lp30e42e37ebr87],[6,1929432852,18707551271,2787572977,73944709760,19519663708,48615432048,36000,5574935954,31883269317,2490714020,1606429122,304908030,8892319518,2045563620]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr61,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr85,lp30e42e37ebr66,lp30e42e37ebr78,lp30e42e37ebr90,lp30e42e37ebr91,lp30e42e37ebr92],[2,643144284,535476374,101636010,22502236847,31154791156,2964106506,5050416862,12000,8364866554,5050392862,15337195431,4182468277,-3045717783,681854540]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr61,lp30e42e37ebr63,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr85,lp30e42e37ebr66,lp30e42e37ebr78,lp30e42e37ebr90,lp30e42e37ebr91,lp30e42e37ebr86,lp30e42e37ebr87],[2,643144284,535476374,101636010,22502236847,31154791156,5050416862,12000,8364866554,5050392862,15337195431,4182468277,-3045717783,2964106506,681854540]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr61,lp30e42e37ebr45,lp30e42e37ebr73,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr83,lp30e42e37ebr85,lp30e42e37ebr66,lp30e42e37ebr78,lp30e42e37ebr93,lp30e42e37ebr94],[2,643144284,535476374,101636010,24159496693,3314519692,2525208431,31154791156,2964106506,12000,8364866554,2525184431,19519663708,3045717783,681854540]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr61,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr77,lp30e42e37ebr85,lp30e42e37ebr96,lp30e42e37ebr97,lp30e42e37ebr98,lp30e42e37ebr99,lp30e42e37ebr100],[12,3858865704,3212858244,42990248496,186928746936,17784639036,72000,13572388064,16729825108,80491556496,100388157140,30302357172,18580778157,609816060,4091127240]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr61,lp30e42e37ebr63,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr77,lp30e42e37ebr85,lp30e42e37ebr96,lp30e42e37ebr97,lp30e42e37ebr98,lp30e42e37ebr86,lp30e42e37ebr87],[12,3858865704,3212858244,609816060,42990248496,186928746936,72000,13572388064,16729825108,80491556496,100388157140,30302357172,18580778157,17784639036,4091127240]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr83,lp30e42e37ebr77,lp30e42e37ebr85,lp30e42e37ebr97,lp30e42e37ebr101,lp30e42e37ebr80,lp30e42e37ebr102],[4,1286288568,1070952748,203272020,14330082832,52663385748,9646196564,5928213012,24000,10100737724,12500436000,19746982288,1363709080,32864781192,4829883639]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr61,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr101,lp30e42e37ebr103,lp30e42e37ebr104,lp30e42e37ebr105,lp30e42e37ebr75,lp30e42e37ebr76],[2,643144284,535476374,101636010,29954966018,126633906642,51154785158,31154791156,2964106506,681854540,36205184018,6636354185,5050368862,12000,73944709760]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr106,lp30e42e37ebr101,lp30e42e37ebr80,lp30e42e37ebr103,lp30e42e37ebr105,lp30e42e37ebr75,lp30e42e37ebr79],[4,1286288568,1070952748,203272020,17510293756,59909932036,2399650276,5928213012,1704774639,1363709080,88681485176,12500436000,10100737724,24000,31840376588]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr61,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr101,lp30e42e37ebr103,lp30e42e37ebr104,lp30e42e37ebr105,lp30e42e37ebr76],[2,643144284,535476374,101636010,29954966018,126633906642,51154785158,31154791156,2964106506,12000,681854540,36205184018,6636354185,5050392862,73944709760]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr106,lp30e42e37ebr101,lp30e42e37ebr80,lp30e42e37ebr103,lp30e42e37ebr105,lp30e42e37ebr79],[4,1286288568,1070952748,203272020,17510293756,59909932036,2399650276,5928213012,24000,1704774639,1363709080,88681485176,12500436000,10100785724,31840376588]⟩]
private theorem lp30e42e37ebk8:FQ.allOk 14 lp30e42e37ebc8=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc9:List FQ.C:=[⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr77,lp30e42e37ebr85,lp30e42e37ebr106,lp30e42e37ebr101,lp30e42e37ebr80,lp30e42e37ebr103,lp30e42e37ebr107,lp30e42e37ebr71],[1,321572142,267738187,50818005,3582520708,15577395578,1482053253,9759831854,599912569,576171802,340927270,20387588293,2525196431,7234635423,6000]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr106,lp30e42e37ebr101,lp30e42e37ebr41,lp30e42e37ebr108,lp30e42e37ebr105,lp30e42e37ebr109,lp30e42e37ebr110],[4,1286288568,1070952748,203272020,22309594308,62309582312,5928213012,24000,4829883639,1363709080,98280086280,24570056570,10100785724,12500436000,34670842294]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr61,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr96,lp30e42e37ebr101,lp30e42e37ebr41,lp30e42e37ebr105,lp30e42e37ebr111,lp30e42e37ebr112],[1,321572142,267738187,50818005,1704774639,1877746069,15577395578,1482053253,6000,7455144646,340927270,7781986209,2525196431,2304687208,4829883639]⟩]
private theorem lp30e42e37ebk9:FQ.allOk 14 lp30e42e37ebc9=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc10:List FQ.C:=[⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr67,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr70,lp30e42e37ebr113,lp30e42e37ebr41,lp30e42e37ebr114,lp30e42e37ebr105,lp30e42e37ebr109,lp30e42e37ebr115],[1,321572142,5577398577,15577395578,1482053253,6000,-15851267420,267738187,50818005,340927270,9759831854,24570021570,9759831854,2525196431,3125109000,22044860139]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr61,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr82,lp30e42e37ebr66,lp30e42e37ebr67,lp30e42e37ebr68,lp30e42e37ebr69,lp30e42e37ebr70,lp30e42e37ebr116,lp30e42e37ebr117],[6,1929432852,13132615317,5574935954,73944709760,19519663708,8892319518,36000,48615360048,31883269317,8065859974,1606429122,304908030,2045563620,5575145954,2787572977]⟩,⟨[lp30e42e37ebr59,lp30e42e37ebr60,lp30e42e37ebr88,lp30e42e37ebr89,lp30e42e37ebr118,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr65,lp30e42e37ebr81,lp30e42e37ebr85,lp30e42e37ebr106,lp30e42e37ebr101,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr116,lp30e42e37ebr117],[3,964716426,803214561,152454015,6587859023,36972354880,9759831854,4446159759,18000,2787467977,7956268016,1022781810,31883269317,7575589293,34670842294,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr21,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr77,lp30e42e37ebr120,lp30e42e37ebr86,lp30e42e37ebr121,lp30e42e37ebr122],[1,267738187,50818005,3125104000,8643643030,15351272738,13272708370,2304687208,1482053253,320585799,6000,2845770230,321572142,6712375034,340927270,4829883639]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr120,lp30e42e37ebr86,lp30e42e37ebr123,lp30e42e37ebr124,lp30e42e37ebr122],[6,1606429122,304908030,18750624000,54190368002,13944589754,87889299514,19519663708,8892319518,36000,15151106586,1929432852,51657331124,622678505,2045563620,34670842294]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr120,lp30e42e37ebr86,lp30e42e37ebr125,lp30e42e37ebr69,lp30e42e37ebr124,lp30e42e37ebr122],[6,304908030,18750624000,54190368002,13944589754,87889299514,19519663708,8892319518,36000,15151106586,1929432852,51657331124,622678505,1606429122,2045563620,34670842294]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr21,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr120,lp30e42e37ebr126,lp30e42e37ebr127,lp30e42e37ebr128,lp30e42e37ebr129,lp30e42e37ebr124],[1,267738187,50818005,2702908187,24666865025,20356053887,15155199765,1482053253,6000,2525184431,321572142,422195813,2947392244,8071048602,1311760985,340927270]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr74,lp30e42e37ebr83,lp30e42e37ebr77,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr132,lp30e42e37ebr133,lp30e42e37ebr134,lp30e42e37ebr135,lp30e42e37ebr136,lp30e42e37ebr80],[1,321572142,13206603873,2370791705,1482053253,4936745572,6000,2525184431,1811641572,1175332275,40757436,3268964386,267738187,50818005,340927270,13112183434]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr133,lp30e42e37ebr134,lp30e42e37ebr135,lp30e42e37ebr136,lp30e42e37ebr41,lp30e42e37ebr105,lp30e42e37ebr137],[3,964716426,5172641170,36972354880,9759831854,4446159759,18000,7960109147,1245357010,9806893158,803214561,152454015,1022781810,26710628147,7575589293,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr130,lp30e42e37ebr133,lp30e42e37ebr138,lp30e42e37ebr70,lp30e42e37ebr139,lp30e42e37ebr140],[6,1929432852,1606429122,10345282340,73944709760,19519663708,8892319518,38270149708,36000,53421256294,15920218294,19613786316,622678505,304908030,2045563620,34670842294]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr141,lp30e42e37ebr142,lp30e42e37ebr133,lp30e42e37ebr143,lp30e42e37ebr69,lp30e42e37ebr139],[2,643144284,101636010,1427117718,14241922266,5877055712,37031846868,2964106506,12000,5050368862,7461938003,2411545141,16184109336,-3045717783,535476374,681854540]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr141,lp30e42e37ebr142,lp30e42e37ebr133,lp30e42e37ebr124,lp30e42e37ebr144],[2,643144284,535476374,101636010,1427117718,14241922266,5877055712,37031846868,2964106506,12000,5050368862,7461938003,2411545141,16184109336,681854540,3045717783]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr61,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr130,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr148,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr75,lp30e42e37ebr150],[6,10345282340,73944709760,19519663708,8892319518,5574935954,18327497748,643144284,2045563620,622678505,1606429122,304908030,63766538634,15151106586,36000,34670842294]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr61,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr130,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr148,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr150],[6,10345282340,73944709760,19519663708,8892319518,36000,5574935954,18327497748,643144284,2045563620,622678505,1606429122,304908030,63766538634,15151178586,34670842294]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr141,lp30e42e37ebr142,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr151],[2,535476374,101636010,1427117718,14241922266,5877055712,37031846868,2964106506,12000,5050368862,7461938003,2411545141,15755346480,214381428,681854540,3045717783]⟩]
private theorem lp30e42e37ebk10:FQ.allOk 15 lp30e42e37ebc10=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc11:List FQ.C:=[⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr21,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr120,lp30e42e37ebr86,lp30e42e37ebr153,lp30e42e37ebr121,lp30e42e37ebr154],[5,1338690935,254090025,15625520000,1132518754,17335246147,55842117751,22044860139,7410266265,39380341286,30000,17335421147,1607860710,19933881074,1703499262,1704636350,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr152,lp30e42e37ebr120,lp30e42e37ebr86,lp30e42e37ebr123,lp30e42e37ebr124,lp30e42e37ebr154],[5,1338690935,254090025,15625520000,16202727393,55842117751,22044860139,7410266265,40512860040,30000,1132518754,17335421147,1607860710,19933881074,3408135612,1704636350,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr100,lp30e42e37ebr155,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr120,lp30e42e37ebr130,lp30e42e37ebr126,lp30e42e37ebr156,lp30e42e37ebr128,lp30e42e37ebr125,lp30e42e37ebr69,lp30e42e37ebr124,lp30e42e37ebr154,lp30e42e37ebr80],[6,304908030,3791807870,81283780884,8892319518,36000,5050368862,1929432852,3077386290,12180592584,9647417706,18678797520,-3046857057,1606429122,2045563620,8842176732,90570003932]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr21,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr120,lp30e42e37ebr125,lp30e42e37ebr69,lp30e42e37ebr124,lp30e42e37ebr154,lp30e42e37ebr157],[6,304908030,18750624000,37240008438,48709728880,70997317516,22467055952,8892319518,11375423610,36000,8842176732,1929432852,2096374627,1606429122,2045563620,8842176732,19933881074]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr118,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr158,lp30e42e37ebr159,lp30e42e37ebr160],[6,1929432852,58996402248,73944709760,19519663708,8892319518,13944589754,36000,29095696340,49727898272,40245778248,2490714020,1606429122,304908030,17335421147,2045563620,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr118,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr161,lp30e42e37ebr162,lp30e42e37ebr70,lp30e42e37ebr163,lp30e42e37ebr160],[6,1929432852,58996402248,73944709760,19519663708,8892319518,13944589754,36000,29095696340,49727898272,40245778248,2490714020,17335421147,1606429122,304908030,2045563620,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr118,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr164,lp30e42e37ebr162,lp30e42e37ebr165,lp30e42e37ebr136,lp30e42e37ebr160],[6,1929432852,58996402248,73944709760,19519663708,8892319518,13944589754,36000,29095696340,49727898272,40245778248,2490714020,17335421147,1606429122,304908030,2045563620,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr166,lp30e42e37ebr120,lp30e42e37ebr131,lp30e42e37ebr167,lp30e42e37ebr168,lp30e42e37ebr169,lp30e42e37ebr170,lp30e42e37ebr171,lp30e42e37ebr160],[3,7194981061,10970263308,36972354880,9759831854,4446159759,18000,5395222354,2180330939,964716426,1245357010,9152625816,803214561,152454015,3162752052,1022781810,3001232196]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr100,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr172,lp30e42e37ebr173,lp30e42e37ebr174,lp30e42e37ebr125,lp30e42e37ebr69,lp30e42e37ebr124],[9,2894149278,457362045,281883690192,110550247716,41681745872,13338479277,54000,7575553293,84245241442,21131471165,49257407165,128146011967,-56832960458,31763846495,2409643683,3068345430]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr86,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr175,lp30e42e37ebr176],[15,4823582130,4016072805,762270075,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,54978061092,39380341286,-52006263441,10224406836,5113909050]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr86,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr177,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr147],[15,4823582130,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,54978061092,39380341286,-52006263441,10224406836,4016072805,762270075,5113909050]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr155,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr138,lp30e42e37ebr70,lp30e42e37ebr139,lp30e42e37ebr105,lp30e42e37ebr178],[1,321572142,267738187,16584766587,5336403212,5817563724,1482053253,6000,23943558640,4663593789,7788697789,-13606261513,2371490003,50818005,340927270,2525196431,16898628806]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr118,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr174,lp30e42e37ebr133,lp30e42e37ebr138,lp30e42e37ebr70,lp30e42e37ebr139,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr179,lp30e42e37ebr180],[2,643144284,535476374,6250208000,11154797154,31154791156,2964106506,12000,19519663708,45577256188,-3045717783,101636010,681854540,49140043140,5050392862,44089720278,19519663708]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr118,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr86,lp30e42e37ebr174,lp30e42e37ebr138,lp30e42e37ebr70,lp30e42e37ebr139,lp30e42e37ebr181,lp30e42e37ebr105,lp30e42e37ebr182],[2,643144284,535476374,117934443502,126633906642,51154785158,31154791156,2964106506,12000,141351490748,-73944709760,12531677795,101636010,681854540,111684235502,5050392862,73944709760]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr130,lp30e42e37ebr183,lp30e42e37ebr174,lp30e42e37ebr141,lp30e42e37ebr133,lp30e42e37ebr184,lp30e42e37ebr124,lp30e42e37ebr80],[6,1929432852,1606429122,304908030,29375952816,93464373468,8892319518,36000,5050368862,769015708,19519639708,53508550262,5050440862,48552328008,9137153349,2045563620,92023028586]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr174,lp30e42e37ebr141,lp30e42e37ebr133,lp30e42e37ebr184,lp30e42e37ebr124,lp30e42e37ebr41,lp30e42e37ebr185,lp30e42e37ebr105],[2,643144284,535476374,101636010,6250208000,3541776272,31154791156,2964106506,12000,4823090282,14696573426,16184109336,3045717783,681854540,-13188026836,4823090282,5050392862]⟩]
private theorem lp30e42e37ebk11:FQ.allOk 16 lp30e42e37ebc11=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc12:List FQ.C:=[⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr130,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr188],[5,1338690935,254090025,14492826246,38506696604,4709438992,7410266265,30000,1709901147,17335421147,-17335421147,-19933881074,-1607860710,1704636350,18467939901,12625982155,3408135612]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr100,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr130,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr189,lp30e42e37ebr69],[5,254090025,14492826246,38506696604,4709438992,7410266265,30000,1709901147,17335421147,-17335421147,-19933881074,-1607860710,1704636350,18467939901,12625982155,3408135612,1338690935]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr183,lp30e42e37ebr174,lp30e42e37ebr141,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr190],[2,535476374,101636010,1427117718,8364866554,31154791156,2964106506,12000,4823090282,14469270846,5050392862,15540965052,-643144284,681854540,20573605138,5050392862,3045717783]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr191,lp30e42e37ebr174,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr80,lp30e42e37ebr71,lp30e42e37ebr192,lp30e42e37ebr188],[5,1338690935,254090025,15625520000,16202727393,55842117751,22044860139,7410266265,12625982155,-17335421147,-19933881074,-1607860710,1704636350,18467939901,30000,17335421147,3408135612]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr191,lp30e42e37ebr174,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr80,lp30e42e37ebr71,lp30e42e37ebr192,lp30e42e37ebr189,lp30e42e37ebr69],[5,254090025,15625520000,16202727393,55842117751,22044860139,7410266265,12625982155,-17335421147,-19933881074,-1607860710,1704636350,18467939901,30000,17335421147,3408135612,1338690935]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr191,lp30e42e37ebr130,lp30e42e37ebr183,lp30e42e37ebr174,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr80,lp30e42e37ebr71,lp30e42e37ebr192,lp30e42e37ebr190],[2,535476374,101636010,9791984272,31154791156,2964106506,5050392862,1098078713,7348286713,19519663708,15540965052,-643144284,681854540,38249980155,12000,2525196431,3045717783]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr174,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr41,lp30e42e37ebr185,lp30e42e37ebr105,lp30e42e37ebr188],[5,1338690935,254090025,15625520000,16202727393,55842117751,22044860139,7410266265,30000,-17335421147,-19933881074,-1607860710,1704636350,18467939901,-17335421147,12625982155,3408135612]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr174,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr41,lp30e42e37ebr185,lp30e42e37ebr105,lp30e42e37ebr189,lp30e42e37ebr69],[5,254090025,15625520000,16202727393,55842117751,22044860139,7410266265,30000,-17335421147,-19933881074,-1607860710,1704636350,18467939901,-17335421147,12625982155,3408135612,1338690935]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr174,lp30e42e37ebr141,lp30e42e37ebr186,lp30e42e37ebr187,lp30e42e37ebr147,lp30e42e37ebr41,lp30e42e37ebr185,lp30e42e37ebr105,lp30e42e37ebr190],[2,535476374,101636010,6250208000,3541776272,31154791156,2964106506,12000,4823090282,14696573426,15540965052,-643144284,681854540,-13188026836,4823090282,5050392862,3045717783]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr193],[15,4016072805,762270075,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,39380341286,-52006263441,-58193782512,1607860710,5113909050,10224406836]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr21,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr183,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr148,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr194,lp30e42e37ebr195],[9,62920557521,13338479277,54000,14128316976,22726767879,19658183049,10294344816,964716426,3068345430,-2342346084,2409643683,457362045,133132838899,22726767879,2909716285,94743024444]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr130,lp30e42e37ebr174,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr148,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr105,lp30e42e37ebr196],[2,117427856298,19665467416,1534341724,29620449432,2964106506,12000,28420634294,-34670842294,-63232518672,214381428,681854540,11764506933,535476374,101636010,5050392862,34670842294]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr191,lp30e42e37ebr174,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr148,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr80,lp30e42e37ebr71,lp30e42e37ebr192],[5,15625520000,16202727393,55842117751,22044860139,7410266265,12625982155,-17335421147,-19397927504,535953570,1704636350,3408135612,1338690935,254090025,18467939901,30000,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr81,lp30e42e37ebr130,lp30e42e37ebr174,lp30e42e37ebr145,lp30e42e37ebr146,lp30e42e37ebr147,lp30e42e37ebr148,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr41,lp30e42e37ebr185,lp30e42e37ebr105,lp30e42e37ebr197],[2,48994309432,31154791156,2964106506,12000,37839512278,19519663708,45148493332,214381428,681854540,-3045717783,535476374,101636010,11300530862,19519663708,5050392862,44089720278]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr99,lp30e42e37ebr100,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr183,lp30e42e37ebr172,lp30e42e37ebr174,lp30e42e37ebr141,lp30e42e37ebr198,lp30e42e37ebr199,lp30e42e37ebr147],[21,5622501927,1067178105,46691424646,59495875541,245216674545,46011514293,31123118313,126000,17676291017,987200204,17948559150,-32663249555,45739498160,627047820,6753014982,7159472670]⟩]
private theorem lp30e42e37ebk12:FQ.allOk 16 lp30e42e37ebc12=true:=by decide +kernel
@[reducible] private noncomputable def lp30e42e37ebc13:List FQ.C:=[⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr118,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr152,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr200,lp30e42e37ebr159,lp30e42e37ebr201],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,5354763740,1016360100,17335421147,6818545400,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr118,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr152,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr202,lp30e42e37ebr162,lp30e42e37ebr70,lp30e42e37ebr163,lp30e42e37ebr201],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,17335421147,5354763740,1016360100,6818545400,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr118,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr95,lp30e42e37ebr152,lp30e42e37ebr86,lp30e42e37ebr130,lp30e42e37ebr131,lp30e42e37ebr203,lp30e42e37ebr162,lp30e42e37ebr165,lp30e42e37ebr136,lp30e42e37ebr201],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,17335421147,5354763740,1016360100,6818545400,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr118,lp30e42e37ebr62,lp30e42e37ebr31,lp30e42e37ebr63,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr82,lp30e42e37ebr83,lp30e42e37ebr152,lp30e42e37ebr120,lp30e42e37ebr131,lp30e42e37ebr69,lp30e42e37ebr149,lp30e42e37ebr204,lp30e42e37ebr170,lp30e42e37ebr205,lp30e42e37ebr201],[20,62502080000,69340984588,4530075016,227898546020,88179440556,29641065060,157521365144,120000,69341684588,6431442840,54530169792,1656433393,1016360100,3698330347,79735524296,6818545400,17335421147]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr118,lp30e42e37ebr21,lp30e42e37ebr63,lp30e42e37ebr68,lp30e42e37ebr206,lp30e42e37ebr174,lp30e42e37ebr133,lp30e42e37ebr138,lp30e42e37ebr70,lp30e42e37ebr139,lp30e42e37ebr80,lp30e42e37ebr105,lp30e42e37ebr179,lp30e42e37ebr75,lp30e42e37ebr207],[2,643144284,535476374,6250208000,11154797154,31154791156,2964106506,19519663708,19519663708,45577256188,-3045717783,101636010,681854540,49140043140,5050368862,44089720278,12000,19519663708]⟩,⟨[lp30e42e37ebr119,lp30e42e37ebr60,lp30e42e37ebr99,lp30e42e37ebr118,lp30e42e37ebr45,lp30e42e37ebr62,lp30e42e37ebr64,lp30e42e37ebr68,lp30e42e37ebr208,lp30e42e37ebr86,lp30e42e37ebr174,lp30e42e37ebr138,lp30e42e37ebr70,lp30e42e37ebr139,lp30e42e37ebr181,lp30e42e37ebr105,lp30e42e37ebr75,lp30e42e37ebr209],[2,643144284,535476374,117934443502,126633906642,51154785158,31154791156,2964106506,73944709760,141351490748,-73944709760,12531677795,101636010,681854540,111684235502,5050368862,12000,73944709760]⟩]
private theorem lp30e42e37ebk13:FQ.allOk 17 lp30e42e37ebc13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseP32x60x824:Rules53 .p 32 ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz ezr z0x0 z0x1 z0x2 z0x3 d0x0 d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz re ezr z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 2 ζ h.q.hc h.q.he.1 h.q.hr h.bi h.cz uk ezr erz z0x1 z0x2 z0x3 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (FQ.f1 lp30e42e37ebk0 0 d0x0 d3x4)
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz z0x1 z0x2 z0x3 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 5 ζ h.q.hc h.q.he.1 h.q.hr h.bi h.so un ut ez ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz un ut ez ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi un ut ez ezr erz hz.hw z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 9 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz ut uv uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi ut uv uk ez kz kwz z0x0 z0x1 z0x2
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lp30e42e37ebk4 0 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz ut uk ez kwz z0x1 d0x0 d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp30e42e37ebk1 0 d3x0 d4x0 d5x0)
        ·rcases step53 k (-1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz z0x1 d1x0 d2x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz z0x0 z0x1 d0x0 d1x0 d3x0 d5x0 d6x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 z0x1 d1x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x0 d3x0 d4x1 d4x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz uk ez z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d0x3 d0x5 ve d1x0
    ·rcases splitGap53 h.q.hp (by decide) (8) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lp30e42e37ebk3 0 z0x0 d0x0 ve d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp30e42e37ebk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 kz z0x1 d0x0 d0x5 d1x0 d2x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz un ut uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.bi h.so h.cz ut uv cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 5 ζ h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.bi h.so h.cz ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases step53 r (33) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 2 ζ h.q.hX h.q.ha h.bi h.cz ut av cm ie ef her hw z0x0 z0x1 z0x2 d0x0 d2x0
     ·exact False.elim (FQ.f5 lp30e42e37ebk3 1 hg z0x0 d0x0 d1x0 d2x1 d2x3)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 3 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz un ut av cm z0x0 z0x1 z0x2 d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp30e42e37ebk13 0 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut uv av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 4 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp30e42e37ebk13 1 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut uv av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 5 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp30e42e37ebk13 2 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut uv av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 6 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 7 ζ h.q.hc h.bi h.so h.cz re ut uk ie hk hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp30e42e37ebk1 1 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 8 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp30e42e37ebk13 3 ζ h.q.he.2 h.q.hv.2 h.b0 h.bi h.so h.cz un ut av cm hk hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 7 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz ut uv ue cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact False.elim (FQ.f8 lp30e42e37ebk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp30e42e37ebk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.bi h.so h.cz ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.bi h.so h.cz ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 r (22) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pole.1 hg ie la high.eq wax0 wax1 wax2 d2x0 d3x0
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lp30e42e37ebk1 0 d2x0 d4x0 d5x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp30e42e37ebk13 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ay high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp30e42e37ebk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz ya hg high.eq wax0 wax1 wax2 d0x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x0 d2x0 d4x1
        ·exact False.elim (FQ.f9 lp30e42e37ebk7 0 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d0x0 d4x2)
      ·exact False.elim (FQ.f9 lp30e42e37ebk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d2x2)
     ·exact False.elim (FQ.f6 lp30e42e37ebk4 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.bi h.cz ut uv high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut av ie lm high.eq high.w2 g0x0 wax0 wax1 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x1 d0x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.bi h.cz ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases hb2 g0x0 with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 0 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie la high.eq g0x0 g0x1 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 1 ζ h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie la high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d2x0
    ·rcases hb2 g0x0 with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz um high.eq g0x0 g0x1 y d0x0 d1x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 4 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz um high.eq g0x0 g0x1 y d0x0 d1x1 d1x2 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 5 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.cz um ie lm high.eq g0x0 g0x1 y d0x0 d1x1 d1x2 d2x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 7 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.bi h.so h.cz ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp30e42e37ebk1 0 d2x0 d3x0 d4x0)
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exact False.elim (FQ.f6 lp30e42e37ebk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 12 ζ h.q.he.1 h.bi h.so h.cz ie g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp30e42e37ebk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 13 ζ h.q.he.1 h.bi h.so h.cz h.pay.pole.1 ie g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d4x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 10 ζ h.q.hi h.cz h.pay.pole.1 lm la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x1 d4x0
       ·exact False.elim (FQ.f4 lp30e42e37ebk2 0 h.q.he.2 h.bi d1x0 d3x1 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 11 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 11 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz um high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x1 d2x2
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exact False.elim (FQ.f7 lp30e42e37ebk5 0 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 13 ζ h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp30e42e37ebk10 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.bi h.cz ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp30e42e37ebk12 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseP32x60x824
