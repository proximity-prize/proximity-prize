import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofA6463x266gen71br14
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpc55d6856b3r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpc55d6856b3r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpc55d6856b3r2:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpc55d6856b3r3:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lpc55d6856b3r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpc55d6856b3r5:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpc55d6856b3r6:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def lpc55d6856b3r7:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def lpc55d6856b3r8:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def lpc55d6856b3r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpc55d6856b3r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpc55d6856b3r11:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lpc55d6856b3r12:FQ.R:=.eq (.v 1) (.k 0)
private noncomputable def lpc55d6856b3r13:FQ.R:=.le (.v 0) (.add (.v 2) (.v 3))
private noncomputable def lpc55d6856b3r14:FQ.R:=.le (.sub (.add (.v 2) (.v 3)) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpc55d6856b3r15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpc55d6856b3r16:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpc55d6856b3r17:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpc55d6856b3r18:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def lpc55d6856b3r19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (6) (.v 4))
private noncomputable def lpc55d6856b3r20:FQ.R:=.le (.mul (4) (.add (.k 11) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lpc55d6856b3r21:FQ.R:=.le (.mul (4) (.add (.k 14) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lpc55d6856b3r22:FQ.R:=.le (.v 4) (.mul (16) (.k 4))
private noncomputable def lpc55d6856b3r23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpc55d6856b3r24:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpc55d6856b3r25:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpc55d6856b3r26:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpc55d6856b3r27:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpc55d6856b3r28:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 4))
private noncomputable def lpc55d6856b3r29:FQ.R:=.eq (.v 3) (.v 5)
private noncomputable def lpc55d6856b3r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 2))) (.mul (6) (.v 5))
private noncomputable def lpc55d6856b3r31:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def lpc55d6856b3r32:FQ.R:=.le (.mul (4) (.add (.k 11) (.k 1))) (.add (.sub (.sub (.v 2) (.v 4)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lpc55d6856b3r33:FQ.R:=.le (.add (.add (.v 6) (.v 1)) (.mul (2) (.v 0))) (.mul (4) (.k 14))
private noncomputable def lpc55d6856b3r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpc55d6856b3r35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpc55d6856b3r36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpc55d6856b3r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpc55d6856b3r38:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpc55d6856b3r39:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lpc55d6856b3r40:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lpc55d6856b3r41:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lpc55d6856b3r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lpc55d6856b3r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lpc55d6856b3r44:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lpc55d6856b3r45:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpc55d6856b3r46:FQ.R:=.le (.add (.v 0) (.v 3)) (.v 4)
private noncomputable def lpc55d6856b3r47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 6)) (.v 7))
private noncomputable def lpc55d6856b3r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 7)) (.v 5))) (.mul (5) (.v 1))
private noncomputable def lpc55d6856b3r49:FQ.R:=.le (.add (.add (.v 8) (.v 6)) (.mul (2) (.v 4))) (.mul (4) (.k 11))
private noncomputable def lpc55d6856b3r50:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpc55d6856b3r51:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def lpc55d6856b3r52:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 8)) (.v 5))
private noncomputable def lpc55d6856b3r53:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpc55d6856b3r54:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lpc55d6856b3r55:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 8)) (.v 9))
private noncomputable def lpc55d6856b3r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 9)) (.v 5))) (.mul (5) (.v 6))
private noncomputable def lpc55d6856b3r57:FQ.R:=.le (.add (.add (.v 4) (.v 8)) (.mul (2) (.v 0))) (.mul (4) (.k 11))
private noncomputable def lpc55d6856b3r58:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lpc55d6856b3r59:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7169639453) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-13478694416) (.v 2))) (.mul (3074580926) (.v 3))) (.mul (3664768182) (.sub (.v 4) (.v 5)))) (.mul (-3131466363) (.v 6))) (.mul (-357860259) (.sub (.v 7) (.v 5)))) (.mul (495001128) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2304739433) (.v 11))) (.mul (52339180) (.v 12))) (.mul (200) (.v 10))) (.mul (1106274938) (.v 13))) (.mul (178675377) (.v 14))) (.mul (184379155) (.v 15))) (.k 0)
private noncomputable def lpc55d6856b3r60:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpc55d6856b3r61:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpc55d6856b3r62:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpc55d6856b3r63:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpc55d6856b3r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpc55d6856b3r65:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpc55d6856b3r66:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpc55d6856b3r67:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpc55d6856b3r68:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lpc55d6856b3r69:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpc55d6856b3r70:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lpc55d6856b3r71:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpc55d6856b3r72:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpc55d6856b3r73:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpc55d6856b3r74:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpc55d6856b3r75:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpc55d6856b3r76:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpc55d6856b3r77:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lpc55d6856b3r78:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpc55d6856b3r79:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpc55d6856b3r80:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpc55d6856b3r81:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpc55d6856b3r82:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpc55d6856b3r83:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpc55d6856b3r84:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lpc55d6856b3r85:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpc55d6856b3r86:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpc55d6856b3r87:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lpc55d6856b3r88:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpc55d6856b3r89:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpc55d6856b3r90:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lpc55d6856b3r91:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpc55d6856b3r92:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lpc55d6856b3r93:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpc55d6856b3r94:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpc55d6856b3r95:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpc55d6856b3r96:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpc55d6856b3r97:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lpc55d6856b3r98:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpc55d6856b3r99:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lpc55d6856b3r100:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lpc55d6856b3r101:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def lpc55d6856b3r102:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def lpc55d6856b3r103:FQ.R:=.le (.mul (-6) (.v 16)) (.v 15)
private noncomputable def lpc55d6856b3r104:FQ.R:=.le (.neg (.v 16)) (.v 14)
private noncomputable def lpc55d6856b3r105:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpc55d6856b3r106:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lpc55d6856b3r107:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpc55d6856b3r108:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 16)
private noncomputable def lpc55d6856b3r109:FQ.R:=.le (.mul (-4) (.v 16)) (.v 15)
private noncomputable def lpc55d6856b3r110:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpc55d6856b3r111:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lpc55d6856b3r112:FQ.R:=.le (.v 8) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpc55d6856b3r113:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 8))) (.k 2)) (.mul (3) (.add (.add (.v 12) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpc55d6856b3r114:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lpc55d6856b3r115:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.v 8) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 12))
private noncomputable def lpc55d6856b3r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 8))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lpc55d6856b3r117:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpc55d6856b3r118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.v 8) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpc55d6856b3r119:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpc55d6856b3r120:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 8))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpc55d6856b3r121:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 8)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpc55d6856b3r122:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 12)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 8)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpc55d6856b3r123:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 12) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpc55d6856b3r124:FQ.R:=.le (.mul (2) (.v 16)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc55d6856b3r125:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 16))
private noncomputable def lpc55d6856b3r126:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpc55d6856b3r127:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpc55d6856b3r128:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpc55d6856b3r129:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpc55d6856b3r130:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lpc55d6856b3r131:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpc55d6856b3r132:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpc55d6856b3r133:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpc55d6856b3r134:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpc55d6856b3r135:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpc55d6856b3r136:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 16))
private noncomputable def lpc55d6856b3r137:FQ.R:=.le (.add (.mul (-6) (.v 16)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpc55d6856b3r138:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7169639453) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-13478694416) (.v 2))) (.mul (3074580926) (.v 3))) (.mul (3664768182) (.sub (.v 4) (.v 5)))) (.mul (-3131466363) (.v 6))) (.mul (-357860259) (.sub (.v 7) (.v 5)))) (.mul (495001128) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2304739433) (.v 11))) (.mul (120) (.v 6))) (.mul (52339180) (.v 12))) (.mul (200) (.v 10))) (.mul (-3480388627) (.v 13))) (.mul (1106274938) (.v 14))) (.mul (178675377) (.v 15))) (.mul (184379155) (.v 16))) (.k 0)
private noncomputable def lpc55d6856b3r139:FQ.R:=.le (.neg (.v 17)) (.v 15)
private noncomputable def lpc55d6856b3r140:FQ.R:=.le (.k 64) (.v 17)
private noncomputable def lpc55d6856b3r141:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def lpc55d6856b3r142:FQ.R:=.le (.add (.mul (-6) (.v 17)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lpc55d6856b3r143:FQ.R:=.le (.sub (.mul (2) (.v 13)) (.v 0)) (.v 4)
private noncomputable def lpc55d6856b3r144:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpc55d6856b3r145:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpc55d6856b3r146:FQ.R:=.le (.add (.mul (2) (.v 13)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def lpc55d6856b3r147:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc55d6856b3r148:FQ.R:=.le (.mul (-6) (.v 17)) (.v 16)
private noncomputable def lpc55d6856b3r149:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 17)
private noncomputable def lpc55d6856b3r150:FQ.R:=.le (.sub (.v 13) (.v 17)) (.v 11)
private noncomputable def lpc55d6856b3r151:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpc55d6856b3r152:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def lpc55d6856b3r153:FQ.R:=.le (.add (.v 17) (.v 6)) (.v 4)
private noncomputable def lpc55d6856b3r154:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 17))
private noncomputable def lpc55d6856b3r155:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lpc55d6856b3r156:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpc55d6856b3r157:FQ.R:=.le (.mul (3) (.v 17)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc55d6856b3r158:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpc55d6856b3r159:FQ.R:=.eq (.v 13) (.v 17)
private noncomputable def lpc55d6856b3r160:FQ.R:=.le (.mul (4) (.v 17)) (.v 15)
private noncomputable def lpc55d6856b3r161:FQ.R:=.le (.mul (15) (.v 17)) (.v 16)
private noncomputable def lpc55d6856b3r162:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpc55d6856b3r163:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpc55d6856b3r164:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lpc55d6856b3r165:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpc55d6856b3r166:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def lpc55d6856b3r167:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpc55d6856b3r168:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpc55d6856b3r169:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lpc55d6856b3r170:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpc55d6856b3r171:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lpc55d6856b3r172:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 17))
private noncomputable def lpc55d6856b3r173:FQ.R:=.le (.mul (0) (.v 17)) (.v 16)
private noncomputable def lpc55d6856b3r174:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 17))
private noncomputable def lpc55d6856b3r175:FQ.R:=.le (.mul (3) (.v 17)) (.v 16)
private noncomputable def lpc55d6856b3r176:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 17))
private noncomputable def lpc55d6856b3r177:FQ.R:=.le (.mul (-2) (.v 17)) (.v 16)
private noncomputable def lpc55d6856b3r178:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13))) (.v 6)) (.mul (2) (.k 2))
private noncomputable def lpc55d6856b3r179:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 11))
private noncomputable def lpc55d6856b3r180:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13))) (.v 6))
private noncomputable def lpc55d6856b3r181:FQ.R:=.le (.mul (4) (.add (.k 11) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lpc55d6856b3r182:FQ.R:=.le (.v 17) (.mul (16) (.k 4))
private noncomputable def lpc55d6856b3r183:FQ.R:=.le (.mul (16) (.add (.k 4) (.k 1))) (.v 17)
private noncomputable def lpc55d6856b3r184:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13))) (.v 6)) (.mul (2) (.k 5))
private noncomputable def lpc55d6856b3r185:FQ.R:=.le (.mul (2) (.add (.k 5) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13))) (.v 6))
private noncomputable def lpc55d6856b3r186:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lpc55d6856b3r187:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpc55d6856b3r188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 17))
private noncomputable def lpc55d6856b3r189:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lpc55d6856b3r190:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lpc55d6856b3r191:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lpc55d6856b3r192:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 11))
private noncomputable def lpc55d6856b3r193:FQ.R:=.le (.v 12) (.k 213)
private noncomputable def lpc55d6856b3r194:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 12)
private noncomputable def lpc55d6856b3r195:FQ.R:=.le (.v 17) (.mul (16) (.k 5))
private noncomputable def lpc55d6856b3r196:FQ.R:=.le (.mul (16) (.add (.k 5) (.k 1))) (.v 17)
private noncomputable def lpc55d6856b3r197:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpc55d6856b3r198:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lpc55d6856b3r199:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def lpc55d6856b3r200:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lpc55d6856b3r201:FQ.R:=.le (.mul (7) (.v 17)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc55d6856b3r202:FQ.R:=.le (.mul (8) (.v 17)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc55d6856b3r203:FQ.R:=.eq (.v 13) (.mul (2) (.v 17))
private noncomputable def lpc55d6856b3r204:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lpc55d6856b3r205:FQ.R:=.le (.mul (-4) (.v 17)) (.v 16)
private noncomputable def lpc55d6856b3r206:FQ.R:=.eq (.v 13) (.mul (3) (.v 17))
private noncomputable def lpc55d6856b3r207:FQ.R:=.le (.mul (4) (.v 17)) (.v 13)
private noncomputable def lpc55d6856b3r208:FQ.R:=.le (.mul (4) (.v 17)) (.v 11)
private noncomputable def lpc55d6856b3r209:FQ.R:=.le (.sub (.v 18) (.v 17)) (.v 15)
private noncomputable def lpc55d6856b3r210:FQ.R:=.le (.v 18) (.v 17)
private noncomputable def lpc55d6856b3r211:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 13))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lpc55d6856b3r212:FQ.R:=.le (.sub (.mul (4) (.v 13)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lpc55d6856b3r213:FQ.R:=.le (.v 18) (.mul (2) (.v 17))
private noncomputable def lpc55d6856b3r214:FQ.R:=.le (.mul (2) (.v 17)) (.v 15)
private noncomputable def lpc55d6856b3r215:FQ.R:=.le (.v 18) (.mul (3) (.v 17))
private noncomputable def lpc55d6856b3r216:FQ.R:=.le (.mul (7) (.v 17)) (.v 16)
private noncomputable def lpc55d6856b3r217:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpc55d6856b3r218:FQ.R:=.le (.mul (2) (.v 17)) (.v 13)
private noncomputable def lpc55d6856b3r219:FQ.R:=.le (.add (.mul (-4) (.v 17)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lpc55d6856b3r220:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 13)) (.v 17))
private noncomputable def lpc55d6856b3r221:FQ.R:=.le (.mul (4) (.v 13)) (.v 15)
private noncomputable def lpc55d6856b3r222:FQ.R:=.le (.mul (4) (.v 13)) (.v 18)
@[reducible] private noncomputable def lpc55d6856b3c0:List FQ.C:=[⟨[lpc55d6856b3r0,lpc55d6856b3r1],[1,1]⟩,⟨[lpc55d6856b3r1,lpc55d6856b3r0],[1,1]⟩]
private theorem lpc55d6856b3k0:FQ.allOk 1 lpc55d6856b3c0=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c1:List FQ.C:=[⟨[lpc55d6856b3r0,lpc55d6856b3r2,lpc55d6856b3r3],[2,1,1]⟩,⟨[lpc55d6856b3r4,lpc55d6856b3r2,lpc55d6856b3r5],[1,1,1]⟩,⟨[lpc55d6856b3r6,lpc55d6856b3r7,lpc55d6856b3r8],[1,1,1]⟩]
private theorem lpc55d6856b3k1:FQ.allOk 2 lpc55d6856b3c1=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c2:List FQ.C:=[⟨[lpc55d6856b3r9,lpc55d6856b3r10],[1,1]⟩]
private theorem lpc55d6856b3k2:FQ.allOk 3 lpc55d6856b3c2=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c3:List FQ.C:=[⟨[lpc55d6856b3r11,lpc55d6856b3r12,lpc55d6856b3r13,lpc55d6856b3r14],[-1,1,1,1]⟩]
private theorem lpc55d6856b3k3:FQ.allOk 4 lpc55d6856b3c3=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c4:List FQ.C:=[⟨[lpc55d6856b3r15,lpc55d6856b3r16,lpc55d6856b3r17,lpc55d6856b3r18],[1,1,1,1]⟩]
private theorem lpc55d6856b3k4:FQ.allOk 5 lpc55d6856b3c4=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c5:List FQ.C:=[⟨[lpc55d6856b3r4,lpc55d6856b3r19,lpc55d6856b3r20,lpc55d6856b3r21,lpc55d6856b3r22],[16,1,4,4,6]⟩,⟨[lpc55d6856b3r4,lpc55d6856b3r23,lpc55d6856b3r24,lpc55d6856b3r25,lpc55d6856b3r26,lpc55d6856b3r27],[2,1,1,1,-3,1]⟩]
private theorem lpc55d6856b3k5:FQ.allOk 6 lpc55d6856b3c5=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c6:List FQ.C:=[⟨[lpc55d6856b3r4,lpc55d6856b3r23,lpc55d6856b3r28,lpc55d6856b3r29,lpc55d6856b3r30,lpc55d6856b3r31,lpc55d6856b3r32,lpc55d6856b3r33],[8,12,3,6,-1,6,5,4]⟩]
private theorem lpc55d6856b3k6:FQ.allOk 7 lpc55d6856b3c6=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c7:List FQ.C:=[⟨[lpc55d6856b3r15,lpc55d6856b3r34,lpc55d6856b3r35,lpc55d6856b3r36,lpc55d6856b3r37,lpc55d6856b3r38,lpc55d6856b3r39,lpc55d6856b3r40,lpc55d6856b3r41,lpc55d6856b3r42],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lpc55d6856b3r15,lpc55d6856b3r34,lpc55d6856b3r35,lpc55d6856b3r36,lpc55d6856b3r37,lpc55d6856b3r38,lpc55d6856b3r39,lpc55d6856b3r40,lpc55d6856b3r41,lpc55d6856b3r43],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lpc55d6856b3r15,lpc55d6856b3r44,lpc55d6856b3r45,lpc55d6856b3r46,lpc55d6856b3r47,lpc55d6856b3r48,lpc55d6856b3r49,lpc55d6856b3r50,lpc55d6856b3r51,lpc55d6856b3r52],[40,13,8,40,-4,-1,20,-40,-24,8]⟩]
private theorem lpc55d6856b3k7:FQ.allOk 9 lpc55d6856b3c7=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c8:List FQ.C:=[⟨[lpc55d6856b3r15,lpc55d6856b3r23,lpc55d6856b3r35,lpc55d6856b3r53,lpc55d6856b3r38,lpc55d6856b3r39,lpc55d6856b3r54,lpc55d6856b3r55,lpc55d6856b3r56,lpc55d6856b3r57,lpc55d6856b3r58],[16,56,8,8,13,8,24,-4,-1,20,24]⟩]
private theorem lpc55d6856b3k8:FQ.allOk 10 lpc55d6856b3c8=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c9:List FQ.C:=[⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r69,lpc55d6856b3r70,lpc55d6856b3r71,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r74,lpc55d6856b3r75],[2,4609478866,1066603638,6149155852,13623552388,715720518,2212549876,104678360,2296275924,990002256,4717720816,990002256,7329536364,357350754,368758310,10004632851,8024627939]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r76,lpc55d6856b3r77,lpc55d6856b3r71,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r79],[3,6914218299,3958765865,6864884770,6864873370,18076468174,3432441185,3318824814,157017540,19755614107,1485003384,13353164954,-2358860408,536026131,553137465,2970007368]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r82,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r83,lpc55d6856b3r84],[2,4609478866,59078242604,22415607086,20953088752,14339272906,2212549876,104678360,4296910179,990002256,6262932726,-13623552388,357350754,368758310,2316905267,36152936348]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r85,lpc55d6856b3r81,lpc55d6856b3r86,lpc55d6856b3r77,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r83,lpc55d6856b3r87,lpc55d6856b3r88],[2,4609478866,350883120,14339272906,2212549876,104678360,6262926726,4296907179,6000,990002256,715720518,357350754,368758310,2316902267,6864882370,26957388832]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r15,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r90,lpc55d6856b3r91,lpc55d6856b3r92,lpc55d6856b3r93,lpc55d6856b3r94,lpc55d6856b3r95],[1,2304739433,3000,7169636453,1106274938,52339180,990002456,495001128,-6507022111,178675377,184379155,3432441185,13478694416,3432441185,4296910179,3131466363,10171790293]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r71,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r96,lpc55d6856b3r97],[9,20742654897,21296384750,53878522202,10648205875,9956474442,471052620,8910022104,20852143803,1052646960,4455010152,28183197267,14921602366,1608078393,1659412395,21296418950,10121885995]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r98,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r96,lpc55d6856b3r97],[8,18437915464,8770546298,33822253202,57357091624,8850199504,418713440,276500515,7643519133,6362747722,3960009024,33822277202,9225636194,1429403016,1475033240,33822283602,13729767940]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r77,lpc55d6856b3r71,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r96,lpc55d6856b3r97],[3,6914218299,526323480,6864873370,18076468174,3432441185,3318824814,157017540,2970007368,6950714601,1485003384,9920722569,4506024362,536026131,553137465,6864884770,3432442385]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r98,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r83,lpc55d6856b3r96,lpc55d6856b3r97,lpc55d6856b3r99],[8,18437915464,8665867938,41463773482,57357091624,8850199504,15651413673,1024151362,3960009024,32670815242,25241425274,1429403016,1475033240,7731394025,58212341482,20219826260,209356720]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r98,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r73,lpc55d6856b3r83,lpc55d6856b3r96,lpc55d6856b3r97,lpc55d6856b3r100],[6,13828436598,5663390718,31353867952,42471794680,546024038,6637649628,12890730537,2970006768,23667101196,21849330272,1072052262,1106274930,6950715801,45485469352,17247120776,157017540]⟩]
private theorem lpc55d6856b3k9:FQ.allOk 16 lpc55d6856b3c9=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c10:List FQ.C:=[⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r66,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r69,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r74,lpc55d6856b3r75],[2,4609478866,1066603638,6149155852,13623552388,715720518,104678360,2296275924,990002256,4717720816,990002256,16,7329536364,357350754,2212549876,368758310,10004632851,8024627939]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r66,lpc55d6856b3r76,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r79],[3,6914218299,3958765865,6864884770,6864873370,18076468174,3432441185,157017540,19755614107,1485003384,24,13353164954,-2358860408,536026131,3318824814,553137465,2970007368]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r64,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r83,lpc55d6856b3r84],[2,4609478866,59078242604,22415607086,20953088752,14339272906,104678360,4296910179,990002256,16,6262932726,-13623552388,357350754,2212549876,368758310,2316905267,36152936348]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r66,lpc55d6856b3r85,lpc55d6856b3r81,lpc55d6856b3r86,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r83,lpc55d6856b3r87,lpc55d6856b3r88],[2,4609478866,350883120,14339272906,104678360,6262926726,4296907179,6000,990002256,16,715720518,357350754,2212549876,368758310,2316902267,6864882370,26957388832]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r15,lpc55d6856b3r63,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r90,lpc55d6856b3r91,lpc55d6856b3r92,lpc55d6856b3r93,lpc55d6856b3r94,lpc55d6856b3r95],[1,2304739433,3000,7169636453,52339180,990002456,495001128,8,-6507022111,178675377,1106274938,184379155,3432441185,13478694416,3432441185,4296910179,3131466363,10171790293]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r96,lpc55d6856b3r97],[9,20742654897,21296384750,53878522202,10648205875,471052620,8910022104,20852143803,1052646960,4455010152,72,28183197267,14921602366,1608078393,9956474442,1659412395,21296418950,10121885995]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r96,lpc55d6856b3r97],[8,18437915464,8770546298,33822253202,57357091624,418713440,276500515,7643519133,6362747722,3960009024,64,33822277202,9225636194,1429403016,8850199504,1475033240,33822283602,13729767940]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r96,lpc55d6856b3r97],[3,6914218299,526323480,6864873370,18076468174,3432441185,157017540,2970007368,6950714601,1485003384,24,9920722569,4506024362,536026131,3318824814,553137465,6864884770,3432442385]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r83,lpc55d6856b3r96,lpc55d6856b3r97,lpc55d6856b3r99],[8,18437915464,8665867938,41463773482,57357091624,15651413673,1024151362,3960009024,64,32670815242,25241425274,1429403016,8850199504,1475033240,7731394025,58212341482,20219826260,209356720]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r78,lpc55d6856b3r72,lpc55d6856b3r102,lpc55d6856b3r103,lpc55d6856b3r83,lpc55d6856b3r96,lpc55d6856b3r97,lpc55d6856b3r100],[6,13828436598,5663390718,31353867952,42471794680,546024038,12890730537,2970006768,48,23667101196,21849330272,1072052262,6637649628,1106274930,6950715801,45485469352,17247120776,157017540]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r105,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r106,lpc55d6856b3r107,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r110],[2,4609478866,357350754,168606670329,191632014067,14339272906,2212549876,104678360,4633810534,1980004912,990002256,8298726827,1966022547,5286912435,45887957101,-10131110821,368758310,4296910179]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r76,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r107,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r74,lpc55d6856b3r111],[2,4609478866,357350754,904668605,13145577970,14339272906,2212549876,3063635934,523391800,990002256,751690069,4520248646,2123960885,11021623085,-2584074063,368758310,95794432,104678360]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r112,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r67,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r113,lpc55d6856b3r90],[12,27656873196,2144104524,8751407792,64140472044,86035637436,13275299256,44670333084,11880029472,46040938800,7039419852,5940013536,13760680369,45282220548,-24754984333,2212549860,209356720,53750697420]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r114],[2,4609478866,357350754,4003996344,2116199438,10109905530,5567032246,14339272906,2212549876,4296910179,466610456,523391800,228298269,10005233170,-2060682263,368758310,2316905267,52339180]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r112,lpc55d6856b3r89,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r115],[2,4609478866,357350754,3179201853,8596511474,5231480449,14339272906,2212549876,580173144,1045434642,934570270,990002256,228298269,3362339909,5818098770,-2060682263,368758310,52339180]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r107,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r97,lpc55d6856b3r116],[2,4609478866,357350754,2160808925,10633297330,4781944546,14339272906,2212549876,4296910179,990002256,228298269,8162045751,273012019,-2060682263,368758310,2316905267,785087700,52339180]⟩]
private theorem lpc55d6856b3k10:FQ.allOk 17 lpc55d6856b3c10=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c11:List FQ.C:=[⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r99,lpc55d6856b3r117],[70,161331760310,12507276390,184078717920,4075411930,335182275310,232174965090,501874551710,77439245660,150391856265,34650078960,7990439415,322186533590,-72123879205,12906540850,81091684345,233305228,1598566072]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r118,lpc55d6856b3r119],[10,23047394330,1786753770,20987973905,45883423090,30508700825,71696364530,11062749380,11925015650,4950011280,1141491345,9559535245,34892225290,-10303411315,1843791550,2024991090,116652614,145043286]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r99,lpc55d6856b3r120],[110,253521337630,19654291470,224405470295,517580340790,329226164195,788660009830,121690243180,150469202350,54450124080,12556404795,85860857495,396677164990,-113337524465,20281707050,41568932190,1280088828,1598566072]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r99,lpc55d6856b3r121],[110,253521337630,19654291470,216412639935,525573171150,333222579375,788660009830,121690243180,154465617530,54450124080,12556404795,81864442315,396677164990,-113337524465,20281707050,45565347370,480805792,399641518]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r99,lpc55d6856b3r122],[230,530090069590,41095336710,447412809635,1096745858670,710180607935,1649016384190,254443235740,336416051350,113850259440,26254300935,157728619235,843948309270,-236978460245,42407205650,108715486470,1223307484,399641518]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r100,lpc55d6856b3r117],[30,69142182990,5360261310,78474262630,3746364210,144649426110,99836849650,215089093590,33188248140,64453652685,14850033840,3424474035,138413236150,-30910233945,5531374650,34753579005,116652614,668435086]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r100,lpc55d6856b3r120],[50,115236971650,8933768850,96474830195,241082376850,158376134825,358481822650,55313746900,77122970350,24750056400,5707456725,30299784125,186126387850,-51517056575,9218957750,27622847550,640044414,668435086]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r83,lpc55d6856b3r100,lpc55d6856b3r121],[10,23047394330,1786753770,19259785245,48216475370,30971611085,71696364530,11062749380,14720978190,4950011280,1141491345,6763572705,36521661690,-10303411315,1843791550,4820953630,50611136,35180794]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r107,lpc55d6856b3r108,lpc55d6856b3r109,lpc55d6856b3r100,lpc55d6856b3r122],[200,460947886600,35735075400,379214969920,964329507400,1433927290600,221254987600,198000491200,650025315800,99000225600,22829826900,754703675800,111001012100,633504539300,-206068226300,36875831000,1223307484,334217543]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r80,lpc55d6856b3r63,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r123,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r108,lpc55d6856b3r102,lpc55d6856b3r103],[6,13828436598,1072052262,18177617133,36161140636,43100476510,3469679337,43017818718,3427734096,2970006768,104678360,4586602775,10091066601,26875348710,-5658654989,6637649628,1106274930]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r77,lpc55d6856b3r123,lpc55d6856b3r101,lpc55d6856b3r71,lpc55d6856b3r98,lpc55d6856b3r107,lpc55d6856b3r124,lpc55d6856b3r103],[6,13828436598,1072052262,97046815,43100476510,43017818718,6637649628,3427734096,83890482,2970006768,104678360,3607608136,13560745938,5325099055,21550249655,5658654989,1106274930]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r88,lpc55d6856b3r126,lpc55d6856b3r93,lpc55d6856b3r79],[6,13828436598,1072052262,7917531730,13729746740,36152936348,6864882370,6637649628,314035080,2970006768,291,5497152273,1106274930,39682890276,26706329908,13901431602,5940014736]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r126,lpc55d6856b3r93,lpc55d6856b3r84],[2,4609478866,357350754,14690156026,59078242604,28678539812,14339272906,2212549876,104678360,1980004912,990002256,97,1832384091,368758310,20953088752,8593820358,36152936348]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r127,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r88,lpc55d6856b3r126,lpc55d6856b3r93,lpc55d6856b3r87],[2,4609478866,357350754,350877120,14339272906,2212549876,104678360,1980004912,990002256,97,6000,1832384091,368758310,26957388832,6613809846,8593820358,6864882370]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r128,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r96,lpc55d6856b3r97],[3,6914218299,536026131,3519527975,18571469302,2937440057,3318824814,157017540,2970007368,1485003384,3957042794,5874871114,6705618785,553137465,22811451906,12890730537,30171337804,15828170594]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r96,lpc55d6856b3r97,lpc55d6856b3r115],[322,742126097426,57533471394,1969874185248,338748752618,356220530036,2775104060,318780790832,159390363216,430588473181,973136889136,725602296215,59370087910,2012007702344,1383605077638,3496488975796,1722353830256,7039055950]⟩]
private theorem lpc55d6856b3k11:FQ.allOk 17 lpc55d6856b3c11=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c12:List FQ.C:=[⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r89,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r96,lpc55d6856b3r97,lpc55d6856b3r99],[1,2304739433,178675377,405722605,6016025834,1153610619,1106274938,990002456,495001128,1493478198,3000618413,2409670195,184379155,5457910922,4296910179,11452824068,4927128998,26169590]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r65,lpc55d6856b3r89,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r96,lpc55d6856b3r97,lpc55d6856b3r100],[3,6914218299,536026131,1740559615,17786381602,3722527757,3318824814,2970007368,1485003384,4545858569,9001855239,7294434560,553137465,14803557366,12890730537,34096776304,15043082894,78508770]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r69,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r88,lpc55d6856b3r126,lpc55d6856b3r129,lpc55d6856b3r74,lpc55d6856b3r58,lpc55d6856b3r130],[2,4609478866,357350754,6901724410,14339272906,2212549876,13145583970,990002256,97,1219292280,1832384091,368758310,18836372142,4520248646,5598547212,1561291472,1513394056,104678360]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r15,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r91,lpc55d6856b3r131,lpc55d6856b3r93,lpc55d6856b3r94,lpc55d6856b3r132],[2,4609478866,357350754,6000,14339272906,2212549876,104678360,1980004912,990002256,97,1832384091,368758310,26957388832,6739349108,8593820358,6262932726,13353164954]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r61,lpc55d6856b3r15,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r101,lpc55d6856b3r125,lpc55d6856b3r109,lpc55d6856b3r91,lpc55d6856b3r93,lpc55d6856b3r133,lpc55d6856b3r134],[2,4609478866,357350754,7215765490,6000,14339272906,2212549876,104678360,1980004912,990002256,97,1832384091,368758310,26957388832,8593820358,6864882370,13478698216]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r69,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r135,lpc55d6856b3r127,lpc55d6856b3r125,lpc55d6856b3r102,lpc55d6856b3r103],[2,4609478866,357350754,7215759490,14339272906,104678360,1980004912,695512384,990002256,968291382,990002256,1475033353,6262932726,5896590988,6613815846,1832384091,2212549876,368758310]⟩,⟨[lpc55d6856b3r59,lpc55d6856b3r60,lpc55d6856b3r104,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r65,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r69,lpc55d6856b3r70,lpc55d6856b3r101,lpc55d6856b3r82,lpc55d6856b3r135,lpc55d6856b3r127,lpc55d6856b3r136,lpc55d6856b3r137],[2,4609478866,357350754,7215759490,14339272906,2212549876,104678360,1980004912,695512384,990002256,968291382,990002256,1094867568,6262932726,5896590988,6613815846,1832384091,368758310]⟩]
private theorem lpc55d6856b3k12:FQ.allOk 17 lpc55d6856b3c12=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c13:List FQ.C:=[⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r15,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r81,lpc55d6856b3r69,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r142,lpc55d6856b3r143],[2,4609478866,357350754,6262932486,10615814544,24094506760,13623552388,715720518,2212549876,104678360,41955141,1938049771,4717720816,990002256,5128394860,7698295474,368758310,7329536364]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r144,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r145,lpc55d6856b3r142,lpc55d6856b3r146],[5,11523697165,893376885,15657331215,798771643,20343565586,6191647989,25676391972,10171790293,5531374690,261695900,4950012280,7161516965,2475005640,2879635238,9304386773,1242668989,921895775,13353164954]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r147,lpc55d6856b3r148,lpc55d6856b3r143],[6,13828436598,1072052262,18788797458,40436076648,36152936348,6864882370,6637649628,314035080,5940014736,12514124751,462435617,2507571151,462435617,24820626212,32530328054,1179430204,1106274930,26706329908]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r76,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r149,lpc55d6856b3r148,lpc55d6856b3r146],[5,11523697165,893376885,15657331215,6990419632,20343565586,25676391972,10171790293,5531374690,261695900,4950012280,18574943967,13353164954,2475005640,1636966249,9304386773,1242668989,921895775,13353164954]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r15,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r70,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r151,lpc55d6856b3r152,lpc55d6856b3r153,lpc55d6856b3r154,lpc55d6856b3r73,lpc55d6856b3r148],[3,15860736105,22293790832,18076468174,3432441185,3318824814,157017540,2970007368,2495705649,1485003384,1485003384,6914218299,772604487,431818643,3526947582,9826217372,-589715102,536026131,553137465]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r15,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r155,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r70,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r152,lpc55d6856b3r153,lpc55d6856b3r156,lpc55d6856b3r157,lpc55d6856b3r148],[2,357350754,2314450108,21267916370,24512939530,14339272906,2212549876,104678360,1980004912,1349768686,1094680616,990002256,4609478866,1904366087,2351298388,3843804018,8121022690,1746647183,368758310]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r80,lpc55d6856b3r158,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r69,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r151,lpc55d6856b3r159,lpc55d6856b3r160,lpc55d6856b3r161,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r162],[2,4609478866,6971676105,357860259,14339272906,2212549876,104678360,1980004912,4717720816,990002256,412,6864876370,6960777254,357350754,368758310,20092512462,3876099542,13127808856]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r85,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r159,lpc55d6856b3r160,lpc55d6856b3r161,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r164,lpc55d6856b3r165],[1,2304739433,7169634953,1500,1106274938,52339180,990002456,6739346108,495001128,206,-3074577926,3480388627,178675377,184379155,13478688416,4296910179,3432436685,3607879865]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r159,lpc55d6856b3r160,lpc55d6856b3r161,lpc55d6856b3r93,lpc55d6856b3r166],[1,2304739433,3131466243,6739349908,6739346108,3799961899,3369674554,1106274938,52339180,990002456,495001128,206,3664768182,3480388627,178675377,184379155,4296910179,6676582477]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r69,lpc55d6856b3r167,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r159,lpc55d6856b3r160,lpc55d6856b3r161,lpc55d6856b3r88,lpc55d6856b3r129,lpc55d6856b3r74,lpc55d6856b3r58,lpc55d6856b3r130],[1,2304739433,2869770343,6320632668,7169636453,1106274938,6572791985,2260124323,495001128,206,1404643859,3480388627,178675377,184379155,7158061748,7319522252,780645736,756697028,52339180]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r151,lpc55d6856b3r163,lpc55d6856b3r159,lpc55d6856b3r160,lpc55d6856b3r161,lpc55d6856b3r91,lpc55d6856b3r93,lpc55d6856b3r168],[3,6914218299,2906107145,18076468174,3432441185,3318824814,157017540,2970007368,1485003384,618,3958766225,-2358860408,10441165881,536026131,553137465,19841445138,12890730537,13353164954]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r169,lpc55d6856b3r170,lpc55d6856b3r171,lpc55d6856b3r154,lpc55d6856b3r73,lpc55d6856b3r148],[9,20742654897,1387373593,112027871955,75461783966,10935082889,9956474442,471052620,8910022104,6950715801,4455010152,2317813461,36169579147,26795822594,48554207389,-33746538395,11947645658,1608078393,1659412395]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r169,lpc55d6856b3r171,lpc55d6856b3r172,lpc55d6856b3r173],[10,23047394330,1786753770,17333823166,40687131172,37371944680,6362741322,11062749380,523391800,7503709631,2396314929,12725490644,4950011280,9366005842,18608773546,13980839264,-26706329908,2485337978,1843791550]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r15,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r169,lpc55d6856b3r171,lpc55d6856b3r174,lpc55d6856b3r73,lpc55d6856b3r175],[15,34571091495,18497025118,7503709631,68534406389,48554207389,2040402352,16594124070,785087700,14850036840,11584526335,7425016920,21298194426,27913160319,28474968527,-40059494862,3728006967,2680130655,2765687325]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r144,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r169,lpc55d6856b3r171,lpc55d6856b3r176,lpc55d6856b3r177,lpc55d6856b3r93,lpc55d6856b3r178],[12,27656873196,2144104524,25568979556,96362543316,86035601436,44846343216,13275299256,628070160,11880029472,5940013536,3950216479,71945253628,43017818718,-87864161934,12285166581,2212549860,51562922148,31009203358]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r169,lpc55d6856b3r159,lpc55d6856b3r176,lpc55d6856b3r177,lpc55d6856b3r179,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r180],[23,53009006959,4109533671,29208460767,54492947538,134861752598,24453130717,25444323574,1203801140,22770056488,11385025944,2793377552,11178678089,-4753930578,4240720565,2793377552,146530990954,98828934117,34435130166]⟩]
private theorem lpc55d6856b3k13:FQ.allOk 18 lpc55d6856b3c13=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c14:List FQ.C:=[⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r15,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r70,lpc55d6856b3r171,lpc55d6856b3r159,lpc55d6856b3r176,lpc55d6856b3r177,lpc55d6856b3r181,lpc55d6856b3r182],[12,27656873196,2144104524,100890277292,63442944420,86942428876,74285877208,11749760228,13275299256,628070160,11880029472,27802863204,5940013536,-25716327652,-9667991780,4565222633,2212549860,31656341188,19727325629]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r141,lpc55d6856b3r169,lpc55d6856b3r171,lpc55d6856b3r176,lpc55d6856b3r177,lpc55d6856b3r183,lpc55d6856b3r184],[16,36875830928,2858806032,18402096460,67644506404,47069628844,17700399008,837426880,553001030,15287038266,12725495444,7920018048,33167499712,33822277202,-46547772646,4612814897,2950066480,1344486235,2120913774]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r15,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r141,lpc55d6856b3r171,lpc55d6856b3r176,lpc55d6856b3r177,lpc55d6856b3r185],[2,4609478866,357350754,4847438914,4847497436,11286331384,11119852932,3219419974,2212549876,104678360,1873161061,106843851,2793377552,990002256,1456964994,-2793377552,72419524,368758310,1415493572]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r186,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r74,lpc55d6856b3r111],[18,41485309794,16990427834,127099634098,129053456154,19912948884,693394206,22409978872,8910020304,5228043432,34665438340,95206882652,23103373078,114399007230,-23256666567,3216156786,3318824790,862149888,942105240]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r151,lpc55d6856b3r171,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r83,lpc55d6856b3r189,lpc55d6856b3r190,lpc55d6856b3r191,lpc55d6856b3r192,lpc55d6856b3r88],[4,9218957732,28678545812,4425099752,8593820358,1980004512,6986972450,15973038320,-302719761,13316114986,-4121364526,714701508,737516620,4633810534,2646778170,5788279600,104678360,9784561131,32153459744]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r191,lpc55d6856b3r91,lpc55d6856b3r93],[2,4609478866,6262932486,9677288822,14339272906,2212549876,1980004912,33993748,956008508,231965848,1479400308,7479049262,9919577870,-2060682263,357350754,368758310,52339180,-12636097038,8593820358]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r151,lpc55d6856b3r171,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r83,lpc55d6856b3r190,lpc55d6856b3r191,lpc55d6856b3r183,lpc55d6856b3r193],[10,23047394330,790724005312,453257427732,71696364530,11062749380,21484550895,4950011280,304397460350,268318631700,571441149670,-108149022625,1786753770,1843791550,11584526335,167856061390,10046257031,66390236780,19569122262]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r83,lpc55d6856b3r190,lpc55d6856b3r194,lpc55d6856b3r195],[6,13828436598,18286664410,20343585386,20594629110,43017818718,6637649628,12890730537,2970006768,251066524,20092514062,21384464810,-4611871389,1072052262,1106274930,6950715801,251066524,314035080,350886056]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r83,lpc55d6856b3r190,lpc55d6856b3r191,lpc55d6856b3r196],[2,4609478866,4350915470,10724080022,10633297330,14339272906,2212549876,4296910179,990002256,1479400308,6523040754,9919577870,-2060682263,357350754,368758310,2316905267,956008508,52339180,231965848]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r144,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r81,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r186,lpc55d6856b3r171,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r83,lpc55d6856b3r197,lpc55d6856b3r198,lpc55d6856b3r88],[4,9218957732,46867431469,4520248646,28678545812,4425099752,8593820358,1980004512,463931696,8525832862,20010466340,19839155740,-4121364526,714701508,737516620,4633810534,12893421653,104678360,68901766517]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r81,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r151,lpc55d6856b3r186,lpc55d6856b3r171,lpc55d6856b3r159,lpc55d6856b3r188,lpc55d6856b3r73,lpc55d6856b3r148,lpc55d6856b3r83,lpc55d6856b3r199,lpc55d6856b3r200],[6,13828436598,5901342474,43633529524,43017818718,6637649628,12890730537,2970006768,1742681144,43139979446,26726263430,62077862184,38133002410,-7752222189,1072052262,1106274930,6950715801,22641110274,314035080]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r155,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r186,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r159,lpc55d6856b3r201,lpc55d6856b3r148],[6,13828436598,1072052262,12229066640,1962582282,38417913004,43017818718,6637649628,314035080,5940014736,4633810534,2970006768,4235716671,6245695738,14417311760,9945756310,24734172330,5239941549,1106274930]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r155,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r186,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r159,lpc55d6856b3r148,lpc55d6856b3r202],[6,13828436598,1072052262,12229066640,1962582282,38417913004,43017818718,6637649628,314035080,5940014736,4633810534,2970006768,9475658220,6245695738,14417311760,9945756310,24734172330,1106274930,5239941549]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r186,lpc55d6856b3r169,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r203,lpc55d6856b3r204,lpc55d6856b3r205],[21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,100044302435,1978731243,27925794504,-38207937644,13439903360,-59642167186,-48399528093,3871962255]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r186,lpc55d6856b3r169,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r206,lpc55d6856b3r205],[21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,48399528093,111286941528,1978731243,27925794504,-38207937644,13439903360,-59642167186,3871962255]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r139,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r186,lpc55d6856b3r169,lpc55d6856b3r171,lpc55d6856b3r187,lpc55d6856b3r207,lpc55d6856b3r208,lpc55d6856b3r205],[21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,219328636807,1978731243,27925794504,-38207937644,13439903360,11242639093,48399528093,3871962255]⟩]
private theorem lpc55d6856b3k14:FQ.allOk 18 lpc55d6856b3c14=true:=by decide +kernel
@[reducible] private noncomputable def lpc55d6856b3c15:List FQ.C:=[⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r144,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r163,lpc55d6856b3r209,lpc55d6856b3r210,lpc55d6856b3r177,lpc55d6856b3r211],[10,23047394330,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,11062749380,523391800,9900024560,14323033930,4950011280,8244607969,18608773546,9941351912,1786753770,4889828707,1843791550,6676582477]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r163,lpc55d6856b3r209,lpc55d6856b3r210,lpc55d6856b3r177,lpc55d6856b3r212],[6,13828436598,18788797458,40436076648,36152936348,6864882370,6637649628,314035080,5940014736,12514124751,462435617,2507571151,462435617,16964613240,32530328054,-4717720816,1072052262,12281112692,1106274930,13353164954]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r144,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r163,lpc55d6856b3r213,lpc55d6856b3r214,lpc55d6856b3r173,lpc55d6856b3r211],[10,23047394330,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,11062749380,523391800,9900024560,14323033930,4950011280,8829116132,18608773546,9941351912,6676582477,1786753770,1843791550,6676582477]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r163,lpc55d6856b3r213,lpc55d6856b3r214,lpc55d6856b3r173,lpc55d6856b3r212],[6,13828436598,18788797458,40436076648,36152936348,6864882370,6637649628,314035080,5940014736,12514124751,462435617,2507571151,462435617,7968102670,32530328054,-4717720816,13353164954,1072052262,1106274930,13353164954]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r144,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r163,lpc55d6856b3r209,lpc55d6856b3r215,lpc55d6856b3r216,lpc55d6856b3r211],[10,23047394330,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,11062749380,523391800,9900024560,14323033930,4950011280,15059074505,18608773546,9941351912,1786753770,4889828707,1843791550,6676582477]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r60,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r141,lpc55d6856b3r163,lpc55d6856b3r209,lpc55d6856b3r215,lpc55d6856b3r216,lpc55d6856b3r212],[6,13828436598,18788797458,40436076648,36152936348,6864882370,6637649628,314035080,5940014736,12514124751,462435617,2507571151,462435617,2358862226,32530328054,-4717720816,1072052262,12281112692,1106274930,13353164954]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r85,lpc55d6856b3r76,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r217,lpc55d6856b3r209,lpc55d6856b3r218,lpc55d6856b3r219,lpc55d6856b3r211],[3,7056823718,11244342866,15886733426,5622175933,3318824814,157017540,2970007368,2337575011,6816882195,6569204244,1485003384,6914218299,9560127522,2020609088,66916203,536026131,9611460906,553137465,1642301061]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r81,lpc55d6856b3r67,lpc55d6856b3r68,lpc55d6856b3r77,lpc55d6856b3r70,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r209,lpc55d6856b3r218,lpc55d6856b3r219,lpc55d6856b3r212,lpc55d6856b3r220],[6,18788797458,40436076648,36152936348,6864882370,6637649628,314035080,5940014736,12514124751,462435617,2507571151,462435617,13828436598,2912000900,-4717720816,1072052262,6084513324,1106274930,13353164954,10068562832]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r85,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r86,lpc55d6856b3r70,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r217,lpc55d6856b3r218,lpc55d6856b3r219,lpc55d6856b3r221,lpc55d6856b3r222,lpc55d6856b3r204],[6,7943203655,18721158038,36152936348,6864882370,6637649628,314035080,5854182505,5940014736,2970006768,4991411298,2970006768,7743926928,-4717720816,15860736105,6084513324,1106274930,1072052262,2212549860,-13828436598]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r80,lpc55d6856b3r158,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r69,lpc55d6856b3r77,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r151,lpc55d6856b3r219,lpc55d6856b3r221,lpc55d6856b3r222,lpc55d6856b3r206,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r162],[2,6971676105,357860259,14339272906,2212549876,104678360,1980004912,4717720816,990002256,4609478866,1218,6864876370,368758310,357350754,737516620,-2028171108,20092512462,3876099542,13127808856]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r85,lpc55d6856b3r77,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r219,lpc55d6856b3r221,lpc55d6856b3r222,lpc55d6856b3r206,lpc55d6856b3r88,lpc55d6856b3r93,lpc55d6856b3r164,lpc55d6856b3r165],[1,7169634953,1500,1106274938,52339180,990002456,6739346108,495001128,2304739433,609,-3074577926,184379155,178675377,368758310,-1014085554,13478688416,4296910179,3432436685,3607879865]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r128,lpc55d6856b3r35,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r219,lpc55d6856b3r221,lpc55d6856b3r222,lpc55d6856b3r206,lpc55d6856b3r93,lpc55d6856b3r166],[1,3131466243,6739349908,6739346108,3799961899,3369674554,1106274938,52339180,990002456,495001128,2304739433,609,3664768182,184379155,178675377,368758310,-1014085554,4296910179,6676582477]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r72,lpc55d6856b3r69,lpc55d6856b3r167,lpc55d6856b3r70,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r219,lpc55d6856b3r221,lpc55d6856b3r222,lpc55d6856b3r206,lpc55d6856b3r88,lpc55d6856b3r129,lpc55d6856b3r74,lpc55d6856b3r58,lpc55d6856b3r130],[1,2869770343,6320632668,7169636453,1106274938,6572791985,2260124323,495001128,2304739433,609,1404643859,184379155,178675377,368758310,-1014085554,7158061748,7319522252,780645736,756697028,52339180]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r89,lpc55d6856b3r77,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r151,lpc55d6856b3r163,lpc55d6856b3r219,lpc55d6856b3r221,lpc55d6856b3r222,lpc55d6856b3r206,lpc55d6856b3r91,lpc55d6856b3r93,lpc55d6856b3r168],[3,2906107145,18076468174,3432441185,3318824814,157017540,2970007368,1485003384,6914218299,1827,3958766225,-2358860408,553137465,536026131,1106274930,-3042256662,19841445138,12890730537,13353164954]⟩,⟨[lpc55d6856b3r138,lpc55d6856b3r128,lpc55d6856b3r62,lpc55d6856b3r63,lpc55d6856b3r64,lpc55d6856b3r72,lpc55d6856b3r66,lpc55d6856b3r85,lpc55d6856b3r81,lpc55d6856b3r68,lpc55d6856b3r86,lpc55d6856b3r70,lpc55d6856b3r150,lpc55d6856b3r140,lpc55d6856b3r163,lpc55d6856b3r217,lpc55d6856b3r219,lpc55d6856b3r221,lpc55d6856b3r222,lpc55d6856b3r208],[6,7943203655,18721158038,36152936348,6864882370,6637649628,314035080,5854182505,5940014736,2970006768,4991411298,2970006768,7743923274,12169030302,-4717720816,15860736105,1106274930,1072052262,2212549860,6084513324]⟩]
private theorem lpc55d6856b3k15:FQ.allOk 19 lpc55d6856b3c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x266gen71br14 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 0 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos uv av uk ay ezr z0x1 z0x3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos un yn ezr z0x0 z0x1 z0x3 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pos ut yn ez z0x0 z0x1 z0x3 d0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 3 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pos re ut ue yn z0x0 z0x1 z0x3 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 4 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av yn ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut av yn erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 7 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un yn ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.cz ut av yn erz z0x0 z0x1 z0x3 d0x0 d0x1 d0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc55d6856b3k9 9 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz ut yn erz z0x0 z0x1 z0x3 d0x0 d0x1 d0x2 d0x3
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 0 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos uv av uk ay hmin ezr z0x1 z0x3 z0x4 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos un yn hmin ezr z0x0 z0x1 z0x3 z0x4 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pos ut yn hmin ez z0x0 z0x1 z0x3 z0x4 d0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 3 ζ h.q.hc h.q.hr h.bi h.pay.pos re ut ue yn hmin z0x0 z0x1 z0x3 z0x4 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 4 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 yn hmin z0x0 z0x1 z0x3 z0x4 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 un av yn hmin ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 ut av yn hmin erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 7 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 un yn hmin ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi ut av yn hmin erz z0x0 z0x1 z0x3 z0x4 d0x0 d0x1 d0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 9 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so ut yn hmin erz z0x0 z0x1 z0x3 z0x4 d0x0 d0x1 d0x2 d0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos um ut ay hmin erz az hz.hw z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz un av yn hmin ezr erz hz.hw z0x0 z0x1 d0x0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz un av yn hmin ezr erz hz.hw z0x0 z0x1 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un uv ay hmin ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut yn ay hmin erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ay hmin ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut yn hmin erz hz.hw z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpc55d6856b3k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpc55d6856b3k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin ezr erz z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin ezr erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin ezr erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin ezr erz z0x0 z0x1 d1x0 d1x3 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpc55d6856b3k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpc55d6856b3k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin ezr erz z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin ezr erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay hmin ezr erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 un ay hmin ezr erz hz.hw z0x0 z0x1 d1x3 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut yn rb hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 un yn rb hmin ezr erz hz.hw z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exact False.elim (FQ.f5 lpc55d6856b3k4 0 h.q.hv.1 ez kwz d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpc55d6856b3k1 0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos yn hmin z0x0 z0x2 d0x0 d1x0 d2x0 d4x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos h.pay.pole.1 yn hmin z0x0 z0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.pay.pos h.pay.pole.1 yn hmin kwz z0x0 z0x2 d0x0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 14 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ay hmin ez z0x0 z0x2 d0x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 15 ζ h.q.hc h.q.hL h.bi h.so h.cz h.pay.pos h.pay.pole.1 ay hmin ez z0x0 z0x2 d0x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k11 14 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ay hmin ez z0x0 z0x2 d0x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k12 0 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ay hmin ez z0x0 z0x2 d0x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k12 1 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ay hmin ez z0x0 z0x2 d0x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lpc55d6856b3k0 1 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k12 2 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz uk ay hmin ez z0x0 z0x2 d0x0 d1x0 d2x0 d2x1 d2x2 d3x1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k12 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn hmin z0x0 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
     ·exact False.elim (FQ.f4 lpc55d6856b3k3 0 d0x0 ve d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn hmin z0x0 z0x2 d0x0 d0x5 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k12 5 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.pay.pos ut uv av uk ay hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc55d6856b3k12 6 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pos ut uv av uk ay hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uk yn hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv av yn ay hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av yn hmin hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 4 ζ h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv av ay cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av ay cm hmin gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv av yn ay hmin hg hk lmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv av yn ay hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv av yn ay hmin hg hk lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 6 ζ h.q.hc h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 uk yn hmin ie g0x0 wax0 wax2 d0x0 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 7 ζ h.q.hc h.bi h.so h.cz h.pay.pos h.pay.pole.1 re yn hmin hk g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 yn hmin hk g0x0 wax0 wax2 d1x0 d2x0
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (FQ.f1 lpc55d6856b3k0 1 d1x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz uk ur ay hmin hk g0x0 wax0 wax2 d0x0 d1x0 d1x1 d1x2 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lpc55d6856b3k1 1 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 10 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 yn hmin ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 6 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re un av yn cm hmin hk rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 7 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv av yn ay cm hmin hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f2 lpc55d6856b3k1 2 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 8 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos re ut av ue ay hmin hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 w (1) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 9 ζ h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 uk yn cm hmin ie y d1x0 d1x1 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 10 ζ h.bi h.so h.cz h.pay.pos h.pay.pole.1 re yn cm hmin hk y d1x0 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 11 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 yn cm hmin hk y d1x0 d1x1 d2x0 d4x0 d5x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (FQ.f1 lpc55d6856b3k0 1 d4x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 12 ζ h.q.he.2 h.q.hv.2 h.bi h.cz uk ur ay cm hmin hk y d1x0 d1x1 d2x0 d3x0 d4x0 d4x1 d4x2 d5x1
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpc55d6856b3k1 1 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 13 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 yn cm hmin ie hk y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpc55d6856b3k15 14 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos re ut av ue ay cm hmin hk rv y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact False.elim (FQ.f9 lpc55d6856b3k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lpc55d6856b3k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ut av yn hmin hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut av yn hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av yn hmin hg la high.eq wax0 wax1 wax3
   ·rcases splitMultiple53 hkpe (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitMultiple53 htri (by decide) (2) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 yn hmin hg la high.eq wax0 wax2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k13 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 yn la g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
      ·exact False.elim (FQ.f10 lpc55d6856b3k8 0 h.q.he.1 h.q.hv.1 h.b0 h.so hmin hg ie high.eq wax0 d0x0 d2x2)
     ·exact False.elim (FQ.f9 lpc55d6856b3k7 2 h.q.hi hmin hg ie high.eq wax0 d0x0 d1x0 d1x1 d1x3)
    ·rcases splitMultiple53 h.hd (by decide) (4) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv ay high.eq g0x0 wax0 wax2 d0x0 d1x0
     ·rcases splitMultiple53 htri (by decide) (5) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut av yn hg la high.eq wax0 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut av yn hg high.eq wax0 wax2 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz uv av ay hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1
    ·rcases splitMultiple53 hgap (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 4 ζ h.q.hc h.bi h.cz ut yn hmin ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 yn ay hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x5
     ·rcases splitMultiple53 hkpe (by decide) (14) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lpc55d6856b3k6 0 h.q.he.2 h.q.ha high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpc55d6856b3k5 0 h.q.he.2 wax0 d1x0 d2x0 d3x0)
       ·rcases step53 p (213) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (5) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d5x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 9 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut yn hmin lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lpc55d6856b3k5 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av yn hmin lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av yn hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 13 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av yn hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 14 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av yn cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpc55d6856b3k14 15 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut av yn hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x266gen71br14

section ProofsLocalPay72PriceProofA6463x265
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpa07d6a71cer0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpa07d6a71cer1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpa07d6a71cer2:FQ.R:=.le (.k 2048) (.v 0)
private noncomputable def lpa07d6a71cer3:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def lpa07d6a71cer4:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def lpa07d6a71cer5:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpa07d6a71cer6:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpa07d6a71cer7:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpa07d6a71cer8:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpa07d6a71cer9:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpa07d6a71cer10:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpa07d6a71cer11:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa07d6a71cer12:FQ.R:=.le (.k 2048) (.v 6)
private noncomputable def lpa07d6a71cer13:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 7)
private noncomputable def lpa07d6a71cer14:FQ.R:=.le (.v 5) (.add (.v 8) (.v 2))
private noncomputable def lpa07d6a71cer15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.v 6)
private noncomputable def lpa07d6a71cer16:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 7)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpa07d6a71cer17:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpa07d6a71cer18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpa07d6a71cer19:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa07d6a71cer20:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lpa07d6a71cer21:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lpa07d6a71cer22:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lpa07d6a71cer23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lpa07d6a71cer24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lpa07d6a71cer25:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (4154545576) (.v 3))) (.mul (18670232468) (.sub (.v 4) (.v 5)))) (.mul (-22824762044) (.v 6))) (.mul (1608989591) (.v 7))) (.mul (1054983481) (.v 8))) (.mul (1359852959) (.v 9))) (.mul (30000000100) (.v 10))) (.mul (1443237485) (.v 11))) (.mul (1838072189) (.v 12))) (.mul (178776621) (.v 13))) (.k 0)
private noncomputable def lpa07d6a71cer26:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpa07d6a71cer27:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpa07d6a71cer28:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpa07d6a71cer29:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpa07d6a71cer30:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpa07d6a71cer31:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpa07d6a71cer32:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpa07d6a71cer33:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpa07d6a71cer34:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpa07d6a71cer35:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpa07d6a71cer36:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpa07d6a71cer37:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpa07d6a71cer38:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lpa07d6a71cer39:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpa07d6a71cer40:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpa07d6a71cer41:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 14))
private noncomputable def lpa07d6a71cer42:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpa07d6a71cer43:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def lpa07d6a71cer44:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lpa07d6a71cer45:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpa07d6a71cer46:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer47:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lpa07d6a71cer48:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lpa07d6a71cer49:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lpa07d6a71cer50:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpa07d6a71cer51:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def lpa07d6a71cer52:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpa07d6a71cer53:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 14))) (.k 1)) (.v 3)
private noncomputable def lpa07d6a71cer54:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 14))) (.mul (2) (.v 15))
private noncomputable def lpa07d6a71cer55:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 14))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer56:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 14))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer57:FQ.R:=.le (.k 2048) (.v 15)
private noncomputable def lpa07d6a71cer58:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def lpa07d6a71cer59:FQ.R:=.le (.mul (-6) (.v 15)) (.v 13)
private noncomputable def lpa07d6a71cer60:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def lpa07d6a71cer61:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpa07d6a71cer62:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpa07d6a71cer63:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpa07d6a71cer64:FQ.R:=.le (.k 2048) (.v 14)
private noncomputable def lpa07d6a71cer65:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 15)) (.v 0))
private noncomputable def lpa07d6a71cer66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.neg (.v 14))
private noncomputable def lpa07d6a71cer67:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lpa07d6a71cer68:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def lpa07d6a71cer69:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def lpa07d6a71cer70:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def lpa07d6a71cer71:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def lpa07d6a71cer72:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (-2) (.v 14))
private noncomputable def lpa07d6a71cer73:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 13)
private noncomputable def lpa07d6a71cer74:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpa07d6a71cer75:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpa07d6a71cer76:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 16)) (.v 0))
private noncomputable def lpa07d6a71cer77:FQ.R:=.le (.sub (.mul (2) (.v 16)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpa07d6a71cer78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.v 14)
private noncomputable def lpa07d6a71cer79:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def lpa07d6a71cer80:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 1026))
private noncomputable def lpa07d6a71cer81:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpa07d6a71cer82:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def lpa07d6a71cer83:FQ.R:=.le (.mul (4) (.add (.k 1026) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer84:FQ.R:=.le (.v 14) (.mul (16) (.k 128))
private noncomputable def lpa07d6a71cer85:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 14)
private noncomputable def lpa07d6a71cer86:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 1034))
private noncomputable def lpa07d6a71cer87:FQ.R:=.le (.mul (4) (.add (.k 1034) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer88:FQ.R:=.le (.v 14) (.mul (16) (.k 129))
private noncomputable def lpa07d6a71cer89:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 14)
private noncomputable def lpa07d6a71cer90:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 1042))
private noncomputable def lpa07d6a71cer91:FQ.R:=.le (.mul (4) (.add (.k 1042) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer92:FQ.R:=.le (.v 14) (.mul (16) (.k 130))
private noncomputable def lpa07d6a71cer93:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 14)
private noncomputable def lpa07d6a71cer94:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 1050))
private noncomputable def lpa07d6a71cer95:FQ.R:=.le (.mul (4) (.add (.k 1050) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer96:FQ.R:=.le (.v 14) (.mul (16) (.k 131))
private noncomputable def lpa07d6a71cer97:FQ.R:=.le (.mul (16) (.add (.k 131) (.k 1))) (.v 14)
private noncomputable def lpa07d6a71cer98:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 1058))
private noncomputable def lpa07d6a71cer99:FQ.R:=.le (.mul (4) (.add (.k 1058) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer100:FQ.R:=.le (.v 14) (.mul (16) (.k 132))
private noncomputable def lpa07d6a71cer101:FQ.R:=.le (.mul (16) (.add (.k 132) (.k 1))) (.v 14)
private noncomputable def lpa07d6a71cer102:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 1066))
private noncomputable def lpa07d6a71cer103:FQ.R:=.le (.mul (4) (.add (.k 1066) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer104:FQ.R:=.le (.v 14) (.mul (16) (.k 133))
private noncomputable def lpa07d6a71cer105:FQ.R:=.le (.mul (16) (.add (.k 133) (.k 1))) (.v 14)
private noncomputable def lpa07d6a71cer106:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 1074))
private noncomputable def lpa07d6a71cer107:FQ.R:=.le (.mul (4) (.add (.k 1074) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpa07d6a71cer108:FQ.R:=.le (.v 14) (.mul (16) (.k 134))
private noncomputable def lpa07d6a71cer109:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def lpa07d6a71cer110:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpa07d6a71cer111:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def lpa07d6a71cer112:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.v 14)
private noncomputable def lpa07d6a71cer113:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def lpa07d6a71cer114:FQ.R:=.le (.mul (16) (.add (.k 134) (.k 1))) (.v 14)
private noncomputable def lpa07d6a71cer115:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 8) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpa07d6a71cer116:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpa07d6a71cer117:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 16)))
private noncomputable def lpa07d6a71cer118:FQ.R:=.le (.v 16) (.add (.v 4) (.v 0))
private noncomputable def lpa07d6a71cer119:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer120:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 16))))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer121:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 15))) (.mul (2) (.v 16))
private noncomputable def lpa07d6a71cer122:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer123:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 16))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer124:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa07d6a71cer125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 16)))))
private noncomputable def lpa07d6a71cer126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 16)))))
private noncomputable def lpa07d6a71cer127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 15))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa07d6a71cer129:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 16))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa07d6a71cer130:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 16))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa07d6a71cer131:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 16))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer132:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 15))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer133:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 8) (.mul (8) (.v 9))) (.mul (4) (.v 5))))
private noncomputable def lpa07d6a71cer134:FQ.R:=.le (.mul (2) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpa07d6a71cer135:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (4154545576) (.v 3))) (.mul (18670232468) (.sub (.v 4) (.v 5)))) (.mul (-22824762044) (.v 6))) (.mul (1608989591) (.v 7))) (.mul (30000005000) (.v 6))) (.mul (1054983481) (.v 8))) (.mul (1359852959) (.v 9))) (.mul (-13968809825) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (1443237485) (.v 12))) (.mul (1838072189) (.v 13))) (.mul (178776621) (.v 14))) (.k 0)
private noncomputable def lpa07d6a71cer136:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def lpa07d6a71cer137:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def lpa07d6a71cer138:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpa07d6a71cer139:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def lpa07d6a71cer140:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lpa07d6a71cer141:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 16))
private noncomputable def lpa07d6a71cer142:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpa07d6a71cer143:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def lpa07d6a71cer144:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 16)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 16))
private noncomputable def lpa07d6a71cer145:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lpa07d6a71cer146:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def lpa07d6a71cer147:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (2) (.v 15))
private noncomputable def lpa07d6a71cer148:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa07d6a71cer149:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def lpa07d6a71cer150:FQ.R:=.le (.mul (3) (.v 16)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpa07d6a71cer151:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpa07d6a71cer152:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def lpa07d6a71cer153:FQ.R:=.le (.mul (4) (.v 15)) (.v 12)
private noncomputable def lpa07d6a71cer154:FQ.R:=.le (.mul (3) (.v 15)) (.v 13)
private noncomputable def lpa07d6a71cer155:FQ.R:=.le (.mul (15) (.v 15)) (.v 14)
private noncomputable def lpa07d6a71cer156:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpa07d6a71cer157:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpa07d6a71cer158:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 17))
private noncomputable def lpa07d6a71cer159:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.k 0)
private noncomputable def lpa07d6a71cer160:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))))) (.v 14)
private noncomputable def lpa07d6a71cer161:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 16)) (.add (.v 17) (.v 4))
private noncomputable def lpa07d6a71cer162:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.v 15)
private noncomputable def lpa07d6a71cer163:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 8)
private noncomputable def lpa07d6a71cer164:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lpa07d6a71cer165:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 7)
private noncomputable def lpa07d6a71cer166:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def lpa07d6a71cer167:FQ.R:=.le (.mul (3) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpa07d6a71cer168:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 15))
private noncomputable def lpa07d6a71cer169:FQ.R:=.le (.k 2048) (.v 16)
private noncomputable def lpa07d6a71cer170:FQ.R:=.le (.v 16) (.v 10)
private noncomputable def lpa07d6a71cer171:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def lpa07d6a71cer172:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 12)
private noncomputable def lpa07d6a71cer173:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 13)
private noncomputable def lpa07d6a71cer174:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def lpa07d6a71cer175:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def lpa07d6a71cer176:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lpa07d6a71cer177:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def lpa07d6a71cer178:FQ.R:=.le (.mul (2) (.v 16)) (.v 12)
private noncomputable def lpa07d6a71cer179:FQ.R:=.le (.mul (0) (.v 16)) (.v 14)
private noncomputable def lpa07d6a71cer180:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def lpa07d6a71cer181:FQ.R:=.le (.mul (7) (.v 16)) (.v 14)
private noncomputable def lpa07d6a71cer182:FQ.R:=.le (.sub (.v 10) (.v 16)) (.v 7)
private noncomputable def lpa07d6a71cer183:FQ.R:=.le (.mul (2) (.v 16)) (.v 10)
private noncomputable def lpa07d6a71cer184:FQ.R:=.le (.add (.mul (-4) (.v 16)) (.mul (2) (.v 17))) (.v 14)
private noncomputable def lpa07d6a71cer185:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 10)) (.v 16))
private noncomputable def lpa07d6a71cer186:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 15))) (.v 13)
private noncomputable def lpa07d6a71cer187:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def lpa07d6a71cer188:FQ.R:=.le (.add (.mul (-4) (.v 15)) (.mul (2) (.v 17))) (.v 14)
private noncomputable def lpa07d6a71cer189:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def lpa07d6a71cer190:FQ.R:=.le (.mul (4) (.v 10)) (.v 17)
private noncomputable def lpa07d6a71cer191:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def lpa07d6a71cer192:FQ.R:=.eq (.v 10) (.mul (3) (.v 15))
private noncomputable def lpa07d6a71cer193:FQ.R:=.le (.mul (4) (.v 16)) (.v 10)
private noncomputable def lpa07d6a71cer194:FQ.R:=.le (.mul (4) (.v 16)) (.v 7)
private noncomputable def lpa07d6a71cer195:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 16)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lpa07d6a71cer196:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def lpa07d6a71cer197:FQ.R:=.eq (.v 16) (.sub (.add (.mul (2) (.v 10)) (.v 17)) (.v 4))
private noncomputable def lpa07d6a71cer198:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 17)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpa07d6a71cer199:FQ.R:=.eq (.v 17) (.sub (.add (.mul (2) (.v 10)) (.v 16)) (.v 4))
private noncomputable def lpa07d6a71cer200:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (3) (.v 15))
private noncomputable def lpa07d6a71cer201:FQ.R:=.le (.mul (0) (.v 15)) (.v 14)
private noncomputable def lpa07d6a71cer202:FQ.R:=.le (.k 2048) (.v 17)
private noncomputable def lpa07d6a71cer203:FQ.R:=.le (.v 17) (.v 10)
private noncomputable def lpa07d6a71cer204:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 16)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpa07d6a71cer205:FQ.R:=.eq (.v 16) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lpa07d6a71cer206:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (4) (.v 17))
private noncomputable def lpa07d6a71cer207:FQ.R:=.le (.neg (.v 17)) (.v 13)
private noncomputable def lpa07d6a71cer208:FQ.R:=.le (.mul (3) (.v 17)) (.v 14)
private noncomputable def lpa07d6a71cer209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (5) (.v 15))
private noncomputable def lpa07d6a71cer210:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def lpa07d6a71cer211:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lpa07d6a71cer212:FQ.R:=.le (.v 16) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa07d6a71cer213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (6) (.v 15))
private noncomputable def lpa07d6a71cer214:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 17)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def lpa07d6a71cer215:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (6) (.v 15))
private noncomputable def lpa07d6a71cer216:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.v 6)) (.v 16))
private noncomputable def lpa07d6a71cer217:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpa07d6a71cer218:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer219:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpa07d6a71cer220:FQ.R:=.le (.mul (5) (.v 17)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpa07d6a71cer221:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa07d6a71cer222:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def lpa07d6a71cer223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpa07d6a71cer224:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 8)
private noncomputable def lpa07d6a71cer225:FQ.R:=.le (.mul (7) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpa07d6a71cer226:FQ.R:=.le (.mul (8) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpa07d6a71cer227:FQ.R:=.eq (.v 10) (.mul (2) (.v 15))
private noncomputable def lpa07d6a71cer228:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def lpa07d6a71cer229:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (9) (.v 15))
private noncomputable def lpa07d6a71cer230:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (10) (.v 15))
private noncomputable def lpa07d6a71cer231:FQ.R:=.le (.mul (11) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpa07d6a71cer232:FQ.R:=.le (.v 17) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa07d6a71cer233:FQ.R:=.le (.mul (4) (.v 15)) (.v 10)
private noncomputable def lpa07d6a71cer234:FQ.R:=.le (.mul (4) (.v 15)) (.v 7)
private noncomputable def lpa07d6a71cer235:FQ.R:=.le (.sub (.v 18) (.v 17)) (.v 12)
private noncomputable def lpa07d6a71cer236:FQ.R:=.le (.v 18) (.v 17)
private noncomputable def lpa07d6a71cer237:FQ.R:=.le (.mul (-2) (.v 17)) (.v 14)
private noncomputable def lpa07d6a71cer238:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 16)) (.v 4))) (.v 18)
private noncomputable def lpa07d6a71cer239:FQ.R:=.le (.sub (.v 18) (.mul (2) (.v 17))) (.v 13)
private noncomputable def lpa07d6a71cer240:FQ.R:=.le (.v 18) (.mul (2) (.v 17))
private noncomputable def lpa07d6a71cer241:FQ.R:=.le (.mul (2) (.v 17)) (.v 12)
private noncomputable def lpa07d6a71cer242:FQ.R:=.le (.mul (0) (.v 17)) (.v 14)
private noncomputable def lpa07d6a71cer243:FQ.R:=.le (.v 18) (.mul (3) (.v 17))
private noncomputable def lpa07d6a71cer244:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def lpa07d6a71cer245:FQ.R:=.le (.mul (7) (.v 17)) (.v 14)
private noncomputable def lpa07d6a71cer246:FQ.R:=.le (.sub (.v 10) (.v 17)) (.v 7)
private noncomputable def lpa07d6a71cer247:FQ.R:=.le (.mul (2) (.v 17)) (.v 10)
private noncomputable def lpa07d6a71cer248:FQ.R:=.le (.add (.mul (-4) (.v 17)) (.mul (2) (.v 18))) (.v 14)
@[reducible] private noncomputable def lpa07d6a71cec0:List FQ.C:=[⟨[lpa07d6a71cer0,lpa07d6a71cer1],[1,1]⟩,⟨[lpa07d6a71cer1,lpa07d6a71cer0],[1,1]⟩]
private theorem lpa07d6a71cek0:FQ.allOk 1 lpa07d6a71cec0=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec1:List FQ.C:=[⟨[lpa07d6a71cer2,lpa07d6a71cer3,lpa07d6a71cer4],[1,1,1]⟩]
private theorem lpa07d6a71cek1:FQ.allOk 2 lpa07d6a71cec1=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec2:List FQ.C:=[⟨[lpa07d6a71cer5,lpa07d6a71cer6],[1,1]⟩]
private theorem lpa07d6a71cek2:FQ.allOk 3 lpa07d6a71cec2=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec3:List FQ.C:=[⟨[lpa07d6a71cer7,lpa07d6a71cer8,lpa07d6a71cer9,lpa07d6a71cer10,lpa07d6a71cer11,lpa07d6a71cer12,lpa07d6a71cer13,lpa07d6a71cer14,lpa07d6a71cer15,lpa07d6a71cer16],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[lpa07d6a71cer7,lpa07d6a71cer17,lpa07d6a71cer18,lpa07d6a71cer10,lpa07d6a71cer19,lpa07d6a71cer12,lpa07d6a71cer20,lpa07d6a71cer21,lpa07d6a71cer22,lpa07d6a71cer23],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lpa07d6a71cer7,lpa07d6a71cer17,lpa07d6a71cer18,lpa07d6a71cer10,lpa07d6a71cer19,lpa07d6a71cer12,lpa07d6a71cer20,lpa07d6a71cer21,lpa07d6a71cer22,lpa07d6a71cer24],[14,6,1,2,2,1,2,5,-1,1]⟩]
private theorem lpa07d6a71cek3:FQ.allOk 9 lpa07d6a71cec3=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec4:List FQ.C:=[⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer32,lpa07d6a71cer33,lpa07d6a71cer34,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer38,lpa07d6a71cer39],[1,1608989591,3670236968,30000000000,30000000100,1054983481,1359852959,11329758532,14999995500,3000,1443237485,1838072189,178776621,4154542576,7824766544]⟩]
private theorem lpa07d6a71cek4:FQ.allOk 14 lpa07d6a71cec4=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec5:List FQ.C:=[⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer41,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer42,lpa07d6a71cer33,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer44,lpa07d6a71cer45],[3,4826968773,55257759416,39000,85845454424,4154545576,90000000300,3164950443,8309043152,60165242980,-4154545576,4329712455,5514216567,536329863,36239453155,32159894278]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer41,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer32,lpa07d6a71cer42,lpa07d6a71cer33,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer46],[3,4826968773,55257759416,39000,85845454424,4154545576,90000000300,3164950443,72478906310,8309043152,60165242980,-4154545576,4329712455,5514216567,536329863,4079558877]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer41,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer47,lpa07d6a71cer42,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer48,lpa07d6a71cer49],[1,1608989591,150000000000,37175234956,48670232468,30000000000,30000000100,1054983481,9335116234,22824762044,-30000000000,1443237485,1838072189,178776621,7975263275,85845454424]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer7,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer50,lpa07d6a71cer47,lpa07d6a71cer42,lpa07d6a71cer51,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer48,lpa07d6a71cer52],[1,1608989591,17536363272,30000000000,30000000100,1054983481,18670232468,9335116234,21690905848,4154545576,-4154545576,1443237485,1838072189,178776621,7975263275,21690921848]⟩]
private theorem lpa07d6a71cek5:FQ.allOk 15 lpa07d6a71cec5=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec6:List FQ.C:=[⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer7,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer47,lpa07d6a71cer42,lpa07d6a71cer33,lpa07d6a71cer51,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer48,lpa07d6a71cer53,lpa07d6a71cer54],[1,1608989591,11494984512,30000000000,30000000100,1054983481,6314426854,15649527088,3020689380,4154545576,27144540600,1443237485,1838072189,178776621,4954573895,31299086176,15649543088]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer28,lpa07d6a71cer41,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer47,lpa07d6a71cer42,lpa07d6a71cer51,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer48,lpa07d6a71cer53,lpa07d6a71cer54,lpa07d6a71cer55],[7,11262927137,207854053920,2145946080,210000000700,4851700423,65345813638,105464554216,47975820232,240885219840,10102662395,12866505323,1251436347,55826842925,316338825592,107505733916,1266591972]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer18,lpa07d6a71cer28,lpa07d6a71cer41,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer47,lpa07d6a71cer42,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer37,lpa07d6a71cer48,lpa07d6a71cer53,lpa07d6a71cer54,lpa07d6a71cer56],[201,323406907791,1776978127512,5149993406608,880006593392,6030000020100,91721271721,1876358363034,4286951150944,9588744125128,290090734485,369452509989,35934100821,1603027918275,11070402758320,3429419239860,60165203980]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer41,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer50,lpa07d6a71cer32,lpa07d6a71cer57,lpa07d6a71cer42,lpa07d6a71cer33,lpa07d6a71cer43,lpa07d6a71cer35,lpa07d6a71cer36,lpa07d6a71cer58,lpa07d6a71cer59],[3,4826968773,39000,85845454424,4154545576,3164950443,4079558877,27628879708,9062029140,86782021122,8309043152,32536363272,-4154545576,4329712455,5514216567,90000000300,536329863]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer63,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer65,lpa07d6a71cer66,lpa07d6a71cer67,lpa07d6a71cer68],[1,1608989591,1443237485,13000,30000000000,30000000100,1054983481,4620759018,1359852959,7175221956,4154545576,671141959,22824762044,18670232468,4667558117,1838072189,178776621]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer63,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer65,lpa07d6a71cer66,lpa07d6a71cer70,lpa07d6a71cer71],[1,1608989591,1443237485,1838072189,13000,30000000000,1054983481,4620759018,1359852959,7175221956,4154545576,28475516628,22824762044,18670232468,4667558117,30000000100,178776621]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer63,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer65,lpa07d6a71cer72,lpa07d6a71cer73],[1,1608989591,1443237485,1838072189,13000,30000000000,30000000100,1054983481,4620759018,1359852959,7175221956,4154545576,3143074645,22824762044,18670232468,4667558117,178776621]⟩]
private theorem lpa07d6a71cek6:FQ.allOk 16 lpa07d6a71cec6=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec7:List FQ.C:=[⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer64,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer79,lpa07d6a71cer80],[1,1608989591,1443237485,1838072189,47474272645,119262817644,16814344348,30000000000,30000000100,2400235728,5753982857,3319926202,61704191082,2874681677,-11588471204,178776621,1054983481,2860080965]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer83,lpa07d6a71cer84],[1,1608989591,1443237485,1838072189,3019832060,69098056505,49518832259,6475035269,1054983481,30000000000,30000000100,1054983481,7975263275,16814347348,-3148603356,178776621,1359852959,2685884991]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer79,lpa07d6a71cer85,lpa07d6a71cer86],[1,1608989591,1443237485,1838072189,47474272645,119262817644,16814344348,30000000000,30000000100,2400235728,3319926202,61704191082,2874681677,-11588471204,178776621,1054983481,5753982857,2860080965]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer87,lpa07d6a71cer88],[1,1608989591,1443237485,1838072189,3019832060,69098056505,49518832259,6475035269,1054983481,30000000000,30000000100,1054983481,7975263275,16814347348,-3148603356,178776621,1359852959,2685884991]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer79,lpa07d6a71cer89,lpa07d6a71cer90],[1,1608989591,1443237485,1838072189,47474272645,119262817644,16814344348,30000000000,30000000100,2400235728,3319926202,61704191082,2874681677,-11588471204,178776621,1054983481,5753982857,2860080965]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer91,lpa07d6a71cer92],[1,1608989591,1443237485,1838072189,3019832060,69098056505,49518832259,6475035269,1054983481,30000000000,30000000100,1054983481,7975263275,16814347348,-3148603356,178776621,1359852959,2685884991]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer79,lpa07d6a71cer93,lpa07d6a71cer94],[1,1608989591,1443237485,1838072189,47474272645,119262817644,16814344348,30000000000,30000000100,2400235728,3319926202,61704191082,2874681677,-11588471204,178776621,1054983481,5753982857,2860080965]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer95,lpa07d6a71cer96],[1,1608989591,1443237485,1838072189,3019832060,69098056505,49518832259,6475035269,1054983481,30000000000,30000000100,1054983481,7975263275,16814347348,-3148603356,178776621,1359852959,2685884991]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer79,lpa07d6a71cer97,lpa07d6a71cer98],[1,1608989591,1443237485,1838072189,47474272645,119262817644,16814344348,30000000000,30000000100,2400235728,3319926202,61704191082,2874681677,-11588471204,178776621,1054983481,5753982857,2860080965]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer99,lpa07d6a71cer100],[1,1608989591,1443237485,1838072189,3019832060,69098056505,49518832259,6475035269,1054983481,30000000000,30000000100,1054983481,7975263275,16814347348,-3148603356,178776621,1359852959,2685884991]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer79,lpa07d6a71cer101,lpa07d6a71cer102],[1,1608989591,1443237485,1838072189,47474272645,119262817644,16814344348,30000000000,30000000100,2400235728,3319926202,61704191082,2874681677,-11588471204,178776621,1054983481,5753982857,2860080965]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer103,lpa07d6a71cer104],[1,1608989591,1443237485,1838072189,3019832060,69098056505,49518832259,6475035269,1054983481,30000000000,30000000100,1054983481,7975263275,16814347348,-3148603356,178776621,1359852959,2685884991]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer79,lpa07d6a71cer105,lpa07d6a71cer106],[1,1608989591,1443237485,1838072189,47474272645,119262817644,16814344348,30000000000,30000000100,2400235728,3319926202,61704191082,2874681677,-11588471204,178776621,1054983481,5753982857,2860080965]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer107,lpa07d6a71cer108],[1,1608989591,1443237485,1838072189,3019832060,69098056505,49518832259,6475035269,1054983481,30000000000,30000000100,1054983481,7975263275,16814347348,-3148603356,178776621,1359852959,2685884991]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer109,lpa07d6a71cer110,lpa07d6a71cer33,lpa07d6a71cer111,lpa07d6a71cer112,lpa07d6a71cer68,lpa07d6a71cer113,lpa07d6a71cer114],[4,6435958364,5772949940,7352288756,66942810509,342744270917,155919887307,19991365331,120000000000,120000000400,2860080965,9659345760,16052181501,132530331424,-23473237096,715106484,1359852959,135283708]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer75,lpa07d6a71cer64,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer77,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer115,lpa07d6a71cer79],[12,19307875092,17318849820,22056866268,197880746290,1062203367243,536401605081,360000000000,360000001200,11642342946,11846174984,74160086004,362919605604,51656665914,-81860035148,2145319452,2860080965,4079558877]⟩]
private theorem lpa07d6a71cek7:FQ.allOk 17 lpa07d6a71cec7=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec8:List FQ.C:=[⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer31,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer33,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer115,lpa07d6a71cer117],[3,4826968773,4329712455,5514216567,116773743054,119213172353,90000000000,90000000300,59937893373,435403149,3644155728,15102940348,38838175753,24361192974,-32606405389,536329863,1054983481,75762645588]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer118,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer115,lpa07d6a71cer48,lpa07d6a71cer119],[10,16089895910,14432374850,18380721890,64429903860,241736286065,300000000000,300000001000,28454802530,93351162340,741592600,203897564375,333746128540,-59086476070,1787766210,809812384,79752632750,4060198829]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer115,lpa07d6a71cer48,lpa07d6a71cer120],[15,24134843865,21648562275,27571082835,87714633570,232240334600,248077040850,450000000000,450000001500,173418390885,140026743510,1856574085,305474253970,-89373899290,2681649315,1065881539,119628949125,6313553799]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer111,lpa07d6a71cer112,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer121,lpa07d6a71cer122],[2,3217979182,2886474970,3676144378,104185092948,83851884683,416043101,60000000000,60000000200,18670232468,958130904,416011101,39958595582,-12627107598,357553242,15950526550,15824752215,1054983481]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer123,lpa07d6a71cer124],[10,16089895910,14432374850,18380721890,193110184830,452536888460,409192293160,300000000000,300000001000,137779474370,93351162340,4790654520,212274270940,-63135537990,1787766210,79752632750,1214718576,4060198829]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer125,lpa07d6a71cer126],[20,32179791820,28864749700,36761443780,95635213980,555634957400,309451757020,600000000000,600000002000,252542151960,186702324680,9581309040,140000196580,-126271075980,3575532420,159505265500,7352190193,3197644617]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer111,lpa07d6a71cer112,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer127,lpa07d6a71cer128],[22,35397771002,31751224670,40437588158,343568426619,1051087509138,895297349194,178648748476,660000000000,660000002200,205372557148,10539439944,407895046972,-138898183578,3933085662,175455792050,3164950443,8439867848]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer129],[12,19307875092,17318849820,22056866268,113552116304,498512539968,505607374704,97444771896,360000000000,360000001200,42199339240,112021394808,5748785424,176452564632,-75762645588,2145319452,95703159300,1054983481]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer130],[24,38615750184,34637699640,44113732536,311502911088,1165822436896,1011214749408,194889543792,720000000000,720000002400,42199339240,224042789616,11497570848,437303807744,-151525291176,4290638904,191406318600,1054983481]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer116,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer131,lpa07d6a71cer124],[10,16089895910,14432374850,18380721890,217404556350,513272817260,421339478920,300000000000,300000001000,125632288610,93351162340,4790654520,236568642460,-63135537990,1787766210,79752632750,1214718576,4060198829]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer47,lpa07d6a71cer64,lpa07d6a71cer111,lpa07d6a71cer112,lpa07d6a71cer68,lpa07d6a71cer48,lpa07d6a71cer132,lpa07d6a71cer128],[20,32179791820,28864749700,36761443780,328159685505,1041850929480,842678957840,162407953160,600000000000,600000002000,186702324680,9581309040,399585955820,-126271075980,3575532420,159505265500,3164950443,7384884367]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer82,lpa07d6a71cer133,lpa07d6a71cer64,lpa07d6a71cer42,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer78,lpa07d6a71cer70,lpa07d6a71cer71],[24,38615750184,34637699640,44113732536,1447227799039,1922164830166,49332315654,21240044667,720000000000,21240044667,1359852959,652396896644,1305399328690,232201907370,436180807368,-81005892380,720000002400,4290638904]⟩,⟨[lpa07d6a71cer25,lpa07d6a71cer26,lpa07d6a71cer60,lpa07d6a71cer69,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer27,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer29,lpa07d6a71cer82,lpa07d6a71cer133,lpa07d6a71cer64,lpa07d6a71cer33,lpa07d6a71cer76,lpa07d6a71cer134,lpa07d6a71cer71],[24,38615750184,34637699640,44113732536,141828470349,1922164830166,1305399328690,49332315654,21240044667,720000000000,720000002400,21240044667,1359852959,13402786624,232201907370,436180807368,81005892380,4290638904]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer63,lpa07d6a71cer57,lpa07d6a71cer58,lpa07d6a71cer138,lpa07d6a71cer139,lpa07d6a71cer140],[1,1608989591,1443237485,1838072189,15649532088,30000000000,30000000100,1054983481,4620759018,1359852959,7175221956,4154545576,17179613522,23371655111,7175242956,178776621,18670232468]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer141,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer57,lpa07d6a71cer58,lpa07d6a71cer138,lpa07d6a71cer142,lpa07d6a71cer143,lpa07d6a71cer140],[3,4826968773,4329712455,5514216567,46948596264,85845454424,4154545576,90000000300,3164950443,42944096086,4079558877,4907483564,59847931718,78424056485,21525728868,1038636394,536329863,60165242980]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer137,lpa07d6a71cer7,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer144,lpa07d6a71cer145,lpa07d6a71cer146,lpa07d6a71cer147,lpa07d6a71cer36,lpa07d6a71cer143],[1,1608989591,1838072189,10838032205,28961363606,30000000100,1054983481,4059013513,1359852959,11891513037,2029891327,13953938387,1038636394,13968809825,5740059037,-519318197,1443237485,178776621]⟩]
private theorem lpa07d6a71cek8:FQ.allOk 17 lpa07d6a71cec8=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec9:List FQ.C:=[⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer50,lpa07d6a71cer47,lpa07d6a71cer148,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer149,lpa07d6a71cer150,lpa07d6a71cer151,lpa07d6a71cer152,lpa07d6a71cer153,lpa07d6a71cer154,lpa07d6a71cer155],[3,4826968773,90000000000,90000000300,3164950443,1919712599,16783401284,2159846278,25845502424,17991,38309130152,-12463636728,4154545576,17536339272,41906429475,4329712455,5514216567,536329863]⟩]
private theorem lpa07d6a71cek9:FQ.allOk 17 lpa07d6a71cec9=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec10:List FQ.C:=[⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer156,lpa07d6a71cer18,lpa07d6a71cer157,lpa07d6a71cer28,lpa07d6a71cer158,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer110,lpa07d6a71cer57,lpa07d6a71cer58,lpa07d6a71cer138,lpa07d6a71cer159,lpa07d6a71cer160,lpa07d6a71cer161],[3,4826968773,4329712455,5514216567,10849450476,25795797500,17428913320,73812405828,16187594172,90000000300,3164950443,4079558877,18670232468,11715737334,30291862101,32375179344,4977887904,536329863,36099145788]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer156,lpa07d6a71cer18,lpa07d6a71cer157,lpa07d6a71cer28,lpa07d6a71cer158,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer110,lpa07d6a71cer57,lpa07d6a71cer58,lpa07d6a71cer138,lpa07d6a71cer162,lpa07d6a71cer143,lpa07d6a71cer161],[3,4826968773,4329712455,5514216567,10849450476,25795797500,17428913320,73812405828,16187594172,90000000300,3164950443,4079558877,18670232468,6737849430,30291862101,32375179344,4977887904,536329863,36099145788]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer156,lpa07d6a71cer18,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer163,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer164,lpa07d6a71cer165,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer145,lpa07d6a71cer146,lpa07d6a71cer166,lpa07d6a71cer167,lpa07d6a71cer143],[1,1443237485,1838072189,22383780164,3759471392,30000000000,30000000100,1054983481,12785576107,1359852959,1054983481,1608989591,3735257198,32704484911,12359820234,2090478310,16814347348,3148603356,178776621]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer156,lpa07d6a71cer28,lpa07d6a71cer168,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer169,lpa07d6a71cer170,lpa07d6a71cer138,lpa07d6a71cer171,lpa07d6a71cer172,lpa07d6a71cer173,lpa07d6a71cer174,lpa07d6a71cer175,lpa07d6a71cer176],[3,4826968773,46948596264,85845454424,4154545576,90000000300,3164950443,42944096086,4079558877,4907483564,41754558702,78424056485,68474325132,-4154545576,4329712455,5514216567,20238692468,536329863,30082621490]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer168,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer169,lpa07d6a71cer170,lpa07d6a71cer138,lpa07d6a71cer171,lpa07d6a71cer173,lpa07d6a71cer177,lpa07d6a71cer178,lpa07d6a71cer179,lpa07d6a71cer176],[3,4826968773,46948596264,85845454424,4154545576,90000000300,3164950443,42944096086,4079558877,4907483564,26918238415,78424056485,21525728868,-4154545576,5514216567,24568404923,4329712455,536329863,30082621490]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer156,lpa07d6a71cer28,lpa07d6a71cer168,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer169,lpa07d6a71cer170,lpa07d6a71cer138,lpa07d6a71cer171,lpa07d6a71cer172,lpa07d6a71cer173,lpa07d6a71cer180,lpa07d6a71cer181,lpa07d6a71cer176],[3,4826968773,46948596264,85845454424,4154545576,90000000300,3164950443,42944096086,4079558877,4907483564,6104142533,78424056485,68474325132,-4154545576,4329712455,5514216567,20238692468,536329863,30082621490]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer168,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer61,lpa07d6a71cer47,lpa07d6a71cer62,lpa07d6a71cer182,lpa07d6a71cer169,lpa07d6a71cer138,lpa07d6a71cer171,lpa07d6a71cer172,lpa07d6a71cer173,lpa07d6a71cer183,lpa07d6a71cer184,lpa07d6a71cer176,lpa07d6a71cer185],[3,46948596264,85845454424,4154545576,90000000300,3164950443,42944096086,4079558877,4907483564,4826968773,10009387508,21525728868,-4154545576,4329712455,5514216567,6586894290,536329863,30082621490,19166032742]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer50,lpa07d6a71cer47,lpa07d6a71cer148,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer149,lpa07d6a71cer150,lpa07d6a71cer151,lpa07d6a71cer186,lpa07d6a71cer187,lpa07d6a71cer188,lpa07d6a71cer176,lpa07d6a71cer189,lpa07d6a71cer190,lpa07d6a71cer191],[6,180000000000,180000000600,6329900886,33566802568,8159117754,47851579650,71988,76618260304,-24927273456,8309091152,35072678544,11028433134,13173788580,1072659726,1919712599,8659424910,11254039987,-9653937546]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer50,lpa07d6a71cer47,lpa07d6a71cer148,lpa07d6a71cer165,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer149,lpa07d6a71cer150,lpa07d6a71cer151,lpa07d6a71cer186,lpa07d6a71cer188,lpa07d6a71cer176,lpa07d6a71cer189,lpa07d6a71cer190,lpa07d6a71cer192],[6,180000000000,180000000600,6329900886,33566802568,8159117754,47851579650,9653937546,3519923022,76618260304,-24927273456,8309091152,35072678544,11028433134,1072659726,1919712599,8659424910,11254039987,-13173788580]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer28,lpa07d6a71cer168,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer50,lpa07d6a71cer47,lpa07d6a71cer148,lpa07d6a71cer169,lpa07d6a71cer138,lpa07d6a71cer171,lpa07d6a71cer151,lpa07d6a71cer173,lpa07d6a71cer184,lpa07d6a71cer176,lpa07d6a71cer189,lpa07d6a71cer190,lpa07d6a71cer193,lpa07d6a71cer194],[18,515072726544,24927273456,540000001800,18989702658,84082225400,24477353262,143554738950,79042947444,213236598608,-24927273456,113527126784,33085299402,3217979178,9913683373,25978274730,29607574385,10559553102,28961812638]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer137,lpa07d6a71cer156,lpa07d6a71cer18,lpa07d6a71cer141,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer47,lpa07d6a71cer164,lpa07d6a71cer57,lpa07d6a71cer58,lpa07d6a71cer138,lpa07d6a71cer195,lpa07d6a71cer196,lpa07d6a71cer197,lpa07d6a71cer147,lpa07d6a71cer36,lpa07d6a71cer143],[9,14480906319,16542649701,133093853484,713193713826,41780711392,270000000900,9494851329,12238676631,47851579650,18269021943,198203159483,311780684392,114109644304,268318932950,-161961223954,68597450302,12989137365,1608989589]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer157,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer110,lpa07d6a71cer57,lpa07d6a71cer58,lpa07d6a71cer138,lpa07d6a71cer198,lpa07d6a71cer199,lpa07d6a71cer200,lpa07d6a71cer201],[3,4826968773,4329712455,5514216567,5338143696,25795797500,1241319148,57624811656,90000000300,3164950443,4079558877,18670232468,52800,30291862101,32375179344,16187594172,-36099145788,4977887904,536329863]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer18,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer141,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer75,lpa07d6a71cer202,lpa07d6a71cer203,lpa07d6a71cer138,lpa07d6a71cer204,lpa07d6a71cer205,lpa07d6a71cer206,lpa07d6a71cer36,lpa07d6a71cer207,lpa07d6a71cer208],[3,4826968773,25795797500,6579462844,62962955352,5338143696,90000000300,3164950443,4079558877,18670232468,6475083507,30291862101,32375179344,10849450476,-36099145788,4977887904,4329712455,5514216567,536329863]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer157,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer110,lpa07d6a71cer57,lpa07d6a71cer58,lpa07d6a71cer138,lpa07d6a71cer198,lpa07d6a71cer199,lpa07d6a71cer209,lpa07d6a71cer37,lpa07d6a71cer210],[3,4826968773,4329712455,5338143696,25795797500,1241319148,57624811656,90000000300,3164950443,4079558877,18670232468,50400,30291862101,32375179344,16187594172,-36099145788,4977887904,5514216567,536329863]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer137,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer163,lpa07d6a71cer164,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer211,lpa07d6a71cer197,lpa07d6a71cer212,lpa07d6a71cer152,lpa07d6a71cer213,lpa07d6a71cer36,lpa07d6a71cer143,lpa07d6a71cer214],[12,19307875092,22056866268,376634119173,256191924577,360000000000,360000001200,8580242895,61082400282,4933331396,243672100346,128591147594,353669079780,43921914492,360599287084,-70419711288,17318849820,2145319452,4079558877]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer137,lpa07d6a71cer156,lpa07d6a71cer40,lpa07d6a71cer157,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer47,lpa07d6a71cer57,lpa07d6a71cer199,lpa07d6a71cer152,lpa07d6a71cer215,lpa07d6a71cer36,lpa07d6a71cer143,lpa07d6a71cer48,lpa07d6a71cer216,lpa07d6a71cer217,lpa07d6a71cer218],[2,3217979182,3676144378,2011482450,54769762734,24146728738,60000000000,60000000200,18670232468,1415881266,18455768232,64849156114,-12627107598,2886474970,357553242,15950526550,26822430894,5230231266,1054983481]⟩]
private theorem lpa07d6a71cek10:FQ.allOk 18 lpa07d6a71cec10=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec11:List FQ.C:=[⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer137,lpa07d6a71cer156,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer47,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer219,lpa07d6a71cer199,lpa07d6a71cer220,lpa07d6a71cer152,lpa07d6a71cer215,lpa07d6a71cer36,lpa07d6a71cer143,lpa07d6a71cer48,lpa07d6a71cer221,lpa07d6a71cer222],[2,3217979182,3676144378,84167223458,60000000000,60000000200,18670232468,1415881266,82155741008,19287854434,47313728492,4858874304,64849156114,-12627107598,2886474970,357553242,15950526550,1056077388,1054983481]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer137,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer47,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer219,lpa07d6a71cer199,lpa07d6a71cer152,lpa07d6a71cer215,lpa07d6a71cer36,lpa07d6a71cer143,lpa07d6a71cer48,lpa07d6a71cer223,lpa07d6a71cer224],[3,4826968773,5514216567,211722256344,50817875435,90000000000,90000000300,28005348702,12673656709,250904371909,78419432347,226721856282,181672412651,-34765413612,4329712455,536329863,23925789825,24361192974,3164950443]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer163,lpa07d6a71cer47,lpa07d6a71cer164,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer211,lpa07d6a71cer197,lpa07d6a71cer212,lpa07d6a71cer152,lpa07d6a71cer225,lpa07d6a71cer143],[3,4826968773,4329712455,5514216567,158411582106,121501768662,90000000000,90000000300,3164950443,4079558877,15950526550,910018626,39840304222,15149624911,32663298626,17779743418,46634527083,9445810068,536329863]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer31,lpa07d6a71cer163,lpa07d6a71cer164,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer211,lpa07d6a71cer197,lpa07d6a71cer212,lpa07d6a71cer152,lpa07d6a71cer143,lpa07d6a71cer226],[3,4826968773,4329712455,5514216567,142093346598,121501768662,90000000000,90000000300,4079558877,3164950443,18670232468,10355828694,42560010140,17869330829,38102710462,12340331582,46634527083,536329863,9445810068]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer157,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer110,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer198,lpa07d6a71cer199,lpa07d6a71cer227,lpa07d6a71cer191,lpa07d6a71cer228,lpa07d6a71cer229],[3,4329712455,5514216567,5338143696,25795797500,1241319148,57624811656,90000000300,3164950443,4079558877,18670232468,7933205571,32375179344,16187594172,-36099145788,-35118830874,-4826968773,536329863,4977887904]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer137,lpa07d6a71cer74,lpa07d6a71cer18,lpa07d6a71cer157,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer110,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer198,lpa07d6a71cer199,lpa07d6a71cer227,lpa07d6a71cer191,lpa07d6a71cer228,lpa07d6a71cer230,lpa07d6a71cer36],[3,5514216567,5338143696,25795797500,1241319148,57624811656,90000000300,3164950443,4079558877,18670232468,7285030122,32375179344,16187594172,-36099145788,-35118830874,-4826968773,536329863,4977887904,4329712455]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer163,lpa07d6a71cer47,lpa07d6a71cer164,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer211,lpa07d6a71cer197,lpa07d6a71cer212,lpa07d6a71cer227,lpa07d6a71cer191,lpa07d6a71cer228,lpa07d6a71cer231],[3,4329712455,5514216567,158411582106,121501768662,90000000000,90000000300,3164950443,4079558877,15950526550,2785329087,39840304222,15149624911,32663298626,17779743418,41807558310,-4826968773,536329863,9445810068]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer47,lpa07d6a71cer110,lpa07d6a71cer165,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer198,lpa07d6a71cer199,lpa07d6a71cer232,lpa07d6a71cer192,lpa07d6a71cer228],[1,1443237485,1838072189,15649556088,433013392,25845454424,30000000100,1054983481,321216565,1038636394,5530986560,1608989591,1126617448,9252515744,2077272788,-7608259348,5530986560,-2856698462,178776621]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer136,lpa07d6a71cer137,lpa07d6a71cer40,lpa07d6a71cer28,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer32,lpa07d6a71cer110,lpa07d6a71cer57,lpa07d6a71cer138,lpa07d6a71cer219,lpa07d6a71cer198,lpa07d6a71cer199,lpa07d6a71cer232,lpa07d6a71cer233,lpa07d6a71cer234,lpa07d6a71cer228],[1,1443237485,1838072189,433013392,25845454424,30000000100,1054983481,1359852959,5747505256,8139245908,5592305501,11860775092,2608259348,2077272788,-2391740652,314467864,1247708871,1608989591,178776621]⟩]
private theorem lpa07d6a71cek11:FQ.allOk 18 lpa07d6a71cec11=true:=by decide +kernel
@[reducible] private noncomputable def lpa07d6a71cec12:List FQ.C:=[⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer156,lpa07d6a71cer18,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer141,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer75,lpa07d6a71cer202,lpa07d6a71cer203,lpa07d6a71cer138,lpa07d6a71cer149,lpa07d6a71cer207,lpa07d6a71cer235,lpa07d6a71cer236,lpa07d6a71cer237,lpa07d6a71cer238],[3,4826968773,10849450476,25795797500,17428913320,73812405828,16187594172,90000000300,3164950443,4079558877,18670232468,14680199361,30291862101,32375179344,19911551616,5514216567,4329712455,4695073992,536329863,9024786447]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer18,lpa07d6a71cer40,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer141,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer75,lpa07d6a71cer202,lpa07d6a71cer203,lpa07d6a71cer138,lpa07d6a71cer149,lpa07d6a71cer239,lpa07d6a71cer240,lpa07d6a71cer241,lpa07d6a71cer242,lpa07d6a71cer238],[3,4826968773,25795797500,10849450476,17428913320,73812405828,16187594172,90000000300,3164950443,4079558877,18670232468,20901714117,30291862101,21525728868,19911551616,5514216567,3510569880,4329712455,536329863,9024786447]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer26,lpa07d6a71cer156,lpa07d6a71cer18,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer141,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer75,lpa07d6a71cer202,lpa07d6a71cer203,lpa07d6a71cer138,lpa07d6a71cer149,lpa07d6a71cer243,lpa07d6a71cer241,lpa07d6a71cer244,lpa07d6a71cer245,lpa07d6a71cer238],[3,4826968773,10849450476,25795797500,17428913320,73812405828,16187594172,90000000300,3164950443,4079558877,18670232468,21145453278,30291862101,32375179344,19911551616,9024786447,4329712455,5514216567,536329863,9024786447]⟩,⟨[lpa07d6a71cer135,lpa07d6a71cer156,lpa07d6a71cer18,lpa07d6a71cer81,lpa07d6a71cer28,lpa07d6a71cer141,lpa07d6a71cer35,lpa07d6a71cer30,lpa07d6a71cer31,lpa07d6a71cer75,lpa07d6a71cer246,lpa07d6a71cer202,lpa07d6a71cer138,lpa07d6a71cer149,lpa07d6a71cer36,lpa07d6a71cer235,lpa07d6a71cer239,lpa07d6a71cer247,lpa07d6a71cer248,lpa07d6a71cer238],[3,10849450476,25795797500,17428913320,73812405828,16187594172,90000000300,3164950443,4079558877,18670232468,4826968773,49799030235,32375179344,19911551616,1891802301,2437910154,5514216567,35118830874,536329863,9024786447]⟩]
private theorem lpa07d6a71cek12:FQ.allOk 19 lpa07d6a71cec12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x265 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa07d6a71cek5 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos ez ezr z0x0 z0x1 z0x2 z0x3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa07d6a71cek5 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos un ez ezr z0x0 z0x1 z0x2 z0x3 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa07d6a71cek5 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 z0x3 d0x0 d1x0
    ·rcases step53 e (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpa07d6a71cek4 0 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 un ezr kz z0x1 z0x2 z0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa07d6a71cek5 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re ut ez erz z0x0 z0x1 z0x2 z0x3 d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 1 ζ h.q.hc h.bi h.so h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 z0x3 d0x0 d0x1 d0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 z0x3 d0x0 d0x1 d0x2 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 3 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 re un hmin ez ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f9 lpa07d6a71cek3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa07d6a71cek0 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (1026) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av hmin ezr erz az z0x0 z0x1 d1x1 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d2x0 d3x0
      ·rcases splitGap53 h.modT (by decide) (1034) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d1x1 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (129) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d4x0 d5x0
        ·rcases splitGap53 h.modT (by decide) (1042) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d1x1 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (130) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d6x0 d7x0
          ·rcases splitGap53 h.modT (by decide) (1050) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d1x1 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (131) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d8x0 d9x0
            ·rcases splitGap53 h.modT (by decide) (1058) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d1x1 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (132) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d10x0 d11x0
              ·rcases splitGap53 h.modT (by decide) (1066) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d1x1 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (133) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d12x0 d13x0
                ·rcases splitGap53 h.modT (by decide) (1074) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d1x1 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (134) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d14x0 d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d15x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa07d6a71cek0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av hmin ezr erz az z0x0 z0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut hmin ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut hmin ez hz.hw z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin ez z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hmin ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa07d6a71cek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa07d6a71cek2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut hmin erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin ez z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hmin erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpa07d6a71cek0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpa07d6a71cek2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut hmin erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin ez z0x0 z0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hmin erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut hmin erz z0x0 z0x1 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor rb hmin ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor rb hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 4 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pos um ut uv uk hmin ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.pay.pos um ut uv uk hmin ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa07d6a71cek6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pos um ut uv uk hmin ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pos um ut uv uk hmin hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek8 15 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pos um ut uv hmin ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor um ut av cm hmin ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpa07d6a71cek12 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie hk hX lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 3 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg ie hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpa07d6a71cek12 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie hk xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 4 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg ie hk xmu wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpa07d6a71cek12 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 5 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos um ut uv hmin hg ie hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa07d6a71cek9 0 ζ h.q.hc h.bi h.cz h.pay.pos h.pay.pole.1 re ut ur hmin ie hk hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpa07d6a71cek12 3 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hmin ie hk hL lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 6 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv cm hmin ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f2 lpa07d6a71cek1 0 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 7 ζ h.bi h.cz h.pay.pos re ut ur hmin ie hk hs rv xmu g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 8 ζ h.bi h.cz h.pay.pos re ut ur cm hmin ie hk hs rv xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 9 ζ h.bi h.so h.cz h.pay.pos re ut ur hmin ie hk rv xmu y d0x0 d1x0 d1x1 d2x0 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact False.elim (FQ.f9 lpa07d6a71cek3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lpa07d6a71cek3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pos ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 12 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg ie la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin hg ie la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpa07d6a71cek0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 14 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek10 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 0 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut hmin ie lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av hmin ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor av hmin ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 5 ζ h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hmin ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 6 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av hmin ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 7 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut av cm hmin ie la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpa07d6a71cek11 8 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 un av hmin ie lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x265
